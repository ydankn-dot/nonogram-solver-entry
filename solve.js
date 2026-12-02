// Nonogram solver: exact line solving (forward/backward DP), probing, and
// placement-branching depth-first search. Written from scratch for this entry.
//
// Deterministic by construction: no clock, no randomness, no network, no
// environment reads. All search is cut off by counted work (line solves,
// enumeration steps and DFS nodes), never by time, so two executions on the
// same set write byte-identical answers.
export const UNKNOWN = 0;
export const FILLED = 1;
export const EMPTY = 2;

export function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

/** Thrown (and caught in solvePuzzle) when the work budget runs out. */
class BudgetOut extends Error {}

export class Solver {
  constructor(puzzle, budget) {
    this.p = puzzle;
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.budget = budget;
    this.work = 0;
    // Scratch, sized for the longest line and the longest clue list.
    const L = Math.max(this.W, this.H);
    let K = 0;
    for (const c of puzzle.rows) K = Math.max(K, c.length);
    for (const c of puzzle.cols) K = Math.max(K, c.length);
    this.Lmax = L;
    this.Kmax = K;
    this.fwd = new Uint8Array((K + 1) * (L + 1));
    this.bwd = new Uint8Array((K + 1) * (L + 2));
    this.emptyPref = new Int32Array(L + 1);
    this.fillPref = new Int32Array(L + 1);
    this.canEmpty = new Uint8Array(L);
    this.fillMark = new Int32Array(L + 1);
    this.rowBuf = new Int8Array(this.W);
    this.rowOut = new Int8Array(this.W);
    this.colBuf = new Int8Array(this.H);
    this.colOut = new Int8Array(this.H);
    this.rowDirty = new Uint8Array(this.H);
    this.colDirty = new Uint8Array(this.W);
  }

  charge(n) {
    this.work += n;
    if (this.work > this.budget) throw new BudgetOut();
  }

  /**
   * One line solved exactly: `line` (UNKNOWN/FILLED/EMPTY) against `clue`.
   * Writes the cells every consistent placement agrees on into `out`
   * (FILLED / EMPTY / UNKNOWN) and returns true, or false on contradiction.
   * Forward/backward dynamic programming over the block placements.
   */
  solveLine(line, clue, out) {
    this.charge(1);
    const L = line.length;
    const k = clue.length;
    const { fwd, bwd, emptyPref, fillPref, canEmpty, fillMark } = this;
    for (let i = 0; i < L; i++) {
      emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
      fillPref[i + 1] = fillPref[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a, b) => emptyPref[b] - emptyPref[a] === 0;
    const noFill = (a, b) => fillPref[b] - fillPref[a] === 0;
    // fwd[j * S1 + i]: blocks 0..j-1 fit in [0, i), covering every FILLED there.
    const S1 = this.Lmax + 1;
    for (let i = 0; i <= L; i++) fwd[i] = noFill(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * S1;
      const prev = (j - 1) * S1;
      for (let i = 1; i <= L; i++) {
        let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
        const s = i - len;
        if (!ok && s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * S1 + L] !== 1) return false;
    // bwd[j * S2 + i]: blocks j..k-1 fit in [i, L), covering every FILLED there.
    const S2 = this.Lmax + 2;
    for (let i = 0; i <= L; i++) bwd[k * S2 + i] = noFill(i, L) ? 1 : 0;
    for (let j = 0; j < k; j++) bwd[j * S2 + L] = 0; // no blocks fit in an empty tail
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * S2;
      const next = (j + 1) * S2;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * S2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }
    // Cells that may be empty: some split point j with both sides feasible.
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) { canEmpty[c] = 0; continue; }
      let e = 0;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * S1 + c] === 1 && bwd[j * S2 + c + 1] === 1) { e = 1; break; }
      }
      canEmpty[c] = e;
    }
    // Cells some block placement covers: difference array over placements.
    for (let i = 0; i <= L; i++) fillMark[i] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        const left = j === 0
          ? fwd[s] === 1
          : s >= 1 && line[s - 1] !== FILLED && fwd[j * S1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right = j === k - 1
          ? bwd[k * S2 + e] === 1
          : e < L && line[e] !== FILLED && bwd[(j + 1) * S2 + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  }

  /**
   * Line solving to a fixed point on `grid` (changed in place), starting
   * from the dirty lines given. Returns 'solved' | 'stuck' | 'contradiction'.
   */
  propagate(grid, dirtyRows, dirtyCols) {
    const { W, H, p } = this;
    const rowDirty = dirtyRows || this.rowDirty.fill(1);
    const colDirty = dirtyCols || this.colDirty.fill(1);
    for (let more = true; more;) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          this.rowBuf[x] = grid[y * W + x];
          if (this.rowBuf[x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (!this.solveLine(this.rowBuf, p.rows[y], this.rowOut)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (this.rowOut[x] !== this.rowBuf[x]) {
            grid[y * W + x] = this.rowOut[x];
            colDirty[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          this.colBuf[y] = grid[y * W + x];
          if (this.colBuf[y] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (!this.solveLine(this.colBuf, p.cols[x], this.colOut)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (this.colOut[y] !== this.colBuf[y]) {
            grid[y * W + x] = this.colOut[y];
            rowDirty[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return this.verify(grid) ? 'solved' : 'contradiction';
  }

  verify(grid) {
    const { W, H, p } = this;
    const clueOf = (cells) => {
      const out = [];
      let run = 0;
      for (const c of cells) {
        if (c === FILLED) run++;
        else if (run > 0) { out.push(run); run = 0; }
      }
      if (run > 0) out.push(run);
      return out;
    };
    const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
    for (let y = 0; y < H; y++) {
      if (!same(clueOf(grid.subarray(y * W, (y + 1) * W)), p.rows[y])) return false;
    }
    for (let x = 0; x < W; x++) {
      const col = new Int8Array(H);
      for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
      if (!same(clueOf(col), p.cols[x])) return false;
    }
    return true;
  }

  /**
   * Probing on `grid` (changed in place): line solving, then every unknown
   * cell tried filled and empty; a value that contradicts is ruled out, the
   * cells both trials agree on are set, until a full pass moves nothing.
   */
  probe(grid) {
    const { W, H } = this;
    let status = this.propagate(grid);
    if (status !== 'stuck') return status;
    for (let moved = true; moved;) {
      moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        const y = (cell / W) | 0;
        const x = cell % W;
        const drA = new Uint8Array(H); drA[y] = 1;
        const dcA = new Uint8Array(W); dcA[x] = 1;
        const gA = grid.slice(); gA[cell] = FILLED;
        const a = this.propagate(gA, drA, dcA);
        if (a === 'solved') { grid.set(gA); return 'solved'; }
        const drB = new Uint8Array(H); drB[y] = 1;
        const dcB = new Uint8Array(W); dcB[x] = 1;
        const gB = grid.slice(); gB[cell] = EMPTY;
        const b = this.propagate(gB, drB, dcB);
        if (b === 'solved' && a === 'contradiction') { grid.set(gB); return 'solved'; }
        if (a === 'contradiction' && b === 'contradiction') return 'contradiction';
        let changed = false;
        if (a === 'contradiction') { grid.set(gB); changed = true; }
        else if (b === 'contradiction') { grid.set(gA); changed = true; }
        else {
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && gA[i] !== UNKNOWN && gA[i] === gB[i]) {
              grid[i] = gA[i];
              changed = true;
            }
          }
          if (changed) {
            const r = this.propagate(grid);
            if (r !== 'stuck') return r;
          }
        }
        if (changed) moved = true;
      }
    }
    return 'stuck';
  }

  /**
   * All placements of `line` against `clue` consistent with the line's known
   * cells, up to `cap` + 1 (returns truncated: true when more exist).
   * Each placement is a full Int8Array of the line (FILLED/EMPTY only).
   */
  enumPlacements(line, clue, cap) {
    const L = line.length;
    const k = clue.length;
    const out = [];
    // suffix[t]: cells the blocks t..k-1 need at minimum (lengths + separators).
    const suffix = new Int32Array(k + 1);
    for (let j = k - 1; j >= 0; j--) suffix[j] = suffix[j + 1] + clue[j] + 1;
    const starts = new Int32Array(k);
    let steps = 0;
    let truncated = false;
    const rec = (j, pos) => {
      this.charge(1);
      if (++steps > 20000 || out.length > cap) { truncated = true; return; }
      if (j === k) {
        // Tail [pos, L) must hold no FILLED cell (it would stay uncovered).
        for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
        const pl = new Int8Array(L).fill(EMPTY);
        for (let t = 0; t < k; t++) {
          const s = starts[t];
          for (let i = s; i < s + clue[t]; i++) pl[i] = FILLED;
        }
        out.push(pl);
        return;
      }
      const len = clue[j];
      // Last start so blocks j..k-1 still fit: s + (suffix[j] - 1) <= L.
      const hi = L - (suffix[j] - 1);
      for (let s = pos; s <= hi; s++) {
        if (out.length > cap || steps > 20000) { truncated = true; return; }
        // Gap [pos, s) must hold no FILLED cell (it would stay uncovered).
        let ok = true;
        for (let i = pos; i < s; i++) if (line[i] === FILLED) { ok = false; break; }
        if (!ok) break; // a FILLED cell in the gap blocks every later start too
        // Block [s, s+len) must hold no EMPTY cell.
        for (let i = s; i < s + len; i++) if (line[i] === EMPTY) { ok = false; break; }
        if (!ok) continue;
        starts[j] = s;
        rec(j + 1, s + len + 1);
        if (out.length > cap || steps > 20000) { truncated = true; return; }
      }
    };
    rec(0, 0);
    return { placements: out, truncated };
  }

  /** Pick the branching line: fewest placements among the most constrained lines. */
  chooseBranch(grid) {
    const { W, H, p } = this;
    // Candidate lines by unknown count (rows first, then columns, in order).
    const cands = [];
    for (let y = 0; y < H; y++) {
      let n = 0; let first = -1;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
      if (n > 0) cands.push({ kind: 'row', index: y, n, first });
    }
    for (let x = 0; x < W; x++) {
      let n = 0; let first = -1;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
      if (n > 0) cands.push({ kind: 'col', index: x, n, first });
    }
    cands.sort((a, b) => a.n - b.n || (a.kind === b.kind ? a.index - b.index : a.kind === 'row' ? -1 : 1));
    const BRANCH_CAP = 24;
    let best = null;
    for (const c of cands.slice(0, 4)) {
      let line;
      if (c.kind === 'row') {
        line = new Int8Array(W);
        for (let x = 0; x < W; x++) line[x] = grid[c.index * W + x];
      } else {
        line = new Int8Array(H);
        for (let y = 0; y < H; y++) line[y] = grid[y * W + c.index];
      }
      const clue = c.kind === 'row' ? p.rows[c.index] : p.cols[c.index];
      const { placements, truncated } = this.enumPlacements(line, clue, BRANCH_CAP);
      const count = truncated ? BRANCH_CAP + 1 : placements.length;
      if (!best || count < best.count) best = { ...c, placements, count };
      if (count <= 2) break;
    }
    if (best && best.count <= BRANCH_CAP) {
      return { type: 'line', kind: best.kind, index: best.index, placements: best.placements };
    }
    return { type: 'cell', cell: cands[0].first };
  }

  /** Depth-first search; on success `grid` holds the solution. */
  dfs(grid, dirtyRows, dirtyCols) {
    this.charge(1);
    const status = this.propagate(grid, dirtyRows, dirtyCols);
    if (status === 'solved') return true;
    if (status === 'contradiction') return false;
    const br = this.chooseBranch(grid);
    const { W, H } = this;
    if (br.type === 'line') {
      for (const placement of br.placements) {
        const g = grid.slice();
        const dr = new Uint8Array(H);
        const dc = new Uint8Array(W);
        if (br.kind === 'row') {
          dr[br.index] = 1;
          for (let x = 0; x < W; x++) {
            if (g[br.index * W + x] !== placement[x]) { g[br.index * W + x] = placement[x]; dc[x] = 1; }
          }
        } else {
          dc[br.index] = 1;
          for (let y = 0; y < H; y++) {
            if (g[y * W + br.index] !== placement[y]) { g[y * W + br.index] = placement[y]; dr[y] = 1; }
          }
        }
        if (this.dfs(g, dr, dc)) { grid.set(g); return true; }
      }
      return false;
    }
    const cell = br.cell;
    const y = (cell / W) | 0;
    const x = cell % W;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const dr = new Uint8Array(H); dr[y] = 1;
      const dc = new Uint8Array(W); dc[x] = 1;
      if (this.dfs(g, dr, dc)) { grid.set(g); return true; }
    }
    return false;
  }

  /**
   * Solve one puzzle within the work budget.
   * Returns {grid, solved, work, budgetOut}.
   */
  solve() {
    const { W, H } = this;
    const grid = new Int8Array(W * H);
    try {
      let status = this.propagate(grid);
      if (status === 'stuck') status = this.probe(grid);
      if (status === 'stuck') {
        const ok = this.dfs(grid);
        status = ok ? 'solved' : 'contradiction';
      }
      return { grid, solved: status === 'solved', work: this.work, budgetOut: false };
    } catch (e) {
      if (e instanceof BudgetOut) return { grid, solved: false, work: this.work, budgetOut: true };
      throw e;
    }
  }
}

/**
 * Work budget for one puzzle, by size. Small and mid-size puzzles get a
 * generous budget (they are the ones this solver finishes); the 60-70
 * puzzles get only a token budget — systematic search cannot finish them
 * in any affordable budget, so the work is better spent staying well
 * inside the 60 s wall for the whole set.
 */
export function budgetFor(puzzle) {
  const cells = puzzle.width * puzzle.height;
  if (cells <= 1000) return 400000;
  if (cells <= 2500) return 900000;
  return 100000;
}

export function solvePuzzle(puzzle) {
  const solver = new Solver(puzzle, budgetFor(puzzle));
  return solver.solve();
}
