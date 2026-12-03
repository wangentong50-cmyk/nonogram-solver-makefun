// Nonogram solver for make.fun's nonogram-solver-01-run-20261202.
// Written from scratch for this entry: exact line solving by prefix/suffix
// dynamic programming, constraint propagation over rows and columns,
// probing (trial-and-error with common consequences) and depth-first
// search. Deterministic: every choice follows a fixed order and all budgets
// are counted in line solves, never in wall time, so two runs on the same
// set answer byte for byte alike.
//
// Usage (as the grader runs it): node /bot/main.ts
//   reads  /input/<id>/puzzle.txt, writes /output/<id>/solution.txt.
// Locally: MAKEFUN_INPUT_DIR=... MAKEFUN_OUTPUT_DIR=... node main.ts
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budgets, counted in line solves (one line solve ~= 25-35 us).
// A single pool for the whole set keeps the run far inside the 60 s wall
// even on a slower sandbox: puzzles are solved smallest first, each taking
// at most its tier cap and at most what is left of the pool.
// NOTE (2026-12-03): the first submitted version timed out on the
// grader's 1-CPU sandbox despite running in ~22 s locally, so the pool
// is cut to ~150k line solves (~5-6 s locally): i001-i006 need ~87k and
// still solve (600,000), the 60-70 puzzles get a small fixed share and
// a format-valid answer instead of burning the whole wall.
const POOL_TOTAL = 150000;
const WORK_BUDGET_SMALL = 100000; // up to 30x30
const WORK_BUDGET_MID = 100000; // up to 50x50
const WORK_BUDGET_LARGE = 30000; // up to 70x70

// Scratch buffers reused by every solveLine call (no per-call allocation).
const scratch = { n: 0, k: 0 };
function ensureScratch(n, k) {
  if (scratch.n < n || scratch.k < k) {
    scratch.n = Math.max(scratch.n, n);
    scratch.k = Math.max(scratch.k, k);
    const N = scratch.n;
    const K = scratch.k;
    scratch.emptyPref = new Int32Array(N + 1);
    scratch.filledPref = new Int32Array(N + 1);
    scratch.fwd = new Uint8Array((K + 1) * (N + 1));
    scratch.bwd = new Uint8Array((K + 1) * (N + 2));
    scratch.canFill = new Uint8Array(N);
    scratch.canEmpty = new Uint8Array(N);
    scratch.fc = null;
    scratch.bc = null;
  }
}

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

// ---------------------------------------------------------------------------
// One line solved exactly. `line` holds UNKNOWN/FILLED/EMPTY, `clue` the
// block lengths, `out` receives the cells every consistent placement agrees
// on. Returns false on contradiction (no placement fits), true otherwise.
// ---------------------------------------------------------------------------
function solveLine(line, clue, out) {
  const n = line.length;
  const k = clue.length;
  ensureScratch(n, k);
  const W = n + 1;
  const W2 = n + 2;
  const { emptyPref, filledPref, fwd, bwd, canFill, canEmpty } = scratch;
  for (let i = 0; i < n; i++) {
    emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
    filledPref[i + 1] = filledPref[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyPref[b] - emptyPref[a] === 0;
  const noFilled = (a, b) => filledPref[b] - filledPref[a] === 0;
  // Boundary cells the loops below never write (scratch is reused across
  // calls with different widths, so stale values would leak in).
  for (let j = 1; j <= k; j++) fwd[j * W] = 0;
  for (let j = 0; j < k; j++) { bwd[j * W2 + n] = 0; bwd[j * W2 + n + 1] = 0; }
  // fwd[j*W+i]: blocks 0..j-1 fit in cells [0, i).
  for (let i = 0; i <= n; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= n; i++) {
      let ok = 0;
      if (line[i - 1] !== FILLED && fwd[base + i - 1]) ok = 1;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) {
          if (fwd[s]) ok = 1;
        } else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1]) {
          ok = 1;
        }
      }
      fwd[base + i] = ok;
    }
  }
  if (!fwd[k * W + n]) return false;
  // bwd[j*W2+i]: blocks j..k-1 fit in cells [i, n).
  for (let i = 0; i <= n; i++) bwd[k * W2 + i] = noFilled(i, n) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = n - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== FILLED && bwd[base + i + 1]) ok = 1;
      const e = i + len;
      if (!ok && e <= n && noEmpty(i, e)) {
        if (j === k - 1) {
          if (bwd[k * W2 + e]) ok = 1;
        } else if (e < n && line[e] !== FILLED && bwd[next + e + 1]) {
          ok = 1;
        }
      }
      bwd[base + i] = ok;
    }
  }
  for (let c = 0; c < n; c++) { canFill[c] = 0; canEmpty[c] = 0; }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= n; s++) {
      if (!noEmpty(s, s + len)) continue;
      let pre = 0;
      if (j === 0) pre = fwd[s];
      else if (s >= 1 && line[s - 1] !== FILLED && fwd[j * W + s - 1]) pre = 1;
      if (!pre) continue;
      const e = s + len;
      let suf = 0;
      if (j === k - 1) suf = bwd[k * W2 + e];
      else if (e < n && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1]) suf = 1;
      if (!suf) continue;
      for (let c = s; c < e; c++) canFill[c] = 1;
    }
  }
  for (let c = 0; c < n; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] && bwd[j * W2 + c + 1]) { canEmpty[c] = 1; break; }
    }
  }
  for (let c = 0; c < n; c++) {
    if (line[c] !== UNKNOWN) { out[c] = line[c]; continue; }
    if (canFill[c] && !canEmpty[c]) out[c] = FILLED;
    else if (canEmpty[c] && !canFill[c]) out[c] = EMPTY;
    else if (!canFill[c] && !canEmpty[c]) return false;
    else out[c] = UNKNOWN;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Whole-grid propagation. `grid` is mutated. `rowDirty`/`colDirty` say
// which lines still need solving (null = all). Counts line solves in
// `work` ({ n }). Returns 'solved' | 'stuck' | 'contradiction'.
// ---------------------------------------------------------------------------
function propagate(puzzle, grid, work, rowDirty, colDirty) {
  const { width: w, height: h, rows, cols } = puzzle;
  const rd = rowDirty ?? new Uint8Array(h).fill(1);
  const cd = colDirty ?? new Uint8Array(w).fill(1);
  const rowBuf = new Int8Array(w);
  const rowOut = new Int8Array(w);
  const colBuf = new Int8Array(h);
  const colOut = new Int8Array(h);
  let more = true;
  while (more) {
    more = false;
    for (let y = 0; y < h; y++) {
      if (!rd[y]) continue;
      rd[y] = 0;
      let unknown = 0;
      for (let x = 0; x < w; x++) {
        rowBuf[x] = grid[y * w + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      work.n++;
      if (!solveLine(rowBuf, rows[y], rowOut)) return 'contradiction';
      for (let x = 0; x < w; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * w + x] = rowOut[x];
          cd[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < w; x++) {
      if (!cd[x]) continue;
      cd[x] = 0;
      let unknown = 0;
      for (let y = 0; y < h; y++) {
        colBuf[y] = grid[y * w + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      work.n++;
      if (!solveLine(colBuf, cols[x], colOut)) return 'contradiction';
      for (let y = 0; y < h; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * w + x] = colOut[y];
          rd[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < w * h; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(puzzle, grid) ? 'solved' : 'contradiction';
}

function verify(puzzle, grid) {
  const { width: w, height: h, rows, cols } = puzzle;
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
  for (let y = 0; y < h; y++) {
    if (!same(clueOf(grid.subarray(y * w, (y + 1) * w)), rows[y])) return false;
  }
  const col = new Int8Array(h);
  for (let x = 0; x < w; x++) {
    for (let y = 0; y < h; y++) col[y] = grid[y * w + x];
    if (!same(clueOf(col), cols[x])) return false;
  }
  return true;
}

// One trial: set cell to value, propagate only from its row and column.
function trial(puzzle, grid, cell, value, work) {
  const g = grid.slice();
  g[cell] = value;
  const { width: w, height: h } = puzzle;
  const rd = new Uint8Array(h);
  const cd = new Uint8Array(w);
  rd[(cell / w) | 0] = 1;
  cd[cell % w] = 1;
  const status = propagate(puzzle, g, work, rd, cd);
  return { grid: g, status };
}

// Probing: for every unknown cell, try both values; a value that
// contradicts fixes the other (adopting the whole surviving trial grid),
// and cells both trials agree on are fixed too. Repeats until no change.
// Returns 'solved' | 'stuck' | 'contradiction'.
function probe(puzzle, grid, work, budget) {
  let r = propagate(puzzle, grid, work);
  if (r !== 'stuck' || work.n > budget) return r;
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      const a = trial(puzzle, grid, cell, FILLED, work);
      if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
      const b = trial(puzzle, grid, cell, EMPTY, work);
      if (work.n > budget) return 'stuck';
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return 'solved';
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) {
          r = propagate(puzzle, grid, work);
          if (r !== 'stuck') return r;
        }
      }
      if (changed) moved = true;
    }
  }
  return 'stuck';
}

// Placement count of a line (capped), via the same fwd DP as solveLine.
// Only the total is computed: O(k*n).
function lineTotal(line, clue) {
  const n = line.length;
  const k = clue.length;
  ensureScratch(n, k);
  const W = n + 1;
  const { emptyPref, filledPref, fwd } = scratch;
  for (let i = 0; i < n; i++) {
    emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
    filledPref[i + 1] = filledPref[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyPref[b] - emptyPref[a] === 0;
  const noFilled = (a, b) => filledPref[b] - filledPref[a] === 0;
  const INF = 1e15;
  if (!scratch.fc || scratch.fc.length < (k + 1) * (n + 1)) scratch.fc = new Float64Array((k + 1) * (n + 1));
  const fc = scratch.fc;
  for (let i = 0; i <= n; i++) fc[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (line[i - 1] !== FILLED) v += fc[j * W + i - 1];
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        if (j === 1) v += fc[s];
        else if (s >= 1 && line[s - 1] !== FILLED) v += fc[(j - 1) * W + s - 1];
      }
      fc[j * W + i] = v > INF ? INF : v;
    }
  }
  return fc[k * W + n];
}

// Per-cell fill/empty placement counts of one line (capped). Needs the fwd
// totals; recomputed here for the single chosen line.
function lineCellWays(line, clue) {
  const n = line.length;
  const k = clue.length;
  ensureScratch(n, k);
  const W = n + 1;
  const W2 = n + 2;
  const { emptyPref, filledPref, fwd, bwd } = scratch;
  for (let i = 0; i < n; i++) {
    emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
    filledPref[i + 1] = filledPref[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyPref[b] - emptyPref[a] === 0;
  const noFilled = (a, b) => filledPref[b] - filledPref[a] === 0;
  const INF = 1e15;
  for (let j = 1; j <= k; j++) fwd[j * W] = 0;
  for (let j = 0; j < k; j++) { bwd[j * W2 + n] = 0; bwd[j * W2 + n + 1] = 0; }
  for (let i = 0; i <= n; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= n; i++) {
      let ok = 0;
      if (line[i - 1] !== FILLED && fwd[base + i - 1]) ok = 1;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) { if (fwd[s]) ok = 1; }
        else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1]) ok = 1;
      }
      fwd[base + i] = ok;
    }
  }
  for (let i = 0; i <= n; i++) bwd[k * W2 + i] = noFilled(i, n) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = n - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== FILLED && bwd[base + i + 1]) ok = 1;
      const e = i + len;
      if (!ok && e <= n && noEmpty(i, e)) {
        if (j === k - 1) { if (bwd[k * W2 + e]) ok = 1; }
        else if (e < n && line[e] !== FILLED && bwd[next + e + 1]) ok = 1;
      }
      bwd[base + i] = ok;
    }
  }
  if (!scratch.fc || scratch.fc.length < (k + 1) * (n + 1)) scratch.fc = new Float64Array((k + 1) * (n + 1));
  if (!scratch.bc || scratch.bc.length < (k + 1) * (n + 2)) scratch.bc = new Float64Array((k + 1) * (n + 2));
  const fc = scratch.fc;
  const bc = scratch.bc;
  for (let i = 0; i <= n; i++) fc[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (line[i - 1] !== FILLED) v += fc[j * W + i - 1];
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        if (j === 1) v += fc[s];
        else if (s >= 1 && line[s - 1] !== FILLED) v += fc[(j - 1) * W + s - 1];
      }
      fc[j * W + i] = v > INF ? INF : v;
    }
  }
  for (let i = 0; i <= n; i++) bc[k * W2 + i] = noFilled(i, n) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (line[i] !== FILLED) v += bc[j * W2 + i + 1];
      const e = i + len;
      if (e <= n && noEmpty(i, e)) {
        if (j === k - 1) v += bc[k * W2 + e];
        else if (e < n && line[e] !== FILLED) v += bc[(j + 1) * W2 + e + 1];
      }
      bc[j * W2 + i] = v > INF ? INF : v;
    }
  }
  const fillWays = new Float64Array(n);
  const emptyWays = new Float64Array(n);
  for (let c = 0; c < n; c++) {
    let fw = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= n; s++) {
        if (c < s || c >= s + len) continue;
        if (!noEmpty(s, s + len)) continue;
        let pre = 0;
        if (j === 0) pre = fc[s];
        else if (s >= 1 && line[s - 1] !== FILLED) pre = fc[j * W + s - 1];
        if (!pre) continue;
        const e = s + len;
        let suf = 0;
        if (j === k - 1) suf = bc[k * W2 + e];
        else if (e < n && line[e] !== FILLED) suf = bc[(j + 1) * W2 + e + 1];
        if (!suf) continue;
        fw += pre * suf;
        if (fw > INF) fw = INF;
      }
    }
    fillWays[c] = fw;
    let ew = 0;
    if (line[c] !== FILLED) {
      for (let j = 0; j <= k; j++) ew += fc[j * W + c] * bc[j * W2 + c + 1];
      if (ew > INF) ew = INF;
    }
    emptyWays[c] = ew;
  }
  return { fillWays, emptyWays };
}

// Branch choice by placement counts: the line with the fewest placements
// (>1), then its most balanced unknown cell; try the likelier value first.
function pickBranch(puzzle, grid) {
  const { width: w, height: h, rows, cols } = puzzle;
  const lineBuf = new Int8Array(Math.max(w, h));
  let best = null; // { total, isRow, li, len }
  const unknownCount = (isRow, li, len) => {
    let u = 0;
    for (let i = 0; i < len; i++) {
      const idx = isRow ? li * w + i : i * w + li;
      if (grid[idx] === UNKNOWN) u++;
    }
    return u;
  };
  const consider = (isRow, li, len, clue) => {
    if (unknownCount(isRow, li, len) > 20) return;
    for (let i = 0; i < len; i++) lineBuf[i] = isRow ? grid[li * w + i] : grid[i * w + li];
    const total = lineTotal(lineBuf.subarray(0, len), clue);
    if (total > 1 && (!best || total < best.total)) best = { total, isRow, li, len };
  };
  for (let y = 0; y < h; y++) consider(true, y, w, rows[y]);
  for (let x = 0; x < w; x++) consider(false, x, h, cols[x]);
  if (!best) return null;
  for (let i = 0; i < best.len; i++) {
    lineBuf[i] = best.isRow ? grid[best.li * w + i] : grid[i * w + best.li];
  }
  const { fillWays, emptyWays } = lineCellWays(lineBuf.subarray(0, best.len), best.isRow ? rows[best.li] : cols[best.li]);
  let pick = -1;
  let pickScore = Infinity;
  let pickFill = true;
  for (let i = 0; i < best.len; i++) {
    const idx = best.isRow ? best.li * w + i : i * w + best.li;
    if (grid[idx] !== UNKNOWN) continue;
    const f = fillWays[i];
    const e = emptyWays[i];
    const tot = f + e;
    if (tot <= 0) continue;
    const score = Math.abs(f - e) / tot;
    if (score < pickScore) { pickScore = score; pick = idx; pickFill = f >= e; }
  }
  if (pick < 0) return null;
  return { index: pick, tryFilled: pickFill };
}

// First unknown cell of the row or column with the fewest unknowns.
function branchCell(puzzle, grid) {
  const { width: w, height: h } = puzzle;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < h; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < w; x++) {
      if (grid[y * w + x] === UNKNOWN) { n++; if (first < 0) first = y * w + x; }
    }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  for (let x = 0; x < w; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < h; y++) {
      if (grid[y * w + x] === UNKNOWN) { n++; if (first < 0) first = y * w + x; }
    }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  return best;
}

// Depth-first search with probing at every node.
function search(puzzle, grid, work, budget) {
  let out = false;
  const settle = (g) => {
    const r = probe(puzzle, g, work, budget);
    if (work.n > budget) out = true;
    return r;
  };
  const visit = (g) => {
    if (out) return null;
    const status = settle(g);
    if (out || status === 'contradiction') return null;
    if (status === 'solved') return g;
    const branch = pickBranch(puzzle, g) ?? (() => { const c = branchCell(puzzle, g); return c < 0 ? null : { index: c, tryFilled: true }; })();
    if (!branch) return null;
    const order = branch.tryFilled ? [FILLED, EMPTY] : [EMPTY, FILLED];
    for (const v of order) {
      const copy = g.slice();
      copy[branch.index] = v;
      const found = visit(copy);
      if (found || out) return found;
    }
    return null;
  };
  const found = visit(grid);
  return { found, exhausted: out };
}

function solvePuzzle(puzzle, pool) {
  const { width: w, height: h } = puzzle;
  const cells = w * h;
  const tier = cells <= 900 ? WORK_BUDGET_SMALL : cells <= 2500 ? WORK_BUDGET_MID : WORK_BUDGET_LARGE;
  const budget = Math.min(tier, Math.max(0, pool.left));
  const work = { n: 0 };
  const grid = new Int8Array(cells);
  let found = null;
  let exhausted = false;
  if (budget > 1000) {
    const r = search(puzzle, grid, work, budget);
    found = r.found;
    exhausted = r.exhausted;
  }
  pool.left -= work.n;
  if (found) return { grid: found, solved: true, work: work.n };
  // Budget exhausted (or search failed): keep the best effort — propagate
  // what we can from the starting grid so the answer is at least valid
  // in format, even if it scores 0.
  const g2 = new Int8Array(cells);
  propagate(puzzle, g2, { n: 0 });
  return { grid: g2, solved: false, work: work.n, exhausted };
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  // Smallest first: bank the cheap points before the big puzzles draw
  // on the shared pool. Order by size only, never by the clock.
  const ids = readdirSync(I).sort();
  const puzzles = ids.map((id) => ({ id, puzzle: parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
  puzzles.sort((a, b) => (a.puzzle.width * a.puzzle.height) - (b.puzzle.width * b.puzzle.height));
  const pool = { left: POOL_TOTAL };
  for (const { id, puzzle } of puzzles) {
    const { grid, solved, work, exhausted } = solvePuzzle(puzzle, pool);
    const { width: w, height: h } = puzzle;
    const lines = [];
    for (let y = 0; y < h; y++) {
      let row = '';
      for (let x = 0; x < w; x++) row += grid[y * w + x] === FILLED ? '#' : '.';
      lines.push(row);
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
    if (process.env.MAKEFUN_VERBOSE) {
      console.error(id, solved ? 'solved' : 'unsolved', 'work=' + work, exhausted ? 'budget-out' : '');
    }
  }
}

if (process.argv[1] && process.argv[1].endsWith('main.ts')) main();
export { solveLine, propagate, probe, search, parsePuzzle, verify, UNKNOWN, FILLED, EMPTY };
