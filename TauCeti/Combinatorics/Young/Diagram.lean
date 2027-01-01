/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Order.Interval.Finset.Nat
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic

/-!
# Counting the cells of a Young diagram by rows

Mathlib's `YoungDiagram.rowLens` records the lengths of the rows of a Young diagram.  This file
counts the cells of a diagram row by row: the first `k` row lengths sum to the number of cells
lying in the first `k` rows, whether those lengths are summed as
`∑ i ∈ Finset.range k, μ.rowLen i` or as `(μ.rowLens.take k).sum`, and each further row adds
its length to the partial sum (`YoungDiagram.sum_take_succ_rowLens`).  A linear relation between
the rows of several diagrams sums to one between their sizes
(`YoungDiagram.card_add_card_add_rowLen_zero_eq`).  Read as a multiset, the row
lengths are the lengths of the rows `i < μ.colLen 0` (`YoungDiagram.coe_rowLens`), so sums and
counts over them are sums and counts over rows (`YoungDiagram.sum_map_coe_rowLens`,
`YoungDiagram.card_filter_coe_rowLens`).  Since
the rows exhaust the cells, the row lengths also determine the diagram
(`YoungDiagram.rowLen_injective`), as do their partial sums
(`YoungDiagram.eq_iff_forall_sum_range_rowLen_eq`).  Read from the bottom row up, they weakly
increase (`YoungDiagram.monotone_rowLen_rev`).  Cutting the same count column by column,
`YoungDiagram.card_filter_fst_lt_filter_snd_eq` counts the cells of the first `k` rows
lying in a fixed column; summing that count over the columns gives the counting core
`YoungDiagram.card_filter_le_sum_take_rowLens`, which bounds the elements of row less than `k` in
a finite type labelled by a row and injected into the cells, no two of them sharing both a row and
a column, by the cells of the first `k` rows.  The same row-by-row reading applies to any property
of the cells, not only to counting them all: `YoungDiagram.card_filter_cells` counts the cells
satisfying a predicate one row at a time, and `YoungDiagram.prod_cells_eq_prod_range` reads a
product over the cells the same way (`YoungDiagram.sum_cells_eq_sum_range` for a sum).  In
particular the row indices of the cells sum to `∑ᵢ i μᵢ` and their column indices to
`∑ᵢ (μᵢ choose 2)` (`YoungDiagram.sum_cells_fst_eq_sum_range`,
`YoungDiagram.sum_cells_snd_eq_sum_range`); the former is also `∑ⱼ (μ'ⱼ choose 2)` over the
columns (`YoungDiagram.sum_cells_fst_eq_sum_range_choose_colLen`).  Products and sums over the
cells of the transposed diagram are products and sums over the cells of the diagram itself with
the two coordinates exchanged (`YoungDiagram.prod_cells_transpose`).  The first `k` columns together
have `∑ᵢ min k μᵢ` cells (`YoungDiagram.sum_map_min_rowLens`), and the whole diagram has at most as
many cells as the rectangle on its first column and first row
(`YoungDiagram.card_le_colLen_zero_mul_rowLen_zero`).

The partial sums are the shape of every dominance statement about partitions, since dominance
compares partial sums of decreasingly sorted parts, and the sorted parts of a partition are the
row lengths of its Young diagram.

Reading the rows also describes containment: one diagram is contained in another exactly when
each of its rows is no longer than the corresponding row of the other
(`YoungDiagram.le_iff_forall_rowLen_le`).  A diagram has only finitely many sub-diagrams
(`YoungDiagram.finite_Iic`), so that Young diagrams form a locally finite order.  Columns are
monotone in
containment as well (`YoungDiagram.colLen_le_of_le`), so the skew diagram `μ / ν` has
`∑ⱼ (μ'ⱼ - ν'ⱼ)` cells (`YoungDiagram.sum_range_colLen_tsub_colLen`).
The cell `(i, j)` lies in `μ / ν`
exactly when `ν.rowLen i ≤ j < μ.rowLen i` (`YoungDiagram.mem_cells_sdiff`).  Every column of a
diagram has positive height (`YoungDiagram.card_filter_colLen_eq_zero`),
its columns of height `m + 1`
are the columns `j` with `μ.rowLen (m + 1) ≤ j < μ.rowLen m`
(`YoungDiagram.card_filter_colLen_eq_rowLen_sub`), and a product over the columns groups by column
height (`YoungDiagram.prod_colLen_eq_prod_pow`); in particular its columns all have even length
exactly when its rows come in equal pairs, `μ_(2i+1) = μ_(2i)`
(`YoungDiagram.forall_even_colLen_iff`), and its number of columns of odd length is the alternating
sum of its row lengths (`YoungDiagram.card_filter_odd_colLen_eq_sum`).

Rows also describe prepending full columns.  If `μ` and `ν` have at most `N` rows and
`ν.rowLen i = μ.rowLen i + d` for every `i < N`, then `ν` is `μ` with `d` columns of the full
height `N` prepended: its cells are those of `μ` shifted `d` columns to the right
(`YoungDiagram.add_mem_iff_of_rowLen_eq_add`) together with the first `d` columns
(`YoungDiagram.mem_of_rowLen_eq_add`), which have height `N`
(`YoungDiagram.colLen_eq_of_rowLen_eq_add`), followed by the columns of `μ`
(`YoungDiagram.colLen_add_of_rowLen_eq_add`); when `μ` itself has no full columns, `μ` has as many
cells whose column length satisfies a predicate `p` as `ν` has in non-full columns satisfying `p`
(`YoungDiagram.card_filter_cells_colLen_of_rowLen_eq_add`).

The file closes with the two degenerate shapes, at the bottom and at the top of the dominance
order.  A diagram with at most one column has its cells described one row at a time by
`YoungDiagram.mem_iff_of_rowLen_le_one` and counted by
`YoungDiagram.card_eq_colLen_of_rowLen_le_one`; a diagram with at most one row is described
by `YoungDiagram.mem_iff_of_colLen_le_one` and counted by
`YoungDiagram.card_eq_rowLen_of_colLen_le_one`.

Finally, `YoungDiagram.cellContent` is the *content* `j - i` of the cell `(i, j)`, its column index
minus its row index; transposition negates it (`YoungDiagram.cellContent_swap`), and so negates the
sum of the contents of the cells (`YoungDiagram.sum_cellContent_transpose`), the product of
`n + j - i` over the cells is the same whether the subtraction is truncated or not
(`YoungDiagram.natCast_prod_cells_add_sub`), and `YoungDiagram.transposeCellsEquiv` identifies the
cells of the transpose `μᵗ` with those of `μ` by the same swap of coordinates, which is an
isomorphism for the componentwise order (`YoungDiagram.transposeCellsOrderIso`).  Likewise
`YoungDiagram.sdiffBotCellsEquiv` identifies the cells of the skew shape `μ / ⊥` with those of `μ`,
and `YoungDiagram.sigmaRowCellsEquiv` enumerates the cells of `μ` row by row.  Deleting the first
`q` rows gives `YoungDiagram.dropRows μ q`, whose membership, row lengths, and column lengths are
described by `YoungDiagram.mem_dropRows`, `YoungDiagram.mem_dropRows_sub`,
`YoungDiagram.rowLen_dropRows`, and `YoungDiagram.colLen_dropRows` (adapted from
`New.flatColumns` in `src/Lib/GLn/SchurModule/LeadingRows.lean` of `grh-lean`,
https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC, revision `72fead1`).
The cells of `μ` are those of its first `q` rows and those of `μ.dropRows q`
(`YoungDiagram.card_eq_sum_range_rowLen_add_card_dropRows`), and `μ` is determined by its first row
and the diagram below it (`YoungDiagram.eq_of_rowLen_zero_eq_of_dropRows_one_eq`).

The statements `YoungDiagram.eq_iff_forall_sum_range_rowLen_eq` and
`YoungDiagram.eq_iff_forall_sum_range_colLen_eq` follow
`EnumerativeCombinatorics.youngDiagram_eq_of_sum_rowLen` and
`EnumerativeCombinatorics.youngDiagram_eq_of_sum_colLen` in
`EnumerativeCombinatorics/YoungTableau/Knuth/GreeneInvariants.lean` of
https://github.com/AxiomMath/EnumerativeCombinatorics (C. Defant), commit
21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0; here they are equivalences, and the second
follows from the first by transposition.
-/

public section

namespace YoungDiagram

/-- A row of a Young diagram is nonempty exactly when it is one of the rows of the diagram, that
is, when it lies above the end of the first column. -/
theorem rowLen_pos_iff {μ : YoungDiagram} {i : ℕ} : 0 < μ.rowLen i ↔ i < μ.colLen 0 :=
  -- both sides say that the cell `(i, 0)` lies in the diagram
  mem_iff_lt_rowLen.symm.trans mem_iff_lt_colLen

/-- A row of a Young diagram is empty exactly when it lies past the last row, that is, at or
below the end of the first column. -/
theorem rowLen_eq_zero_iff {μ : YoungDiagram} {i : ℕ} : μ.rowLen i = 0 ↔ μ.colLen 0 ≤ i := by
  rw [← Nat.not_lt, ← rowLen_pos_iff, Nat.not_lt, Nat.le_zero]

/-- A column of a Young diagram is empty exactly from the length of its first row on. -/
theorem colLen_eq_zero_iff {μ : YoungDiagram} {j : ℕ} : μ.colLen j = 0 ↔ μ.rowLen 0 ≤ j := by
  rw [← rowLen_transpose, rowLen_eq_zero_iff, colLen_transpose]

/-- The lengths of the first `m` rows, read from the last of them to the first, weakly increase. -/
theorem monotone_rowLen_rev (μ : YoungDiagram) (m : ℕ) :
    Monotone fun i : Fin m ↦ μ.rowLen i.rev :=
  fun _ _ hij ↦ μ.rowLen_anti _ _ (Fin.rev_le_rev.2 hij)

/-- The row of a cell is one of the rows of the diagram. -/
theorem lt_colLen_zero_of_mem {μ : YoungDiagram} {i j : ℕ} (h : (i, j) ∈ μ) :
    i < μ.colLen 0 :=
  mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j) h)

/-- If the first row has length at most `d`, every cell has column index less than `d`. -/
theorem snd_lt_of_rowLen_zero_le_of_mem {μ : YoungDiagram} {d : ℕ}
    (hμ : μ.rowLen 0 ≤ d) {i j : ℕ} (h : (i, j) ∈ μ) : j < d :=
  (mem_iff_lt_rowLen.mp h).trans_le ((μ.rowLen_anti 0 i (Nat.zero_le _)).trans hμ)

/-- Filtering `range K` (with `μ.rowLen 0 ≤ K`) by `i < μ.colLen j` gives `range (μ.rowLen i)`. -/
theorem filter_range_lt_colLen (μ : YoungDiagram) {K : ℕ} (hK : μ.rowLen 0 ≤ K) (i : ℕ) :
    (Finset.range K).filter (fun j ↦ i < μ.colLen j) = Finset.range (μ.rowLen i) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, ← mem_iff_lt_colLen, mem_iff_lt_rowLen]
  exact ⟨And.right, fun h ↦ ⟨h.trans_le ((μ.rowLen_anti 0 i (Nat.zero_le _)).trans hK), h⟩⟩

/-- The empty Young diagram has no cells, so every row of it is empty. -/
@[simp]
theorem rowLen_bot (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 :=
  Nat.eq_zero_of_not_pos fun h => notMem_bot _ (mem_iff_lt_rowLen.mpr h)

/-- The empty Young diagram has no cells, so every column of it is empty. -/
@[simp]
theorem colLen_bot (j : ℕ) : (⊥ : YoungDiagram).colLen j = 0 :=
  Nat.eq_zero_of_not_pos fun h => notMem_bot _ (mem_iff_lt_colLen.mpr h)

/-- A Young diagram is determined by its row lengths. -/
theorem rowLen_injective : Function.Injective rowLen := by
  intro μ ν h
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen, congrFun h i]

/-- Reading the length of a row off `YoungDiagram.rowLens`, with `0` for the rows past the last
one. -/
theorem getD_rowLens (μ : YoungDiagram) (i : ℕ) : μ.rowLens.getD i 0 = μ.rowLen i := by
  by_cases hi : i < μ.rowLens.length
  · rw [List.getD_eq_getElem _ _ hi, get_rowLens]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi),
      rowLen_eq_zero_iff.mpr (le_of_eq_of_le length_rowLens.symm (Nat.le_of_not_lt hi))]

/-- Merge-sorting the row lengths of a Young diagram recovers them: they are already
decreasing. This is stated for `List.mergeSort` in the shape `simp` produces from
`Multiset.sort` on a coerced list (via `Multiset.coe_sort` and `ge_iff_le`), making it the
`simp` normal form for sorted row-length expressions; the public statement is
`YoungDiagram.sort_coe_rowLens`. -/
@[simp]
private theorem mergeSort_rowLens (μ : YoungDiagram) :
    μ.rowLens.mergeSort (fun a b => decide (b ≤ a)) = μ.rowLens :=
  List.mergeSort_eq_self _ μ.rowLens_sorted.pairwise

/-- Sorting the row lengths of a Young diagram, as a multiset, recovers the row lengths: they
are already decreasing. -/
theorem sort_coe_rowLens (μ : YoungDiagram) :
    (↑μ.rowLens : Multiset ℕ).sort (· ≥ ·) = μ.rowLens := by
  rw [Multiset.coe_sort]
  exact mergeSort_rowLens μ

/-- The row lengths of a Young diagram, as a multiset, are the lengths of the rows above the
end of its first column. -/
theorem coe_rowLens (μ : YoungDiagram) :
    (μ.rowLens : Multiset ℕ) = (Finset.range (μ.colLen 0)).val.map μ.rowLen := by
  rw [rowLens, ← Multiset.map_coe, Finset.range_val, Multiset.coe_range]

/-- A sum over the row lengths of a Young diagram, as a multiset, is a sum over its rows. -/
theorem sum_map_coe_rowLens {M : Type*} [AddCommMonoid M] (μ : YoungDiagram) (g : ℕ → M) :
    ((μ.rowLens : Multiset ℕ).map g).sum = ∑ i ∈ Finset.range (μ.colLen 0), g (μ.rowLen i) := by
  rw [coe_rowLens, Multiset.map_map, Finset.sum_eq_multiset_sum, Function.comp_def]

/-- The row lengths of a Young diagram satisfying a predicate are counted by the rows whose
length satisfies it. -/
theorem card_filter_coe_rowLens (μ : YoungDiagram) (p : ℕ → Prop) [DecidablePred p] :
    ((μ.rowLens : Multiset ℕ).filter p).card =
      ((Finset.range (μ.colLen 0)).filter fun i => p (μ.rowLen i)).card := by
  rw [coe_rowLens, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]
  simp only [Function.comp_def]

/-- The first `k` row lengths of a Young diagram count its cells in the first `k` rows. -/
theorem sum_range_rowLen_eq_card_filter_fst (μ : YoungDiagram) (k : ℕ) :
    ∑ i ∈ Finset.range k, μ.rowLen i = (μ.cells.filter fun c => c.1 < k).card := by
  -- fibre the cells of the first `k` rows over their row index
  rw [Finset.card_eq_sum_card_fiberwise fun c hc =>
    Finset.mem_range.mpr (Finset.mem_filter.mp hc).2]
  refine Finset.sum_congr rfl fun i hi => ?_
  -- for `i < k`, the fibre of `i` is the row `YoungDiagram.row μ i`
  rw [μ.rowLen_eq_card, row, Finset.filter_filter]
  refine congrArg Finset.card (Finset.filter_congr fun c _ => ?_)
  exact (and_iff_right_of_imp fun h => h ▸ Finset.mem_range.mp hi).symm

/-- The cells of a Young diagram, counted over any range of rows that contains all of them.  This
is `YoungDiagram.sum_rowLens_eq_card` with the range of summation chosen by hand instead of being
the exact number of rows `μ.colLen 0`. -/
theorem card_eq_sum_range_rowLen (μ : YoungDiagram) {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    μ.card = ∑ i ∈ Finset.range N, μ.rowLen i := by
  rw [sum_range_rowLen_eq_card_filter_fst]
  refine (congrArg Finset.card (Finset.filter_true_of_mem fun c hc => ?_)).symm
  exact (lt_colLen_zero_of_mem hc).trans_le hN

/-- **The sizes of Young diagrams with a linear relation between their rows, shifted by one.** If
`μ_(i+1) + ρ_i = ν_i + ν'_(i+1)` for every `i`, then summing over `i` gives
`(|μ| - μ_0) + |ρ| = |ν| + (|ν'| - ν'_0)`, stated here without subtraction. -/
theorem card_add_card_add_rowLen_zero_eq {μ ρ ν ν' : YoungDiagram}
    (h : ∀ i, μ.rowLen (i + 1) + ρ.rowLen i = ν.rowLen i + ν'.rowLen (i + 1)) :
    μ.card + ρ.card + ν'.rowLen 0 = ν.card + ν'.card + μ.rowLen 0 := by
  obtain ⟨n, hμ, hρ, hν, hν'⟩ :
      ∃ n, μ.colLen 0 ≤ n ∧ ρ.colLen 0 ≤ n ∧ ν.colLen 0 ≤ n ∧ ν'.colLen 0 ≤ n :=
    ⟨μ.colLen 0 + ρ.colLen 0 + ν.colLen 0 + ν'.colLen 0, by omega, by omega, by omega, by omega⟩
  have hsum := Finset.sum_congr (rfl : Finset.range n = _) fun i _ => h i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← ρ.card_eq_sum_range_rowLen hρ,
    ← ν.card_eq_sum_range_rowLen hν] at hsum
  rw [μ.card_eq_sum_range_rowLen (hμ.trans n.le_succ),
    ν'.card_eq_sum_range_rowLen (hν'.trans n.le_succ), Finset.sum_range_succ',
    Finset.sum_range_succ']
  omega

/-- The sum of the column lengths of a Young diagram over any `k ≥ μ.rowLen 0` equals `μ.card`. -/
theorem sum_colLen_eq_card (μ : YoungDiagram) {k : ℕ} (hk : μ.rowLen 0 ≤ k) :
    ∑ j : Fin k, μ.colLen j = μ.card := by
  rw [Fin.sum_univ_eq_sum_range, ← μ.card_transpose,
    card_eq_sum_range_rowLen μ.transpose (by simpa using hk)]
  simp only [rowLen_transpose]

/-- A row of a Young diagram has at most as many cells as the diagram. -/
theorem rowLen_le_card (μ : YoungDiagram) (i : ℕ) : μ.rowLen i ≤ μ.card := by
  rw [μ.rowLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- A column of a Young diagram has at most as many cells as the diagram. -/
theorem colLen_le_card (μ : YoungDiagram) (j : ℕ) : μ.colLen j ≤ μ.card := by
  rw [μ.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- **The cells of a Young diagram carrying a given property, counted row by row.**  The range of
summation is any range of rows containing all of them, as in
`YoungDiagram.card_eq_sum_range_rowLen`; a row past the last one contributes nothing, being
empty. -/
theorem card_filter_cells (μ : YoungDiagram) (p : ℕ × ℕ → Prop) [DecidablePred p] {N : ℕ}
    (hN : μ.colLen 0 ≤ N) :
    (μ.cells.filter p).card
      = ∑ i ∈ Finset.range N, ((Finset.range (μ.rowLen i)).filter fun j => p (i, j)).card := by
  -- fibre the cells satisfying `p` over their row index
  rw [Finset.card_eq_sum_card_fiberwise fun c hc =>
    Finset.mem_range.mpr ((lt_colLen_zero_of_mem (Finset.mem_filter.mp hc).1).trans_le hN)]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- the fibre of `i` is the part of the row `YoungDiagram.row μ i` satisfying `p`
  rw [Finset.filter_comm, ← row, row_eq_prod, Finset.singleton_product, Finset.filter_map,
    Finset.card_map]
  simp only [Function.comp_def, Function.Embedding.sectR_apply]

/-- The first `k` column lengths of a Young diagram count its cells in the first `k` columns. -/
theorem sum_range_colLen_eq_card_filter_snd (μ : YoungDiagram) (k : ℕ) :
    ∑ j ∈ Finset.range k, μ.colLen j = (μ.cells.filter fun c => c.2 < k).card := by
  simp only [← rowLen_transpose, sum_range_rowLen_eq_card_filter_fst]
  exact Finset.card_equiv (Equiv.prodComm ℕ ℕ) (by simp)

/-- The first `k` columns of a Young diagram have `∑ᵢ min k μᵢ` cells, for `μᵢ` the length of
row `i`. -/
theorem sum_map_min_rowLens (μ : YoungDiagram) (k : ℕ) :
    (μ.rowLens.map (min k)).sum = ∑ j ∈ Finset.range k, μ.colLen j := by
  rw [sum_range_colLen_eq_card_filter_snd, card_filter_cells μ _ le_rfl, ← Multiset.sum_coe,
    ← Multiset.map_coe, sum_map_coe_rowLens]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_range (min k (μ.rowLen i))]
  exact congrArg Finset.card (by ext; simp [and_comm])

/-- A Young diagram has at most as many cells as the rectangle on its first column and its first
row. -/
theorem card_le_colLen_zero_mul_rowLen_zero (μ : YoungDiagram) :
    μ.card ≤ μ.colLen 0 * μ.rowLen 0 := by
  rw [μ.card_eq_sum_range_rowLen le_rfl]
  simpa using Finset.sum_le_card_nsmul (Finset.range (μ.colLen 0)) μ.rowLen (μ.rowLen 0)
    fun i _ => μ.rowLen_anti 0 i i.zero_le

/-- **A product over the cells of a Young diagram, read row by row.**  The cells are fibred over
their row index by `Prod.fst`, and the fibre of `i` is the row `YoungDiagram.row μ i`, which is
`{i} ×ˢ Finset.range (μ.rowLen i)`.  The range of rows is any range containing all of them, as in
`YoungDiagram.card_eq_sum_range_rowLen`; a row past the last one contributes an empty product. -/
@[to_additive /-- **A sum over the cells of a Young diagram, read row by row.**  The cells are
fibred over their row index by `Prod.fst`, and the fibre of `i` is the row `YoungDiagram.row μ i`,
which is `{i} ×ˢ Finset.range (μ.rowLen i)`.  The range of rows is any range containing all of
them; a row past the last one contributes an empty sum. -/]
theorem prod_cells_eq_prod_range {M : Type*} [CommMonoid M] (μ : YoungDiagram) {N : ℕ}
    (hN : μ.colLen 0 ≤ N) (f : ℕ × ℕ → M) :
    ∏ c ∈ μ.cells, f c = ∏ i ∈ Finset.range N, ∏ j ∈ Finset.range (μ.rowLen i), f (i, j) := by
  rw [← Finset.prod_fiberwise_of_maps_to
    (fun c hc => Finset.mem_range.mpr ((lt_colLen_zero_of_mem hc).trans_le hN)) f]
  refine Finset.prod_congr rfl fun i _ => ?_
  -- the fibre of `i` is `YoungDiagram.row`, defined as exactly this filter
  rw [← row, row_eq_prod, Finset.prod_product, Finset.prod_singleton]

/-- The sum of the row indices of the cells of a Young diagram is `∑ᵢ i μᵢ`, where `μᵢ` is the
length of row `i` and the rows are numbered from `0`. -/
theorem sum_cells_fst_eq_sum_range (μ : YoungDiagram) {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    ∑ c ∈ μ.cells, c.1 = ∑ i ∈ Finset.range N, i * μ.rowLen i := by
  simp [μ.sum_cells_eq_sum_range hN, mul_comm]

/-- The sum of the column indices of the cells of a Young diagram is `∑ᵢ (μᵢ choose 2)`, where `μᵢ`
is the length of row `i` and the columns are numbered from `0`. -/
theorem sum_cells_snd_eq_sum_range (μ : YoungDiagram) {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    ∑ c ∈ μ.cells, c.2 = ∑ i ∈ Finset.range N, (μ.rowLen i).choose 2 := by
  simp [μ.sum_cells_eq_sum_range hN, Finset.sum_range_id, Nat.choose_two_right]

/-- A product over the cells of the transposed diagram is a product over the cells of the diagram
with the two coordinates exchanged. -/
@[to_additive (attr := simp) /-- A sum over the cells of the transposed diagram is a sum over the
cells of the diagram with the two coordinates exchanged. -/]
theorem prod_cells_transpose {M : Type*} [CommMonoid M] (μ : YoungDiagram) (f : ℕ × ℕ → M) :
    ∏ c ∈ μ.transpose.cells, f c = ∏ c ∈ μ.cells, f c.swap :=
  Finset.prod_equiv (Equiv.prodComm ℕ ℕ) (by simp) (by simp)

/-- The sum of the row indices of the cells of a Young diagram is `∑ⱼ (μ'ⱼ choose 2)`, where `μ'ⱼ`
is the length of column `j` and the rows are numbered from `0`. For the diagram of a partition this
is the statistic `n(μ)` of Macdonald. -/
theorem sum_cells_fst_eq_sum_range_choose_colLen (μ : YoungDiagram) {N : ℕ}
    (hN : μ.rowLen 0 ≤ N) :
    ∑ c ∈ μ.cells, c.1 = ∑ j ∈ Finset.range N, (μ.colLen j).choose 2 := by
  simpa using μ.transpose.sum_cells_snd_eq_sum_range (N := N) (by simpa using hN)

/-- The first `k` entries of `YoungDiagram.rowLens` sum to the total length of the first `k` rows,
rows past the last one being empty. -/
theorem sum_take_rowLens (μ : YoungDiagram) (k : ℕ) :
    (μ.rowLens.take k).sum = ∑ i ∈ Finset.range k, μ.rowLen i := by
  rw [rowLens, ← List.map_take, List.take_range]
  -- the rows past the last one are empty, so summing up to `k` or to `min k (μ.colLen 0)` agrees
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (min_le_left k _)) fun i hi hi' =>
    rowLen_eq_zero_iff.mpr
      (by simpa [lt_min_iff, Finset.mem_range.mp hi] using Finset.mem_range.not.mp hi')]
  -- a sum over `List.range` is a sum over `Finset.range`, read through `Multiset.range`
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe,
    Multiset.sum_coe]

/-- The first `k` entries of `YoungDiagram.rowLens` count the cells in the first `k` rows.  This
is `YoungDiagram.sum_range_rowLen_eq_card_filter_fst` with the truncation taken on the
list of row lengths, the form in which partial sums enter the dominance order on partitions. -/
theorem sum_take_rowLens_eq_card_filter_fst (μ : YoungDiagram) (k : ℕ) :
    (μ.rowLens.take k).sum = (μ.cells.filter fun c => c.1 < k).card := by
  rw [sum_take_rowLens, sum_range_rowLen_eq_card_filter_fst]

/-- The first `r + 1` row lengths sum to the first `r` plus the length of row `r`. Past the last
row both sides are the size of the diagram, so no bound on `r` is needed. -/
theorem sum_take_succ_rowLens (μ : YoungDiagram) (r : ℕ) :
    (μ.rowLens.take (r + 1)).sum = (μ.rowLens.take r).sum + μ.rowLen r := by
  simp only [sum_take_rowLens, Finset.sum_range_succ]

/-- Two Young diagrams are equal exactly when, for every `k`, their first `k` rows have the same
total length. -/
theorem eq_iff_forall_sum_range_rowLen_eq {μ ν : YoungDiagram} :
    μ = ν ↔ ∀ k, ∑ i ∈ Finset.range k, μ.rowLen i = ∑ i ∈ Finset.range k, ν.rowLen i := by
  refine ⟨fun h _ => h ▸ rfl, fun h => rowLen_injective (funext fun k => ?_)⟩
  have hk := h (k + 1)
  rwa [Finset.sum_range_succ, Finset.sum_range_succ, h k, Nat.add_left_cancel_iff] at hk

/-- Two Young diagrams are equal exactly when, for every `k`, their first `k` columns have the same
total length. -/
theorem eq_iff_forall_sum_range_colLen_eq {μ ν : YoungDiagram} :
    μ = ν ↔ ∀ k, ∑ j ∈ Finset.range k, μ.colLen j = ∑ j ∈ Finset.range k, ν.colLen j := by
  simp only [← rowLen_transpose, ← eq_iff_forall_sum_range_rowLen_eq, transpose_eq_iff]

/-- The cells of a Young diagram lying in a fixed column and in one of the first `k` rows are the
top `min k (colLen j)` cells of that column. -/
theorem card_filter_fst_lt_filter_snd_eq (lam : YoungDiagram) (k j : ℕ) :
    (((lam.cells.filter fun c => c.1 < k)).filter fun c => c.2 = j).card
      = min k (lam.colLen j) := by
  have himg : (((lam.cells.filter fun c => c.1 < k)).filter fun c => c.2 = j)
      = (Finset.range (min k (lam.colLen j))).image fun i => (i, j) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, lt_min_iff, mem_cells]
    constructor
    · rintro ⟨⟨hc, hk⟩, hj⟩
      refine ⟨c.1, ⟨hk, ?_⟩, ?_⟩
      · exact mem_iff_lt_colLen.mp (hj ▸ hc)
      · rw [← hj]
    · rintro ⟨i, ⟨hik, hicol⟩, rfl⟩
      exact ⟨⟨mem_iff_lt_colLen.mpr hicol, hik⟩, rfl⟩
  rw [himg, Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h, Finset.card_range]

/-- **The counting core of the dominance lemma.** Let the elements of a finite type `α` be
labelled by a *row* `r a : ℕ` and placed in the cells of a Young diagram `lam` by an injection
`f`, in such a way that the row of an element together with the column of its cell determines
the element.  Then the elements of row less than `k` are no more numerous than the cells of `lam`
in its first `k` rows.

The hypothesis `hcol` is the condition that elements sharing a row occupy pairwise distinct
columns; it is what bounds by `k` the number of elements landing in any one column. -/
theorem card_filter_le_sum_take_rowLens {α : Type*} [Fintype α] (lam : YoungDiagram)
    (r : α → ℕ) (f : α → ℕ × ℕ) (hmem : ∀ a, f a ∈ lam.cells) (hinj : Function.Injective f)
    (hcol : ∀ a b, r a = r b → (f a).2 = (f b).2 → a = b) (k : ℕ) :
    (Finset.univ.filter fun a => r a < k).card ≤ (lam.rowLens.take k).sum := by
  classical
  rw [sum_take_rowLens_eq_card_filter_fst]
  -- Every column index in sight is smaller than the length of the top row.
  have hlt : ∀ c ∈ lam.cells, c.2 ∈ Finset.range (lam.rowLen 0) := by
    intro c hc
    refine Finset.mem_range.mpr (lt_of_lt_of_le ?_ (lam.rowLen_anti 0 c.1 c.1.zero_le))
    exact mem_iff_lt_rowLen.mp ((mem_cells c).mp hc)
  -- Split both sides into their columns.
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a => (f a).2)
      (t := Finset.range (lam.rowLen 0)) fun a _ => hlt _ (hmem a),
    Finset.card_eq_sum_card_fiberwise (f := fun c : ℕ × ℕ => c.2)
      (t := Finset.range (lam.rowLen 0)) fun c hc =>
      hlt c (Finset.mem_filter.mp hc).1]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [card_filter_fst_lt_filter_snd_eq lam k j]
  have hfib : ∀ a ∈ ((Finset.univ.filter fun a => r a < k).filter fun a => (f a).2 = j : Finset α),
      r a < k ∧ (f a).2 = j := by
    intro a ha
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ha
  -- In a fixed column, the elements are separated by their rows, and they fit in the column.
  refine le_min (le_of_le_of_eq ?_ (Finset.card_range k))
    (le_of_le_of_eq ?_ lam.colLen_eq_card.symm)
  · refine Finset.card_le_card_of_injOn r (fun a ha => ?_) fun a ha b hb hab => ?_
    · exact Finset.mem_range.mpr (hfib a ha).1
    · exact hcol a b hab (((hfib a ha).2).trans (hfib b hb).2.symm)
  · refine Finset.card_le_card_of_injOn f (fun a ha => ?_) hinj.injOn
    exact mem_col_iff.mpr ⟨(mem_cells _).mp (hmem a), (hfib a ha).2⟩

/-- A row of a sub-diagram is no longer than the corresponding row. -/
theorem rowLen_le_of_le {μ ν : YoungDiagram} (h : ν ≤ μ) (i : ℕ) : ν.rowLen i ≤ μ.rowLen i :=
  le_of_forall_lt fun _ hj => mem_iff_lt_rowLen.mp (h (mem_iff_lt_rowLen.mpr hj))

/-- A Young diagram is contained in another as soon as each of its rows is no longer than the
corresponding row of the other. -/
theorem le_of_forall_rowLen_le {μ ν : YoungDiagram} (h : ∀ i, ν.rowLen i ≤ μ.rowLen i) : ν ≤ μ := by
  rintro ⟨i, j⟩ hc
  exact mem_iff_lt_rowLen.mpr ((mem_iff_lt_rowLen.mp hc).trans_le (h i))

/-- One Young diagram is contained in another exactly when each of its rows is no longer than the
corresponding row of the other. -/
theorem le_iff_forall_rowLen_le {μ ν : YoungDiagram} : ν ≤ μ ↔ ∀ i, ν.rowLen i ≤ μ.rowLen i :=
  ⟨fun h => rowLen_le_of_le h, le_of_forall_rowLen_le⟩

/-- The number of skew cells of `μ / ν` is the difference of the sizes of the two diagrams. -/
theorem card_cells_sdiff {μ ν : YoungDiagram} (h : ν ≤ μ) :
    (μ.cells \ ν.cells).card = μ.card - ν.card :=
  Finset.card_sdiff_of_subset (cells_subset_iff.mpr h)

/-- A cell `(i, j)` lies in the skew shape `μ / ν` exactly when its column `j` is at least the
length of row `i` of `ν` and less than the length of row `i` of `μ`. No inclusion of `ν` in `μ`
is needed. -/
theorem mem_cells_sdiff {μ ν : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ μ.cells \ ν.cells ↔ ν.rowLen i ≤ j ∧ j < μ.rowLen i := by
  simp only [Finset.mem_sdiff, mem_cells, mem_iff_lt_rowLen]
  exact ⟨fun h => ⟨Nat.not_lt.mp h.2, h.1⟩, fun h => ⟨h.2, Nat.not_lt.mpr h.1⟩⟩

/-- Two rows of skew shapes with the same number of cells correspond cell by cell, preserving the
offset from the beginning of the row. -/
theorem mem_cells_sdiff_of_rowLen_sub_eq {μ ν μ' ν' : YoungDiagram} {i j i' : ℕ}
    (hrow : μ.rowLen i - ν.rowLen i = μ'.rowLen i' - ν'.rowLen i')
    (hij : (i, j) ∈ μ.cells \ ν.cells) :
    (i', ν'.rowLen i' + (j - ν.rowLen i)) ∈ μ'.cells \ ν'.cells := by
  obtain ⟨hiν, hiμ⟩ := mem_cells_sdiff.mp hij
  rw [mem_cells_sdiff]
  constructor <;> omega

/-- A sub-diagram with at least as many cells is the whole diagram. -/
theorem eq_of_le_of_card_le {μ ν : YoungDiagram} (h : μ ≤ ν) (hc : ν.card ≤ μ.card) : μ = ν :=
  YoungDiagram.ext (Finset.eq_of_subset_of_card_le (cells_subset_iff.mpr h) hc)

/-- A column of a sub-diagram is no longer than the corresponding column. -/
theorem colLen_le_of_le {μ ν : YoungDiagram} (h : ν ≤ μ) (j : ℕ) : ν.colLen j ≤ μ.colLen j := by
  rw [← rowLen_transpose, ← rowLen_transpose]
  exact rowLen_le_of_le (YoungDiagram.transpose_mono h) j

/-- The cells of the skew diagram `μ / ν` number `∑ⱼ (μ'ⱼ - ν'ⱼ)`, summed over any range of
columns covering `μ`. -/
theorem sum_range_colLen_tsub_colLen {μ ν : YoungDiagram} (h : ν ≤ μ) {N : ℕ}
    (hN : μ.rowLen 0 ≤ N) : ∑ j ∈ Finset.range N, (μ.colLen j - ν.colLen j) = μ.card - ν.card := by
  have hμ := μ.sum_colLen_eq_card hN
  have hν := ν.sum_colLen_eq_card ((rowLen_le_of_le h 0).trans hN)
  rw [Fin.sum_univ_eq_sum_range] at hμ hν
  rw [Finset.sum_tsub_distrib _ fun j _ ↦ colLen_le_of_le h j, hμ, hν]

/-- A row of a Young diagram is at least `k` long exactly when it contains its first `k` cells. -/
theorem le_rowLen_iff_forall_mem {ν : YoungDiagram} {i k : ℕ} :
    k ≤ ν.rowLen i ↔ ∀ j < k, ((i, j) : ℕ × ℕ) ∈ ν :=
  ⟨fun h _ hj => mem_iff_lt_rowLen.mpr (hj.trans_le h),
    fun h => le_of_forall_lt fun j hj => mem_iff_lt_rowLen.mp (h j hj)⟩

open Finset in
/-- Every column of a Young diagram has positive height. -/
@[simp]
theorem card_filter_colLen_eq_zero (μ : YoungDiagram) :
    #{j : Fin (μ.rowLen 0) | μ.colLen j = 0} = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j _ => ?_)
  have h0 : (0, (j : ℕ)) ∈ μ := mem_iff_lt_rowLen.mpr j.isLt
  rw [mem_iff_lt_colLen] at h0
  omega

open Finset in
/-- **The columns of a given height.** The columns of height `m + 1` of a Young diagram `μ` are
the columns `j` with `μ.rowLen (m + 1) ≤ j < μ.rowLen m`, so there are
`μ.rowLen m - μ.rowLen (m + 1)` of them. -/
@[simp]
theorem card_filter_colLen_eq_rowLen_sub (μ : YoungDiagram) (m : ℕ) :
    #{j : Fin (μ.rowLen 0) | μ.colLen j = m + 1} = μ.rowLen m - μ.rowLen (m + 1) := by
  -- the columns of height `m + 1` are the columns `j` with `μ.rowLen (m + 1) ≤ j < μ.rowLen m`
  rw [← card_map Fin.valEmbedding, ← Nat.card_Ico]
  congr 1
  ext c
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have h1 : (m, (j : ℕ)) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
    have h2 : (m + 1, (j : ℕ)) ∉ μ := fun h => by rw [mem_iff_lt_colLen] at h; omega
    rw [mem_iff_lt_rowLen] at h1 h2
    exact ⟨not_lt.mp h2, h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨c, h2.trans_le (μ.rowLen_anti 0 m (Nat.zero_le m))⟩, ?_, rfl⟩
    have h1' : (m + 1, c) ∉ μ := fun h => by rw [mem_iff_lt_rowLen] at h; omega
    have h2' : (m, c) ∈ μ := mem_iff_lt_rowLen.mpr h2
    rw [mem_iff_lt_colLen] at h1' h2'
    have hc : μ.colLen c = m + 1 := by omega
    simpa only [Fin.val_mk] using hc

open Finset in
/-- Grouping a product over the columns of a Young diagram with fewer than `n` rows by column
height:
`∏ j : Fin (μ.rowLen 0), f (μ.colLen j) = ∏ p ∈ range n, f p ^ #{j | μ.colLen j = p}`. -/
theorem prod_colLen_eq_prod_pow {M : Type*} [CommMonoid M] (μ : YoungDiagram) {n : ℕ}
    (hμ : μ.colLen 0 < n) (f : ℕ → M) :
    ∏ j : Fin (μ.rowLen 0), f (μ.colLen j) =
      ∏ p ∈ range n, f p ^ #{j : Fin (μ.rowLen 0) | μ.colLen j = p} :=
  (TauCeti.prod_pow_card_filter_eq_prod_comp (s := univ)
    (g := fun j : Fin (μ.rowLen 0) ↦ μ.colLen j)
    (fun j _ ↦ mem_range.mpr ((μ.colLen_anti 0 j (Nat.zero_le _)).trans_lt hμ)) f).symm

open Finset in
/-- **The columns of a Young diagram all have even length exactly when its rows come in equal
pairs**: `μ_(2i+1) = μ_(2i)` for every `i`. Indeed `μ_(2i) - μ_(2i+1)` counts the columns of the
odd height `2i + 1` (`YoungDiagram.card_filter_colLen_eq_rowLen_sub`). -/
theorem forall_even_colLen_iff {μ : YoungDiagram} :
    (∀ j, Even (μ.colLen j)) ↔ ∀ i, μ.rowLen (2 * i + 1) = μ.rowLen (2 * i) := by
  -- Rows `2i` and `2i + 1` are equal exactly when no column has height `2i + 1`.
  have hodd : ∀ i, μ.rowLen (2 * i + 1) = μ.rowLen (2 * i) ↔
      ∀ j : Fin (μ.rowLen 0), μ.colLen j ≠ 2 * i + 1 := fun i => by
    have hcard := card_filter_colLen_eq_rowLen_sub μ (2 * i)
    have hanti : μ.rowLen (2 * i + 1) ≤ μ.rowLen (2 * i) := μ.rowLen_anti _ _ (Nat.le_succ _)
    constructor
    · intro he j hj
      have hpos : 0 < #{j : Fin (μ.rowLen 0) | μ.colLen j = 2 * i + 1} :=
        card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
      omega
    · intro hne
      have hzero : #{j : Fin (μ.rowLen 0) | μ.colLen j = 2 * i + 1} = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j _ => hne j)
      omega
  constructor
  · exact fun h i => (hodd i).mpr fun j hj => Nat.not_even_two_mul_add_one i (hj ▸ h j)
  · intro h j
    rcases Nat.even_or_odd (μ.colLen j) with he | ⟨i, hi⟩
    · exact he
    -- A column of positive height starts in the first row.
    have hj : j < μ.rowLen 0 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
    exact absurd hi ((hodd i).mp (h i) ⟨j, hj⟩)

open Finset in
/-- **The number of columns of odd length is the alternating sum of the row lengths**,
`μ₀ - μ₁ + μ₂ - ⋯`. The ranges of columns and of rows are any ranges containing all of them. -/
theorem card_filter_odd_colLen_eq_sum {R : Type*} [Ring R] (μ : YoungDiagram) {K N : ℕ}
    (hK : μ.rowLen 0 ≤ K) (hN : μ.colLen 0 ≤ N) :
    (#{j ∈ range K | Odd (μ.colLen j)} : R) =
      ∑ i ∈ range N, (-1) ^ i * (μ.rowLen i : R) := by
  -- Both sides are the sum of `(-1) ^ i` over the cells `(i, j)`, read by columns and by rows.
  calc (#{j ∈ range K | Odd (μ.colLen j)} : R)
      = ∑ c ∈ μ.transpose.cells, (-1) ^ c.2 := by
        rw [μ.transpose.sum_cells_eq_sum_range (N := K) (by simpa using hK)]
        simp [neg_one_geom_sum, card_filter, ← Nat.not_even_iff_odd, ite_not]
    _ = ∑ i ∈ range N, (-1) ^ i * (μ.rowLen i : R) := by
        rw [sum_cells_transpose, μ.sum_cells_eq_sum_range hN]
        simp [Nat.cast_comm]

/-- A Young diagram has finitely many sub-diagrams, each being determined by its set of cells. -/
theorem finite_Iic (μ : YoungDiagram) : (Set.Iic μ).Finite := by
  have hinj : Set.InjOn cells (Set.Iic μ) := fun _ _ _ _ h => YoungDiagram.ext h
  refine Set.Finite.of_finite_image ?_ hinj
  refine Set.Finite.subset (μ.cells.powerset : Finset (Finset (ℕ × ℕ))).finite_toSet ?_
  rintro s ⟨ξ, hξ, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun c hc => Set.mem_Iic.mp hξ hc)

/-- Young diagrams form a locally finite order: the diagrams between two diagrams form a finite
set, since all of them are sub-diagrams of the larger one. This makes `Finset.Icc ν μ` available
to index sums over the intermediate diagrams of a skew shape `μ / ν`. -/
noncomputable instance instLocallyFiniteOrder : LocallyFiniteOrder YoungDiagram :=
  LocallyFiniteOrder.ofFiniteIcc fun _ μ => (finite_Iic μ).subset Set.Icc_subset_Iic_self

section FullColumns

variable {N d : ℕ} {μ ν : YoungDiagram}

/-- Let `ν` be `μ` with `d` columns of the full height `N` prepended, both with at most `N` rows.
Shifting a cell of `μ` by the `d` prepended columns gives a cell of `ν`, and conversely. -/
theorem add_mem_iff_of_rowLen_eq_add (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) {i j : ℕ} : (i, j + d) ∈ ν ↔ (i, j) ∈ μ := by
  rcases lt_or_ge i N with hi | hi
  · rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, h i hi]
    omega
  · exact iff_of_false (fun hc => absurd ((lt_colLen_zero_of_mem hc).trans_le hν) (not_lt.mpr hi))
      fun hc => absurd ((lt_colLen_zero_of_mem hc).trans_le hμ) (not_lt.mpr hi)

/-- If the first `N` rows of `ν` are `d` cells longer than those of `μ`, the first `d` columns of
`ν` contain the full height `N`. -/
theorem mem_of_rowLen_eq_add (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) {i j : ℕ}
    (hi : i < N) (hj : j < d) : (i, j) ∈ ν := by
  rw [mem_iff_lt_rowLen, h i hi]
  omega

/-- If `ν` is `μ` with `d` columns of the full height `N` prepended, these columns have height
`N`. -/
theorem colLen_eq_of_rowLen_eq_add (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) {j : ℕ} (hj : j < d) : ν.colLen j = N :=
  eq_of_forall_lt_iff fun i => by
    rw [← mem_iff_lt_colLen]
    exact ⟨fun hc => (lt_colLen_zero_of_mem hc).trans_le hν, fun hi => mem_of_rowLen_eq_add h hi hj⟩

/-- If `ν` is `μ` with `d` columns of the full height `N` prepended (both with at most `N` rows),
the column `j + d` of `ν` is the column `j` of `μ`. -/
theorem colLen_add_of_rowLen_eq_add (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) (j : ℕ) : ν.colLen (j + d) = μ.colLen j :=
  eq_of_forall_lt_iff fun i => by
    rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen]
    exact add_mem_iff_of_rowLen_eq_add hμ hν h

/-- If `ν` is `μ` with `d` columns of the full height `N` prepended and `μ` itself has no column
of height `N`, then `μ` has as many cells whose column length satisfies `p` as `ν` has in columns
of height strictly less than `N` satisfying `p`. -/
theorem card_filter_cells_colLen_of_rowLen_eq_add {p : ℕ → Prop} [DecidablePred p]
    (hν : ν.colLen 0 ≤ N) (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d)
    (hμ : μ ≠ ⊥ → μ.colLen 0 < N) :
    (μ.cells.filter fun x ↦ p (μ.colLen x.2)).card =
      (ν.cells.filter fun x ↦ p (ν.colLen x.2) ∧ ν.colLen x.2 < N).card := by
  have hμN : μ.colLen 0 ≤ N := by
    by_cases hbot : μ = ⊥
    · simp [hbot]
    · exact (hμ hbot).le
  refine Finset.card_nbij (fun x ↦ (x.1, x.2 + d)) (fun x hx ↦ ?_)
    (fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq ↦ by
      simp only [Prod.mk.injEq, add_left_inj] at heq; exact Prod.ext heq.1 heq.2)
    (fun y hy ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, mem_cells] at hx ⊢
    have hne : μ ≠ ⊥ := fun hbot ↦ notMem_bot x (hbot ▸ hx.1)
    have hcol := colLen_add_of_rowLen_eq_add hμN hν h x.2
    exact ⟨(add_mem_iff_of_rowLen_eq_add hμN hν h).mpr hx.1, hcol.symm ▸ hx.2,
      hcol.symm ▸ (μ.colLen_anti 0 x.2 (Nat.zero_le _)).trans_lt (hμ hne)⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, mem_cells] at hy
    have hd : d ≤ y.2 := by
      by_contra hlt
      exact hy.2.2.ne (colLen_eq_of_rowLen_eq_add hν h (not_le.mp hlt))
    refine ⟨(y.1, y.2 - d), ?_, Prod.ext rfl (Nat.sub_add_cancel hd)⟩
    simp only [Finset.mem_coe, Finset.mem_filter, mem_cells]
    have hcol := colLen_add_of_rowLen_eq_add hμN hν h (y.2 - d)
    rw [Nat.sub_add_cancel hd] at hcol
    exact ⟨(add_mem_iff_of_rowLen_eq_add hμN hν h).mp
      (by rw [Nat.sub_add_cancel hd]; exact hy.1), hcol ▸ hy.2.1⟩

end FullColumns

/-- **The cells of a Young diagram with at most one column.**  Every row is then either empty or
the single cell in column `0`, so a cell is a cell of the first column, and the diagram reaches
exactly as far down as that column does. -/
theorem mem_iff_of_rowLen_le_one {μ : YoungDiagram} (h : μ.rowLen 0 ≤ 1) {i j : ℕ} :
    (i, j) ∈ μ ↔ i < μ.colLen 0 ∧ j = 0 := by
  grind [mem_cells, mem_iff_lt_colLen, mem_iff_lt_rowLen, μ.rowLen_anti 0 i (Nat.zero_le _)]

/-- The cells of a Young diagram with at most one column are exactly the cells `(i, 0)` with
`i < μ.colLen 0`: the whole of its first column, and nothing else. -/
theorem cells_eq_of_rowLen_le_one {μ : YoungDiagram} (h : μ.rowLen 0 ≤ 1) :
    μ.cells = Finset.range (μ.colLen 0) ×ˢ {0} := by
  ext ⟨i, j⟩
  simp [mem_cells, mem_iff_of_rowLen_le_one h, eq_comm]

/-- A Young diagram with at most one column has one cell in each of its `μ.colLen 0` rows. -/
theorem card_eq_colLen_of_rowLen_le_one {μ : YoungDiagram} (h : μ.rowLen 0 ≤ 1) :
    μ.card = μ.colLen 0 := by
  simp [YoungDiagram.card, cells_eq_of_rowLen_le_one h]

/-- **The cells of a Young diagram with at most one row.**  Every column is then either empty or
the single cell in row `0`, so a cell is a cell of the first row, and the diagram reaches exactly
as far right as that row does. -/
theorem mem_iff_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) {i j : ℕ} :
    (i, j) ∈ μ ↔ i = 0 ∧ j < μ.rowLen 0 := by
  grind [mem_cells, mem_iff_lt_colLen, mem_iff_lt_rowLen, μ.colLen_anti 0 j (Nat.zero_le _)]

/-- The cells of a Young diagram with at most one row are exactly the cells `(0, j)` with
`j < μ.rowLen 0`: the whole of its first row, and nothing else. -/
theorem cells_eq_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    μ.cells = {0} ×ˢ Finset.range (μ.rowLen 0) := by
  ext ⟨i, j⟩
  simp [mem_cells, mem_iff_of_colLen_le_one h, eq_comm, and_comm]

/-- A Young diagram with at most one row has one cell in each of its `μ.rowLen 0` columns. -/
theorem card_eq_rowLen_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    μ.card = μ.rowLen 0 := by
  simp [YoungDiagram.card, cells_eq_of_colLen_le_one h]

/-- Every column `j < μ.rowLen 0` of a Young diagram with at most one row has height `1`. -/
theorem colLen_eq_one_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) {j : ℕ}
    (hj : j < μ.rowLen 0) : μ.colLen j = 1 :=
  le_antisymm ((μ.colLen_anti 0 j (Nat.zero_le _)).trans h)
    (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hj))

/-- The **content** of the cell `(i, j)`: its column index minus its row index, `j - i`. -/
def cellContent (c : ℕ × ℕ) : ℤ := c.2 - c.1

theorem cellContent_def (c : ℕ × ℕ) : cellContent c = c.2 - c.1 := (rfl)

@[simp]
theorem cellContent_mk (i j : ℕ) : cellContent (i, j) = j - i := (rfl)

@[simp]
theorem cellContent_swap (c : ℕ × ℕ) : cellContent c.swap = -cellContent c := by
  simp [cellContent_def]

/-- Transposing a Young diagram negates the sum of the contents of its cells. -/
theorem sum_cellContent_transpose (μ : YoungDiagram) :
    ∑ c ∈ μ.transpose.cells, cellContent c = -∑ c ∈ μ.cells, cellContent c := by
  simp only [sum_cells_transpose, cellContent_swap, Finset.sum_neg_distrib]

/-- The product of `n + j - i` over the cells `(i, j)`, with subtraction in the natural numbers, is
the product of `n` plus the content of the cell, taken in the ring. The factors agree when the
diagram has at most `n` rows, and otherwise both products vanish. -/
theorem natCast_prod_cells_add_sub {R : Type*} [CommRing R] (μ : YoungDiagram) (n : ℕ) :
    ((∏ c ∈ μ.cells, (n + c.2 - c.1) : ℕ) : R) = ∏ c ∈ μ.cells, ((n : R) + cellContent c) := by
  -- Read both products by columns, that is, by the rows of the transpose.
  rw [← μ.transpose_transpose]
  simp only [prod_cells_transpose μ.transpose, prod_cells_eq_prod_range _ le_rfl]
  rw [Nat.cast_prod]
  simp only [Prod.swap_prod_mk, ← Finset.prod_range_natCast_sub, Nat.cast_add, cellContent_mk,
    Int.cast_sub, Int.cast_natCast, add_sub_assoc]

/-- Swapping the two coordinates identifies the cells of the transpose `μᵗ` with the cells
of `μ`. -/
def transposeCellsEquiv (μ : YoungDiagram) : ↥μ.transpose.cells ≃ ↥μ.cells :=
  (Equiv.prodComm ℕ ℕ).subtypeEquiv fun _ => mem_transpose

@[simp]
theorem transposeCellsEquiv_apply (μ : YoungDiagram) (c : ↥μ.transpose.cells) :
    μ.transposeCellsEquiv c = ⟨(c : ℕ × ℕ).swap, mem_transpose.mp c.property⟩ :=
  (rfl)

@[simp]
theorem transposeCellsEquiv_symm_apply (μ : YoungDiagram) (c : ↥μ.cells) :
    μ.transposeCellsEquiv.symm c = ⟨(c : ℕ × ℕ).swap, mem_transpose.mpr c.property⟩ :=
  (rfl)

/-- Swapping the two coordinates is an isomorphism from the poset of cells of the transpose `μᵗ` to
the poset of cells of `μ`. -/
def transposeCellsOrderIso (μ : YoungDiagram) : ↥μ.transpose.cells ≃o ↥μ.cells where
  toEquiv := μ.transposeCellsEquiv
  map_rel_iff' := by simp [← Subtype.coe_le_coe]

@[simp]
theorem transposeCellsOrderIso_apply (μ : YoungDiagram) (c : ↥μ.transpose.cells) :
    μ.transposeCellsOrderIso c = ⟨(c : ℕ × ℕ).swap, mem_transpose.mp c.property⟩ := by
  simp [transposeCellsOrderIso]

@[simp]
theorem transposeCellsOrderIso_symm_apply (μ : YoungDiagram) (c : ↥μ.cells) :
    μ.transposeCellsOrderIso.symm c = ⟨(c : ℕ × ℕ).swap, mem_transpose.mpr c.property⟩ := by
  simp [transposeCellsOrderIso]

/-- The cells of the skew shape `μ / ⊥` are the cells of `μ`. -/
def sdiffBotCellsEquiv (μ : YoungDiagram) :
    ↥(μ.cells \ (⊥ : YoungDiagram).cells) ≃ ↥μ.cells :=
  Equiv.subtypeEquivRight fun _ => by simp

-- This lemma and the next are not `@[simp]`: `YoungDiagram.cells_bot` rewrites the type of the
-- skew cells, so their left-hand sides are not in simp normal form.
/-- `YoungDiagram.sdiffBotCellsEquiv` keeps the coordinates of a cell. -/
theorem sdiffBotCellsEquiv_apply (μ : YoungDiagram)
    (c : ↥(μ.cells \ (⊥ : YoungDiagram).cells)) :
    μ.sdiffBotCellsEquiv c = ⟨c, (Finset.mem_sdiff.mp c.property).1⟩ :=
  (rfl)

/-- The inverse of `YoungDiagram.sdiffBotCellsEquiv` keeps the coordinates of a cell. -/
theorem sdiffBotCellsEquiv_symm_apply (μ : YoungDiagram) (c : ↥μ.cells) :
    μ.sdiffBotCellsEquiv.symm c = ⟨c, by simp⟩ :=
  (rfl)

/-- The cells of `μ`, enumerated row by row: position `j` in row `i` is the cell `(i, j)`. -/
def sigmaRowCellsEquiv (μ : YoungDiagram) :
    (Σ i : Fin (μ.colLen 0), Fin (μ.rowLen i)) ≃ ↥μ.cells where
  toFun x := ⟨(x.1, x.2), mem_iff_lt_rowLen.mpr x.2.isLt⟩
  invFun c := ⟨⟨c.val.1, μ.lt_colLen_zero_of_mem c.property⟩,
    ⟨c.val.2, mem_iff_lt_rowLen.mp c.property⟩⟩

/-- Position `j` in row `i` is the cell `(i, j)`. -/
@[simp]
theorem sigmaRowCellsEquiv_apply (μ : YoungDiagram)
    (x : Σ i : Fin (μ.colLen 0), Fin (μ.rowLen i)) :
    μ.sigmaRowCellsEquiv x = ⟨(x.1, x.2), mem_iff_lt_rowLen.mpr x.2.isLt⟩ :=
  (rfl)

/-- The cell `(i, j)` is at position `j` in row `i`. -/
@[simp]
theorem sigmaRowCellsEquiv_symm_apply (μ : YoungDiagram) (c : ↥μ.cells) :
    μ.sigmaRowCellsEquiv.symm c = ⟨⟨c.val.1, μ.lt_colLen_zero_of_mem c.property⟩,
      ⟨c.val.2, mem_iff_lt_rowLen.mp c.property⟩⟩ :=
  (rfl)

/-- The Young diagram obtained by removing the first `q` rows of `μ`. -/
def dropRows (μ : YoungDiagram) (q : ℕ) : YoungDiagram where
  cells := (μ.cells.filter fun c ↦ q ≤ c.fst).image fun c ↦ (c.fst - q, c.snd)
  isLowerSet := by
    intro a b hab ha
    rcases Finset.mem_image.mp ha with ⟨c, hc, rfl⟩
    have hc' := Finset.mem_filter.mp hc
    have h1 : b.fst ≤ c.fst - q := hab.left
    have := hc'.right
    have hmem : (q + b.fst, b.snd) ∈ μ :=
      μ.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, hab.right⟩)
        ((YoungDiagram.mem_cells _).mp hc'.left)
    exact Finset.mem_image.mpr ⟨(q + b.fst, b.snd),
      Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hmem, Nat.le_add_right q b.fst⟩,
      by simp⟩

@[simp]
theorem mem_dropRows {μ : YoungDiagram} {q i j : ℕ} :
    (i, j) ∈ μ.dropRows q ↔ (q + i, j) ∈ μ := by
  rw [← YoungDiagram.mem_cells, ← YoungDiagram.mem_cells]
  simp only [dropRows, Finset.mem_image, Finset.mem_filter]
  refine ⟨fun ⟨c, ⟨hc, hq⟩, hce⟩ ↦ ?_, fun h ↦ ⟨(q + i, j), ⟨h, Nat.le_add_right q i⟩, by simp⟩⟩
  have h1 : c.fst - q = i := congrArg Prod.fst hce
  have h2 : c.snd = j := congrArg Prod.snd hce
  have hc_eq : (q + i, j) = c := Prod.ext (by omega) h2.symm
  rwa [hc_eq]

theorem mem_dropRows_sub {μ : YoungDiagram} {q i j : ℕ} (h : (i, j) ∈ μ) (hi : q ≤ i) :
    (i - q, j) ∈ μ.dropRows q :=
  mem_dropRows.mpr (by rwa [Nat.add_sub_of_le hi])

@[simp]
theorem rowLen_dropRows (μ : YoungDiagram) (q i : ℕ) :
    (μ.dropRows q).rowLen i = μ.rowLen (q + i) := by
  refine le_antisymm ?_ ?_ <;> by_contra h
  · have hlt : μ.rowLen (q + i) < (μ.dropRows q).rowLen i := not_le.mp h
    have hm := mem_dropRows.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp hm)
  · have hlt : (μ.dropRows q).rowLen i < μ.rowLen (q + i) := not_le.mp h
    have hm := mem_dropRows.mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp hm)

@[simp]
theorem colLen_dropRows (μ : YoungDiagram) (q j : ℕ) :
    (μ.dropRows q).colLen j = μ.colLen j - q := by
  refine le_antisymm ?_ ?_ <;> by_contra h
  · have hlt : μ.colLen j - q < (μ.dropRows q).colLen j := not_le.mp h
    have hm := mem_dropRows.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
    have := YoungDiagram.mem_iff_lt_colLen.mp hm
    omega
  · have : (μ.dropRows q).colLen j < μ.colLen j - q := not_le.mp h
    have hm : ((μ.dropRows q).colLen j, j) ∈ μ.dropRows q :=
      mem_dropRows.mpr (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp hm)

theorem colLen_dropRows_le {μ : YoungDiagram} {q j n : ℕ} (h : μ.colLen j ≤ q + n) :
    (μ.dropRows q).colLen j ≤ n := by
  rw [colLen_dropRows]; omega

/-- The cells of a Young diagram are those of its first `q` rows and those of the diagram below
them. -/
theorem card_eq_sum_range_rowLen_add_card_dropRows (μ : YoungDiagram) (q : ℕ) :
    μ.card = ∑ i ∈ Finset.range q, μ.rowLen i + (μ.dropRows q).card := by
  rw [μ.card_eq_sum_range_rowLen (Nat.le_add_left _ q),
    (μ.dropRows q).card_eq_sum_range_rowLen (colLen_dropRows_le (Nat.le_add_left _ q)),
    Finset.sum_range_add]
  simp only [rowLen_dropRows]

/-- Two Young diagrams with the same first row and the same diagram below it are equal. -/
theorem eq_of_rowLen_zero_eq_of_dropRows_one_eq {μ ν : YoungDiagram}
    (h₀ : μ.rowLen 0 = ν.rowLen 0) (h : μ.dropRows 1 = ν.dropRows 1) : μ = ν := by
  refine rowLen_injective (funext fun i ↦ ?_)
  cases i with
  | zero => exact h₀
  | succ i => simpa [Nat.add_comm] using congrArg (rowLen · i) h

/-- The skew cells of `outer / inner` are convex for the product order: if a cell `c₁` outside
`inner` lies weakly above and to the left of a cell `c₂` of `outer`, then both are skew cells. -/
theorem mem_cells_sdiff_of_le {inner outer : YoungDiagram} {c₁ c₂ : ℕ × ℕ} (hc : c₁ ≤ c₂)
    (h₁ : c₁ ∉ inner) (h₂ : c₂ ∈ outer) :
    c₁ ∈ outer.cells \ inner.cells ∧ c₂ ∈ outer.cells \ inner.cells := by
  simp only [Finset.mem_sdiff, mem_cells]
  exact ⟨⟨outer.isLowerSet hc h₂, h₁⟩, h₂, fun h => h₁ (inner.isLowerSet hc h)⟩

/-- For cells `a ≤ b` of the skew shape `outer / inner`, ordered componentwise, the cell in the
row of `b` and the column of `a` is also a cell of the skew shape. -/
theorem mk_mem_cells_sdiff_of_le {inner outer : YoungDiagram} {a b : ℕ × ℕ}
    (ha : a ∈ outer.cells \ inner.cells) (hb : b ∈ outer.cells \ inner.cells) (hab : a ≤ b) :
    (b.1, a.2) ∈ outer.cells \ inner.cells := by
  rw [Finset.mem_sdiff] at ha hb ⊢
  exact ⟨outer.up_left_mem le_rfl hab.2 hb.1, fun h => ha.2 (inner.up_left_mem hab.1 le_rfl h)⟩

/-- Along two skew cells `a ≤ b` of `outer / inner`, ordered componentwise, a function on the skew
cells that weakly increases along each row and strictly increases down each column weakly
increases, and strictly when `b` lies in a lower row than `a`. -/
theorem apply_le_apply_and_lt_of_le {inner outer : YoungDiagram} {σ : Type*} [Preorder σ]
    {g : ↥(outer.cells \ inner.cells) → σ}
    (hr : ∀ c d : ↥(outer.cells \ inner.cells), c.val.1 = d.val.1 → c.val.2 < d.val.2 →
      g c ≤ g d)
    (hc : ∀ c d : ↥(outer.cells \ inner.cells), c.val.2 = d.val.2 → c.val.1 < d.val.1 →
      g c < g d)
    {a b : ↥(outer.cells \ inner.cells)} (hab : a ≤ b) :
    g a ≤ g b ∧ (a.val.1 < b.val.1 → g a < g b) := by
  -- Pass through the cell in the row of `b` and the column of `a`.
  let c : ↥(outer.cells \ inner.cells) :=
    ⟨(b.val.1, a.val.2), mk_mem_cells_sdiff_of_le a.property b.property hab⟩
  have hrow : g c ≤ g b := by
    rcases hab.2.lt_or_eq with h | h
    · exact hr c b rfl h
    · exact (congrArg g (Subtype.ext (Prod.ext rfl h) : c = b)).le
  have hcol (h : a.val.1 < b.val.1) : g a < g c := hc a c rfl h
  refine ⟨?_, fun h => (hcol h).trans_le hrow⟩
  rcases hab.1.lt_or_eq with h | h
  · exact (hcol h).le.trans hrow
  · exact (congrArg g (Subtype.ext (Prod.ext h rfl) : a = c)).le.trans hrow

end YoungDiagram

