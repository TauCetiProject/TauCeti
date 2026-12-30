/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.BetaNumbers.Free
public import TauCeti.Combinatorics.Young.Rect.Partitions
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Young diagrams from column counts

A weight of `GL_n` is often given by its column counts: `c h` columns of height `h` for
`0 < h < n`. The Young diagram `YoungDiagram.ofColCounts n c` has these columns, sorted by
decreasing height; its row `i` has length `∑ h ∈ Ioo i n, c h`, the number of columns higher than
`i`.

Conversely, the **column multiplicities** of a Young diagram `ν` are
`ν.columnMultiplicity h = ν.rowLen (h - 1) - ν.rowLen h`, for `h > 0` the number of columns of
height `h` (`YoungDiagram.card_filter_colLen_eq_columnMultiplicity`). The two constructions are
inverse to each other on the diagrams with fewer than `n` rows
(`YoungDiagram.columnMultiplicity_ofColCounts`, `YoungDiagram.ofColCounts_columnMultiplicity`).
A diagram with at most `n` rows is the diagram of its column multiplicities with
`ν.rowLen (n - 1)` full columns of height `n` prepended
(`YoungDiagram.rowLen_eq_rowLen_ofColCounts_add`). The shifted entries
`-∑_{j < h < n} (columnMultiplicity ν h + 1)` of a free diagram have no small relations
(`YoungDiagram.IsFree.hasNoSmallRelations_neg_sum_Ioo_columnMultiplicity`): up to a common shift
they are the negatives of the beta numbers of `ν`.

In the rectangle with `n` rows and as many columns as the diagram, the complement of the diagram
of `c`, turned by a half-turn, is the diagram of the reflected counts `h ↦ c (n - h)`: a column
of height `h` leaves a column of height `n - h`.

## Main definitions

* `YoungDiagram.ofColCounts n c`: the Young diagram with `c h` columns of height `h`,
  `0 < h < n`.
* `YoungDiagram.columnMultiplicity ν h`: the number of columns of height `h` of `ν`, for `h > 0`.

## Main results

* `YoungDiagram.rowLen_ofColCounts`: its row lengths are `∑ h ∈ Ioo i n, c h`.
* `YoungDiagram.colLen_zero_ofColCounts_lt`: for `0 < n`, it has fewer than `n` rows.
* `YoungDiagram.colLen_zero_ofColCounts_le`, `YoungDiagram.card_ofColCounts_le`: bounds on its
  rows and cells from vanishing and bounded column counts.
* `YoungDiagram.card_filter_cells_ofColCounts_le`: a bound on its cells in columns of height
  `k ≤ h < n` from bounded column counts at those heights.
* `YoungDiagram.card_filter_colLen_eq_columnMultiplicity`: the column multiplicities count the
  columns of a given height.
* `YoungDiagram.columnMultiplicity_ofColCounts`,
  `YoungDiagram.ofColCounts_columnMultiplicity`: the two constructions are mutually inverse, for
  the counts of the heights `0 < h < n` and the diagrams `ν` with `ν.rowLen (n - 1) = 0`.
* `YoungDiagram.sum_Ioo_columnMultiplicity_add`,
  `YoungDiagram.rowLen_eq_rowLen_ofColCounts_add`: the rows of `ν` from its column multiplicities.
* `YoungDiagram.prod_colLen_ofColCounts`: a product over the columns of `ofColCounts n c` groups
  by height.
* `YoungDiagram.rowLen_ofColCounts_add`: adding column counts adds the rows.
* `YoungDiagram.rectComplement_ofColCounts`: the half-turned complement of the diagram of `c` is
  the diagram of `h ↦ c (n - h)`.
* `YoungDiagram.IsFree.hasNoSmallRelations_neg_sum_Ioo_columnMultiplicity`: freeness in terms
  of the column multiplicities.

## Attribution

The column multiplicities and the freeness statement are adapted from the construction of the
weights of the seeds in `New.GaloisRep.exists_rep_of_free_weight`, in
`src/Lib/GaloisRep/Main/SplitCase.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from grh-lean).
-/

public section

open Finset

namespace YoungDiagram

/-- The Young diagram with `c h` columns of height `h` for `0 < h < n`, sorted by decreasing
height (the values of `c` at other heights are ignored). Its row `i` has length
`∑ h ∈ Ioo i n, c h`. -/
def ofColCounts (n : ℕ) (c : ℕ → ℕ) : YoungDiagram :=
  ofRowLensFin (n := n) (fun i ↦ ∑ h ∈ Ioo (i : ℕ) n, c h) fun _ _ hij ↦
    sum_le_sum_of_subset (Ioo_subset_Ioo_left hij)

/-- The row `i` of the diagram of the column counts `c` has length `∑ h ∈ Ioo i n, c h`, the
number of columns higher than `i`. -/
@[simp]
theorem rowLen_ofColCounts (n : ℕ) (c : ℕ → ℕ) (i : ℕ) :
    (ofColCounts n c).rowLen i = ∑ h ∈ Ioo i n, c h :=
  rowLen_ofRowLensFin_of_eq_zero_of_le (g := fun i ↦ ∑ h ∈ Ioo i n, c h) _
    (fun _ hi ↦ by rw [Ioo_eq_empty_of_le hi, sum_empty]) i

/-- If `c` vanishes at the heights in `(m, n)`, the diagram of the column counts `c` has at most
`m` rows. -/
theorem colLen_zero_ofColCounts_le {m n : ℕ} {c : ℕ → ℕ} (h : ∀ i ∈ Ioo m n, c i = 0) :
    (ofColCounts n c).colLen 0 ≤ m :=
  rowLen_eq_zero_iff.mp <| by
    rw [rowLen_ofColCounts]
    exact sum_eq_zero h

/-- For `0 < n`, the diagram of column counts has fewer than `n` rows, since its columns have
heights below `n`. -/
theorem colLen_zero_ofColCounts_lt {n : ℕ} (hn : 0 < n) (c : ℕ → ℕ) :
    (ofColCounts n c).colLen 0 < n := by
  have := colLen_zero_ofColCounts_le (m := n - 1) (n := n) (c := c) fun h hh ↦ by
    rw [mem_Ioo] at hh; omega
  omega

/-- If the diagram of the column counts `c` has at most `m` rows and `c h ≤ B` for `0 < h < n`,
then it has at most `m * (n * B)` cells. -/
theorem card_ofColCounts_le {m n B : ℕ} {c : ℕ → ℕ} (hm : (ofColCounts n c).colLen 0 ≤ m)
    (hB : ∀ h ∈ Ioo 0 n, c h ≤ B) : (ofColCounts n c).card ≤ m * (n * B) := by
  rw [card_eq_sum_range_rowLen _ hm]
  refine (sum_le_card_nsmul _ _ (n * B) fun i _ ↦ ?_).trans (by simp)
  rw [rowLen_ofColCounts]
  refine (sum_le_card_nsmul _ _ _ fun h hh ↦ hB h (Ioo_subset_Ioo_left (Nat.zero_le i) hh)).trans ?_
  rw [Nat.card_Ioo, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-- If `c h ≤ B` at the positive heights `k ≤ h < n`, then at most `n * (n * B)` cells of the
diagram of the column counts `c` lie in columns of height `k ≤ h < n`: such cells lie in the
`n` rows and in the `rowLen (k - 1)` columns of height at least `k`. -/
theorem card_filter_cells_ofColCounts_le {n k B : ℕ} {c : ℕ → ℕ}
    (hB : ∀ h, k ≤ h → 0 < h → h < n → c h ≤ B) :
    ((ofColCounts n c).cells.filter fun x ↦
      k ≤ (ofColCounts n c).colLen x.2 ∧ (ofColCounts n c).colLen x.2 < n).card ≤
      n * (n * B) := by
  have hsub : ((ofColCounts n c).cells.filter fun x ↦
      k ≤ (ofColCounts n c).colLen x.2 ∧ (ofColCounts n c).colLen x.2 < n) ⊆
      range n ×ˢ range ((ofColCounts n c).rowLen (k - 1)) := by
    rintro ⟨i, j⟩ hx
    obtain ⟨hc, hk, hn⟩ := mem_filter.mp hx
    dsimp only at hk hn
    have hi : i < (ofColCounts n c).colLen j := mem_iff_lt_colLen.mp hc
    exact mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_range.mpr (mem_iff_lt_rowLen.mp
        (mem_iff_lt_colLen.mpr (show k - 1 < _ by dsimp only; omega)))⟩
  refine (card_le_card hsub).trans ?_
  rw [card_product, card_range, card_range, rowLen_ofColCounts]
  refine Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ B fun h hh ↦ ?_).trans ?_)
  · simp only [mem_Ioo] at hh
    exact hB h (by omega) (by omega) hh.2
  · rw [smul_eq_mul, Nat.card_Ioo]
    exact Nat.mul_le_mul_right _ (by omega)

/-- Adding column counts adds the rows of the diagrams. (Not `@[simp]`: `rowLen_ofColCounts`
already rewrites the left-hand side to a sum.) -/
theorem rowLen_ofColCounts_add (n : ℕ) (c c' : ℕ → ℕ) (i : ℕ) :
    (ofColCounts n fun h ↦ c h + c' h).rowLen i =
      (ofColCounts n c).rowLen i + (ofColCounts n c').rowLen i := by
  simp only [rowLen_ofColCounts, sum_add_distrib]

/-- The diagram of column counts fits into the rectangle with `n` rows and as many columns as the
diagram. -/
theorem ofColCounts_le_rect (n : ℕ) (c : ℕ → ℕ) :
    ofColCounts n c ≤ rect n ((ofColCounts n c).rowLen 0) :=
  -- Row `n` is the empty sum over `Ioo n n`, so there are at most `n` rows.
  le_rect_iff.mpr ⟨rowLen_eq_zero_iff.mp (by simp), le_rfl⟩

/-- The **column multiplicities** `h ↦ ν.rowLen (h - 1) - ν.rowLen h` of a Young diagram: for
`h > 0`, the number of columns of height `h`. -/
def columnMultiplicity (ν : YoungDiagram) (h : ℕ) : ℕ := ν.rowLen (h - 1) - ν.rowLen h

/-- The column multiplicities are the differences of consecutive row lengths. -/
theorem columnMultiplicity_def (ν : YoungDiagram) (h : ℕ) :
    ν.columnMultiplicity h = ν.rowLen (h - 1) - ν.rowLen h :=
  (rfl)

/-- A Young diagram `ν` has `ν.columnMultiplicity h` columns of height `h` (at `h = 0`, both
sides are `0`). -/
theorem card_filter_colLen_eq_columnMultiplicity (ν : YoungDiagram) (h : ℕ) :
    #{j : Fin (ν.rowLen 0) | ν.colLen j = h} = ν.columnMultiplicity h := by
  cases h with
  | zero => simp [columnMultiplicity_def]
  | succ m => rw [card_filter_colLen_eq_rowLen_sub, columnMultiplicity_def, Nat.add_sub_cancel]

/-- The diagram `ofColCounts n c` has `c h` columns of height `h`, for `0 < h < n`. -/
@[simp]
theorem columnMultiplicity_ofColCounts {n h : ℕ} (c : ℕ → ℕ) (h_pos : 0 < h) (hn : h < n) :
    (ofColCounts n c).columnMultiplicity h = c h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 h_pos
  have hI : Ioo m n = insert (m + 1) (Ioo (m + 1) n) := by
    rw [← Ico_add_one_left_eq_Ioo, insert_left_Ioo hn]
  rw [columnMultiplicity_def, rowLen_ofColCounts, rowLen_ofColCounts, Nat.add_sub_cancel, hI,
    sum_insert left_notMem_Ioo, Nat.add_sub_cancel]

/-- The rows of a diagram from its column multiplicities: for `i < n`,
`∑_{i<h<n} columnMultiplicity ν h + ν.rowLen (n - 1) = ν.rowLen i`. -/
theorem sum_Ioo_columnMultiplicity_add (ν : YoungDiagram) {i n : ℕ} (hi : i < n) :
    ∑ h ∈ Ioo i n, ν.columnMultiplicity h + ν.rowLen (n - 1) = ν.rowLen i := by
  induction n, hi using Nat.le_induction with
  | base => simp
  | succ m him ih =>
    have hle := ν.rowLen_anti (m - 1) m (Nat.sub_le m 1)
    rw [Ioo_add_one_right_eq_Ioc, ← sum_Ioo_add_eq_sum_Ioc him, Nat.add_sub_cancel,
      columnMultiplicity_def, ← ih]
    omega

/-- For `i < n`, row `i` of a Young diagram `ν` is row `i` of the diagram of its column
multiplicities, lengthened by `ν.rowLen (n - 1)`. If `ν` has at most `n` rows and `0 < n`, that
length is the number of its columns of the full height `n`. -/
theorem rowLen_eq_rowLen_ofColCounts_add (ν : YoungDiagram) {n i : ℕ} (hi : i < n) :
    ν.rowLen i = (ofColCounts n ν.columnMultiplicity).rowLen i + ν.rowLen (n - 1) := by
  rw [rowLen_ofColCounts, sum_Ioo_columnMultiplicity_add ν hi]

/-- A diagram whose rows from `n - 1` on are empty is the diagram of its column multiplicities. -/
@[simp]
theorem ofColCounts_columnMultiplicity {ν : YoungDiagram} {n : ℕ} (hν : ν.rowLen (n - 1) = 0) :
    ofColCounts n ν.columnMultiplicity = ν := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rcases lt_or_ge i n with hi | hi
  · rw [rowLen_eq_rowLen_ofColCounts_add ν hi, hν, add_zero]
  · rw [rowLen_ofColCounts, Ioo_eq_empty_of_le hi, sum_empty]
    exact (Nat.eq_zero_of_le_zero (hν ▸ ν.rowLen_anti _ _ ((Nat.sub_le n 1).trans hi))).symm

/-- Grouping a product over the columns of `ofColCounts n c` by the column height `0 < p < n` gives
`∏ p ∈ Ioo 0 n, f p ^ c p`. -/
theorem prod_colLen_ofColCounts {M : Type*} [CommMonoid M] (n : ℕ) (c : ℕ → ℕ) (f : ℕ → M) :
    ∏ j ∈ range ((ofColCounts n c).rowLen 0), f ((ofColCounts n c).colLen j) =
      ∏ p ∈ Ioo 0 n, f p ^ c p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← Fin.prod_univ_eq_prod_range,
    (ofColCounts n c).prod_colLen_eq_prod_pow (colLen_zero_ofColCounts_lt hn c),
    ← Nat.Ico_zero_eq_range, prod_eq_prod_Ico_succ_bot hn, card_filter_colLen_eq_zero, pow_zero,
    one_mul, Ico_add_one_left_eq_Ioo]
  refine prod_congr rfl fun p hp ↦ ?_
  rw [card_filter_colLen_eq_columnMultiplicity,
    columnMultiplicity_ofColCounts c (mem_Ioo.1 hp).1 (mem_Ioo.1 hp).2]

/-- **The complement of a diagram of column counts.** In the rectangle with `n` rows and as many
columns as the diagram of the column counts `c`, the half-turned complement of that diagram is
the diagram of the reflected column counts `h ↦ c (n - h)`. -/
theorem rectComplement_ofColCounts (n : ℕ) (c : ℕ → ℕ) :
    (rectComplement ⟨ofColCounts n c, ofColCounts_le_rect n c⟩).val =
      ofColCounts n fun h ↦ c (n - h) := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_ofColCounts n fun h ↦ c (n - h)]
  rcases lt_or_ge i n with hi | hi
  · have hrow := rowLen_rectComplement ⟨ofColCounts n c, ofColCounts_le_rect n c⟩ ⟨i, hi⟩
    simp only [Fin.val_rev, rowLen_ofColCounts] at hrow
    rw [hrow, Nat.sub_add_eq, Nat.sub_right_comm, ← Finset.sum_Ioo_sub_add_sum_Ioo c i n,
      Nat.add_sub_cancel]
  · rw [Ioo_eq_empty_of_le hi, sum_empty, rowLen_eq_zero_iff]
    exact (le_rect_iff.mp (rectComplement _).property).1.trans hi

/-- **Freeness in column multiplicities.** If `ν` is free up to `B` relative to `n`, then the
shifted entries `-∑_{j < h < n} (columnMultiplicity ν h + 1)`, `j < n`, have no small
relations up to `B`. -/
theorem IsFree.hasNoSmallRelations_neg_sum_Ioo_columnMultiplicity {ν : YoungDiagram} {B n : ℕ}
    (hν : ν.IsFree B n) :
    TauCeti.HasNoSmallRelations B fun j : Fin n ↦
      -((∑ h ∈ Ioo (j : ℕ) n, (ν.columnMultiplicity h + 1) : ℕ) : ℤ) := by
  have h (j : Fin n) : ((∑ h ∈ Ioo (j : ℕ) n, (ν.columnMultiplicity h + 1) : ℕ) : ℤ) =
      (ν.betaNumber n j : ℤ) + -(ν.rowLen (n - 1) : ℤ) := by
    have hs := sum_Ioo_columnMultiplicity_add ν j.is_lt
    rw [sum_add_distrib, sum_const, Nat.card_Ioo, smul_eq_mul, mul_one, betaNumber_def]
    omega
  convert (TauCeti.hasNoSmallRelations_const_add_mul_iff (ν.rowLen (n - 1) : ℤ)
    (neg_ne_zero.2 one_ne_zero)).2 hν.hasNoSmallRelations using 2 with j
  rw [h]
  omega

end YoungDiagram
