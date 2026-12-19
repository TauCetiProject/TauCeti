/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Rect.Partitions
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Young diagrams from column counts

A weight of `GL_n` is often given by its column counts: `c h` columns of height `h` for
`0 < h < n`. The Young diagram `YoungDiagram.ofColCounts n c` has these columns, sorted by
decreasing height; its row `i` has length `∑ h ∈ Ioo i n, c h`, the number of columns higher than
`i`.

In the rectangle with `n` rows and as many columns as the diagram, the complement of the diagram
of `c`, turned by a half-turn, is the diagram of the reflected counts `h ↦ c (n - h)`: a column
of height `h` leaves a column of height `n - h`.

## Main definitions

* `YoungDiagram.ofColCounts n c`: the Young diagram with `c h` columns of height `h`,
  `0 < h < n`.

## Main results

* `YoungDiagram.rowLen_ofColCounts`: its row lengths are `∑ h ∈ Ioo i n, c h`.
* `YoungDiagram.rowLen_ofColCounts_add`: adding column counts adds the rows.
* `YoungDiagram.colLen_rectComplement`: the columns of the half-turned complement in a rectangle.
* `YoungDiagram.rectComplement_ofColCounts`: the half-turned complement of the diagram of `c` is
  the diagram of `h ↦ c (n - h)`.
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
theorem rowLen_ofColCounts (n : ℕ) (c : ℕ → ℕ) (i : ℕ) :
    (ofColCounts n c).rowLen i = ∑ h ∈ Ioo i n, c h :=
  rowLen_ofRowLensFin_of_eq_zero_of_le (g := fun i ↦ ∑ h ∈ Ioo i n, c h) _
    (fun _ hi ↦ by rw [Ioo_eq_empty_of_le hi, sum_empty]) i

/-- The diagram of column counts in heights below `n` has at most `n` rows. -/
theorem colLen_zero_ofColCounts_le (n : ℕ) (c : ℕ → ℕ) : (ofColCounts n c).colLen 0 ≤ n :=
  colLen_zero_ofRowLensFin_le _ _

/-- Adding column counts adds the rows of the diagrams. -/
theorem rowLen_ofColCounts_add (n : ℕ) (c c' : ℕ → ℕ) (i : ℕ) :
    (ofColCounts n fun h ↦ c h + c' h).rowLen i =
      (ofColCounts n c).rowLen i + (ofColCounts n c').rowLen i := by
  simp only [rowLen_ofColCounts, sum_add_distrib]

/-- The column `j < m` of the half-turned complement of `μ` in the rectangle with `d` rows and
`m` columns has height `d - μ.colLen (m - 1 - j)`. -/
theorem colLen_rectComplement {d m : ℕ} (μ : Set.Iic (rect d m)) {j : ℕ} (hj : j < m) :
    (rectComplement μ).val.colLen j = d - μ.val.colLen (m - 1 - j) := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← mem_iff_lt_colLen, mem_rectComplement_iff, mem_iff_lt_colLen]
  dsimp only
  omega

/-- The diagram of column counts fits into the rectangle with `n` rows and as many columns. -/
theorem ofColCounts_le_rect (n : ℕ) (c : ℕ → ℕ) :
    ofColCounts n c ≤ rect n ((ofColCounts n c).rowLen 0) :=
  le_rect_iff.mpr ⟨colLen_zero_ofColCounts_le n c, le_rfl⟩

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
    rw [hrow, ← Ico_add_one_left_eq_Ioo, ← Ico_add_one_left_eq_Ioo, ← Ico_add_one_left_eq_Ioo,
      sum_Ico_reflect _ _ le_self_add, ← sum_Ico_consecutive _ (show 0 + 1 ≤ n - i by omega)
        (show n - i ≤ n by omega)]
    have h1 : n - (i + 1) + 1 = n - i := by omega
    have h2 : n + 1 - n = 0 + 1 := by omega
    have h3 : n + 1 - (i + 1) = n - i := by omega
    rw [h1, h2, h3, Nat.add_sub_cancel]
  · rw [Ioo_eq_empty_of_le hi, sum_empty, rowLen_eq_zero_iff]
    exact (le_rect_iff.mp (rectComplement _).property).1.trans hi

end YoungDiagram
