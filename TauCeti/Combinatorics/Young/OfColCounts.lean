/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Rect.Partitions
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
@[simp]
theorem rowLen_ofColCounts (n : ℕ) (c : ℕ → ℕ) (i : ℕ) :
    (ofColCounts n c).rowLen i = ∑ h ∈ Ioo i n, c h :=
  rowLen_ofRowLensFin_of_eq_zero_of_le (g := fun i ↦ ∑ h ∈ Ioo i n, c h) _
    (fun _ hi ↦ by rw [Ioo_eq_empty_of_le hi, sum_empty]) i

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
    -- The columns of height less than `n - i` are the reflections of those of height above `i`.
    have hreflect : ∑ h ∈ Ioo i n, c (n - h) = ∑ h ∈ Ioo 0 (n - i), c h :=
      sum_nbij' (n - ·) (n - ·) (fun h hh ↦ by rw [mem_Ioo] at hh ⊢; omega)
        (fun h hh ↦ by rw [mem_Ioo] at hh ⊢; omega) (fun h hh ↦ by rw [mem_Ioo] at hh; omega)
        (fun h hh ↦ by rw [mem_Ioo] at hh; omega) fun _ _ ↦ rfl
    -- The other columns are those higher than the reflected row `n - (i + 1)`.
    have hsplit : ∑ h ∈ Ioo 0 n, c h =
        ∑ h ∈ Ioo 0 (n - i), c h + ∑ h ∈ Ioo (n - (i + 1)) n, c h := by
      rw [← sum_union (disjoint_left.mpr fun h h₁ h₂ ↦ by rw [mem_Ioo] at h₁ h₂; omega)]
      congr 1
      ext h
      simp only [mem_union, mem_Ioo]
      omega
    rw [hrow, hsplit, hreflect, Nat.add_sub_cancel]
  · rw [Ioo_eq_empty_of_le hi, sum_empty, rowLen_eq_zero_iff]
    exact (le_rect_iff.mp (rectComplement _).property).1.trans hi

end YoungDiagram
