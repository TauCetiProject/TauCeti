/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.Interlacing
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# The number of columns of odd length of a Young diagram

This file defines the number `c(μ)` of columns of odd length of a Young diagram `μ`,
`YoungDiagram.oddColumnCount`. Every `μ` contains exactly one diagram `ν` with all columns of even
length such that `μ / ν` is a horizontal strip
(`YoungDiagram.existsUnique_interlacedBy_forall_even_colLen`): it is obtained by removing the last
cell of each column of odd length, so the strip has `c(μ)` cells. By the Pieri rule, `s_μ` therefore
occurs exactly once in the product of `∑ₙ hₙ` and the sum of the Schur functions of the diagrams
with even columns, and it comes from the term `h_r` with `r = c(μ)`.

## Main definitions

* `YoungDiagram.oddColumnCount`: the number of columns of odd length.

## Main results

* `YoungDiagram.oddColumnCount_eq_zero_iff`: there is no column of odd length exactly when all
  columns have even length.
* `YoungDiagram.IsAddable.oddColumnCount_addCell`: adding a cell in row `i` changes `c(μ)` by
  `(-1) ^ i`.
* `YoungDiagram.even_card_add_oddColumnCount`: `|μ| + c(μ)` is even.
* `YoungDiagram.InterlacedBy.card_eq_card_add_oddColumnCount`: if `μ / ν` is a horizontal strip and
  the columns of `ν` have even length, then `μ / ν` has `c(μ)` cells.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Examples 5 and 7.
-/

public section

open Finset

namespace YoungDiagram

variable {μ ν : YoungDiagram}

/-- The number of columns of odd length of a Young diagram. -/
def oddColumnCount (μ : YoungDiagram) : ℕ :=
  #{j ∈ range (μ.rowLen 0) | Odd (μ.colLen j)}

/-- The defining formula of `YoungDiagram.oddColumnCount`. -/
theorem oddColumnCount_def (μ : YoungDiagram) :
    μ.oddColumnCount = #{j ∈ range (μ.rowLen 0) | Odd (μ.colLen j)} :=
  (rfl)

@[simp]
theorem oddColumnCount_bot : (⊥ : YoungDiagram).oddColumnCount = 0 := by
  simp [oddColumnCount_def]

/-- A diagram has at most as many columns of odd length as it has columns. -/
theorem oddColumnCount_le_rowLen_zero (μ : YoungDiagram) : μ.oddColumnCount ≤ μ.rowLen 0 :=
  (card_filter_le _ _).trans (card_range _).le

/-- **No column has odd length exactly when all columns have even length.** -/
theorem oddColumnCount_eq_zero_iff : μ.oddColumnCount = 0 ↔ ∀ j, Even (μ.colLen j) := by
  simp only [oddColumnCount_def, card_eq_zero, filter_eq_empty_iff, mem_range, Nat.not_odd_iff_even]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ h j⟩
  by_cases hj : j < μ.rowLen 0
  · exact h hj
  · -- Beyond the first row the columns are empty.
    simp [colLen_eq_zero_iff.mpr (not_lt.mp hj)]

/-- The columns of odd length may be counted among the first `m` columns, for any `m` at least the
length of the first row. -/
theorem oddColumnCount_eq_card_filter_range {m : ℕ} (hm : μ.rowLen 0 ≤ m) :
    μ.oddColumnCount = #{j ∈ range m | Odd (μ.colLen j)} := by
  rw [oddColumnCount_def]
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  refine ⟨fun h ↦ ⟨h.1.trans_le hm, h.2⟩, fun h ↦ ⟨?_, h.2⟩⟩
  by_contra hj
  -- Beyond the first row the columns are empty, so not odd.
  simp [colLen_eq_zero_iff.mpr (not_lt.mp hj)] at h

/-- **Adding a cell changes the parity of its column**: adding an addable cell in row `i` raises
the number of columns of odd length by one if `i` is even and lowers it by one if `i` is odd. -/
theorem IsAddable.oddColumnCount_addCell {c : ℕ × ℕ} (h : IsAddable μ c) :
    ((μ.addCell c).oddColumnCount : ℤ) = μ.oddColumnCount + (-1) ^ c.1 := by
  have hm : μ.rowLen 0 ≤ (μ.addCell c).rowLen 0 := rowLen_le_of_le (le_addCell μ c) 0
  have hc : c.2 < (μ.addCell c).rowLen 0 := by
    rw [← mem_iff_lt_rowLen]
    exact (μ.addCell c).up_left_mem (Nat.zero_le _) le_rfl (mem_addCell_self μ c)
  rw [(μ.addCell c).oddColumnCount_eq_card_filter_range le_rfl,
    μ.oddColumnCount_eq_card_filter_range hm, card_filter, card_filter, ← sub_eq_iff_eq_add',
    Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib,
    sum_eq_single_of_mem c.2 (mem_range.mpr hc) fun j _ hj ↦ by
      rw [h.colLen_addCell, ite_eq_right (Ne.symm hj), sub_self]]
  rw [h.colLen_addCell, ite_eq_left rfl, ← h.fst_eq_colLen]
  rcases Nat.even_or_odd c.1 with he | ho
  · simp [he.neg_one_pow, he]
  · simp [ho.neg_one_pow, ho, Nat.odd_add_one]

/-- The number of cells and the number of columns of odd length have the same parity. -/
theorem even_card_add_oddColumnCount (μ : YoungDiagram) : Even (μ.card + μ.oddColumnCount) := by
  rw [Nat.even_add, ← μ.sum_colLen_eq_card le_rfl, Fin.sum_univ_eq_sum_range, oddColumnCount_def]
  exact even_sum_iff_even_card_odd _

/-- **The horizontal strip above a diagram with even columns**: if `μ / ν` is a horizontal strip and
all columns of `ν` have even length, then `μ / ν` has as many cells as `μ` has columns of odd
length. -/
theorem InterlacedBy.card_eq_card_add_oddColumnCount (h : InterlacedBy μ ν)
    (hν : ∀ j, Even (ν.colLen j)) : μ.card = ν.card + μ.oddColumnCount := by
  rw [← μ.sum_colLen_eq_card le_rfl, ← ν.sum_colLen_eq_card (h.rowLen_le 0),
    Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range, oddColumnCount_def, card_filter,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have h₁ := h.colLen_le_colLen_add_one j
  have h₂ := colLen_le_of_le h.le j
  have h₃ := hν j
  split_ifs with hμ <;> grind

end YoungDiagram
