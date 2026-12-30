/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
