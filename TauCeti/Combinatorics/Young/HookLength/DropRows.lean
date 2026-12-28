/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.HookLength.Formula
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Hook lengths below the first rows

Deleting initial rows preserves all remaining hooks. Splitting the hook product there
and bounding just the first row gives a bound for the number of standard tableaux in
terms of the smaller shape. In particular one can sum squared degrees over shapes with
a prescribed first row without estimating the number of such shapes.
-/

public section

open Finset Nat

namespace YoungDiagram

/-- Deleting the first `q` rows leaves the hook lengths below them unchanged. -/
@[simp]
theorem hookLength_dropRows (μ : YoungDiagram) (q i j : ℕ) :
    (μ.dropRows q).hookLength (i, j) = μ.hookLength (q + i, j) := by
  simp only [hookLength_def, armLength_def, legLength_def, rowLen_dropRows, colLen_dropRows,
    Nat.sub_sub]

/-- Split the hook product into the products along the first `q` rows and the hook product
of the remaining diagram. -/
theorem prod_hookLength_eq_mul_prod_hookLength_dropRows (μ : YoungDiagram) (q : ℕ) :
    ∏ c ∈ μ.cells, μ.hookLength c =
      (∏ i ∈ range q, ∏ j ∈ range (μ.rowLen i), μ.hookLength (i, j)) *
        ∏ c ∈ (μ.dropRows q).cells, (μ.dropRows q).hookLength c := by
  have h : μ.colLen 0 ≤ q + μ.colLen 0 := Nat.le_add_left _ _
  rw [μ.prod_cells_eq_prod_range h, (μ.dropRows q).prod_cells_eq_prod_range (colLen_dropRows_le h),
    prod_range_add]
  simp only [rowLen_dropRows, hookLength_dropRows]

end YoungDiagram

namespace TauCeti

/-- A standard tableau is determined by the entries below the first row and their relative
order, giving a binomial factor times the number of standard tableaux of the remaining shape. -/
theorem standardCount_le_choose_mul_standardCount_dropRows (μ : YoungDiagram) :
    standardCount μ ≤ μ.card.choose (μ.dropRows 1).card * standardCount (μ.dropRows 1) := by
  have hcard : μ.card = μ.rowLen 0 + (μ.dropRows 1).card := by
    simpa using μ.card_eq_sum_range_rowLen_add_card_dropRows 1
  have hprod := μ.prod_hookLength_eq_mul_prod_hookLength_dropRows 1
  rw [prod_range_one] at hprod
  apply le_of_mul_le_mul_right _ μ.prod_hookLength_pos
  rw [standardCount_mul_prod_hookLength, hprod]
  calc
    μ.card ! = μ.card.choose (μ.dropRows 1).card * (μ.rowLen 0)! * (μ.dropRows 1).card ! := by
      rw [hcard, add_choose_mul_factorial_mul_factorial]
    _ ≤ μ.card.choose (μ.dropRows 1).card *
        (∏ j ∈ range (μ.rowLen 0), μ.hookLength (0, j)) * (μ.dropRows 1).card ! :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (μ.factorial_rowLen_le_prod_hookLength 0))
    _ = _ := by
      rw [← standardCount_mul_prod_hookLength]
      ac_rfl

end TauCeti
