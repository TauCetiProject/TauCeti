/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.HookLength.Formula

/-!
# Bounding the tableau count by deleting the first row

Deleting initial rows preserves all remaining hooks. Splitting the hook product there
and bounding just the first row gives a bound for the number of standard tableaux in
terms of the smaller shape. In particular one can sum squared degrees over shapes with
a prescribed first row without estimating the number of such shapes.
-/

public section

open Finset Nat TauCeti

namespace YoungDiagram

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

end YoungDiagram
