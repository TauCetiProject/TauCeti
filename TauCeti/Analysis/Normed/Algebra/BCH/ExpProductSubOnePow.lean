/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.RingTheory.PowerSeries.Exp.ExpProductSubOnePow
import TauCeti.Analysis.Normed.Algebra.BCH.Product

/-!
# A finite majorant for the Baker--Campbell--Hausdorff logarithm

For elements `x` and `y` of a seminormed ℚ-algebra, put `s = ‖x‖ + ‖y‖` and
`u = exp(t x) * exp(t y) - 1`. The bound `TauCeti.BCH.norm_expProductSubOneCoeff_le`
controls the degree-`n` coefficient of `u` by `s ^ n`.
`TauCeti.BCH.sum_range_norm_expProductSubOnePowCoeff_le` bounds the sum of the norms of
the degree-`n` coefficients of `u` through `u ^ n` by `(2 * s) ^ n`. Higher powers vanish
in this degree by `TauCeti.BCH.expProductSubOnePowCoeff_eq_zero_of_le`. The bound holds for all
`x` and `y` and gives a summable geometric majorant when `s < 1/2`, even before including
the logarithm weights `(-1) ^ j / (j + 1)`.
-/

public section

namespace TauCeti.BCH

open Finset

variable {R : Type*} [SeminormedRing R] [NormedAlgebra ℚ R]

/-- In degree `n`, the powers with exponents from `1` through `n` have coefficients
whose norms sum to at most `(2 * (‖x‖ + ‖y‖)) ^ n`. -/
theorem sum_range_norm_expProductSubOnePowCoeff_le (x y : R) (n : ℕ) :
    ∑ j ∈ range n, ‖expProductSubOnePowCoeff x y j n‖ ≤ (2 * (‖x‖ + ‖y‖)) ^ n := by
  set s := ‖x‖ + ‖y‖
  induction n using Nat.case_strong_induction_on with
  | zero => simp
  | succ n ih =>
    -- After the first power, the scalar convolution matches expProductSubOnePowCoeff_succ.
    have hconv : (2 * s) ^ (n + 1) =
        (∑ k ∈ range (n + 1), (2 * s) ^ k * s ^ (n + 1 - k)) + s ^ (n + 1) := by
      rw [two_mul]
      refine (geom_sum₂_mul_add s s (n + 1)).symm.trans ?_
      rw [Nat.add_sub_cancel, sum_mul, add_left_inj]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [Nat.sub_add_comm (mem_range_succ_iff.mp hk), pow_succ, mul_assoc]
    rw [sum_range_succ', expProductSubOnePowCoeff_zero, hconv]
    refine add_le_add ?_ (norm_expProductSubOneCoeff_le x y _)
    calc
      _ ≤ ∑ j ∈ range n, ∑ k ∈ range (n + 1),
          ‖expProductSubOnePowCoeff x y j k‖ * s ^ (n + 1 - k) := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [expProductSubOnePowCoeff_succ]
        exact norm_sum_le_of_le _ fun k _ ↦
          norm_mul_le_of_le le_rfl (norm_expProductSubOneCoeff_le x y _)
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun k hk ↦ ?_
        have hkn := mem_range_succ_iff.mp hk
        -- In degree k the terms with j ≥ k vanish, leaving exactly the earlier row.
        rw [← sum_mul, ← sum_subset (range_mono hkn)]
        · exact mul_le_mul_of_nonneg_right (ih k hkn) (by positivity)
        · intro j _ hj
          simp only [mem_range, not_lt] at hj
          simp [hj]

end TauCeti.BCH
