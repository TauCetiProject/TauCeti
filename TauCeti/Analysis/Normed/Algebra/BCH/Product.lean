/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.RingTheory.PowerSeries.Exp.Product
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Norm bounds for the coefficients of a product of exponentials

For elements `x` and `y` of a seminormed ℚ-algebra, `TauCeti.BCH.expProductSubOneCoeff`
gives the coefficients of the formal series `exp(t x) * exp(t y) - 1`.
`TauCeti.BCH.norm_expProductSubOneCoeff_le_dividedPower` bounds the norm of the coefficient
of degree `n` by `(‖x‖ + ‖y‖) ^ n / n!`. In particular, `TauCeti.BCH.norm_expProductSubOneCoeff_le`
gives a geometric bound for estimating the logarithm in the Baker--Campbell--Hausdorff series.
Neither commutativity nor the normalization `‖1‖ = 1` is required.
-/

public section

namespace TauCeti.BCH

open Associative Finset

variable {R : Type*} [SeminormedRing R] [NormedAlgebra ℚ R]

/-- The coefficients of the ordered product minus one are bounded in norm by the coefficients
of the scalar exponential at `‖x‖ + ‖y‖`. -/
theorem norm_expProductSubOneCoeff_le_dividedPower (x y : R) (n : ℕ) :
    ‖expProductSubOneCoeff x y n‖ ≤ dividedPower n (‖x‖ + ‖y‖) := by
  by_cases hn : n = 0
  · simp [hn]
  rw [expProductSubOneCoeff_of_ne_zero x y hn, dividedPower_add (Commute.all _ _)]
  refine norm_sum_le_of_le _ ?_
  rintro ⟨i, j⟩ hij
  simp only [mem_antidiagonal] at hij
  simp only [dividedPower_def, smul_mul_smul]
  rw [norm_smul, Rat.smul_def, ← Rat.norm_cast_real, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- At the endpoints the zeroth power must cancel before estimating its norm.
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa only [pow_zero, one_mul] using norm_pow_le' y (n := j) (by omega)
  exact (norm_mul_pow_le (x ^ i) y j).trans
    (mul_le_mul_of_nonneg_right (norm_pow_le' x hi) (by positivity))

/-- A geometric bound on the coefficients of `exp(t x) * exp(t y) - 1` in every degree. -/
theorem norm_expProductSubOneCoeff_le (x y : R) (n : ℕ) :
    ‖expProductSubOneCoeff x y n‖ ≤ (‖x‖ + ‖y‖) ^ n := by
  refine (norm_expProductSubOneCoeff_le_dividedPower x y n).trans ?_
  rw [dividedPower_def, inv_natCast_smul_eq ℚ ℝ, smul_eq_mul, ← div_eq_inv_mul]
  exact div_nat_le_self_of_nonneg (by positivity) n.factorial

end TauCeti.BCH
