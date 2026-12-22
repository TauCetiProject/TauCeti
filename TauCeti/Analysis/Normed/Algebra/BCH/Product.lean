/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.RingTheory.PowerSeries.Exp.Product
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.RingTheory.PowerSeries.NormCoeff

/-!
# Bounds and sum of the coefficients of a product of exponentials minus one

For elements `x` and `y` of a seminormed ℚ-algebra, `TauCeti.BCH.expProductSubOneCoeff`
gives the coefficients of the formal series `exp(t x) * exp(t y) - 1`.
`TauCeti.BCH.norm_expProductSubOneCoeff_le_dividedPower` bounds the norm of the coefficient
of degree `n` by `(‖x‖ + ‖y‖) ^ n / n!`. In particular, `TauCeti.BCH.norm_expProductSubOneCoeff_le`
gives a geometric bound for estimating the logarithm in the Baker--Campbell--Hausdorff series.
Neither commutativity nor the normalization `‖1‖ = 1` is required.

For `u = exp(t x) * exp(t y) - 1`, `TauCeti.BCH.sum_range_norm_expProductSubOneSuccPowCoeff_le`
bounds the sum of the norms of the degree-`n` coefficients of `u` through `u ^ n` by
`(2 * (‖x‖ + ‖y‖)) ^ n`. This gives a summable geometric majorant when `‖x‖ + ‖y‖ < 1/2`,
even before applying the logarithm weights `(-1) ^ j / (j + 1)` to the powers `u ^ (j + 1)`.

The coefficient norms of `u` are summable for all `x` and `y`
(`TauCeti.BCH.summable_norm_expProductSubOneCoeff`). If the seminormed algebra is complete,
the series at `t = 1` converges to `exp x * exp y - 1`
(`TauCeti.BCH.hasSum_expProductSubOneCoeff`). Near the origin this gives the expansion of
`u` to substitute into the series for `log(1 + u)`.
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

/-- In degree `n`, the powers of `exp(t x) * exp(t y) - 1` with exponents from `1` through `n`
have coefficients whose norms sum to at most `(2 * (‖x‖ + ‖y‖)) ^ n`. -/
theorem sum_range_norm_expProductSubOneSuccPowCoeff_le (x y : R) (n : ℕ) :
    ∑ j ∈ range n, ‖expProductSubOneSuccPowCoeff x y j n‖ ≤ (2 * (‖x‖ + ‖y‖)) ^ n := by
  simp only [expProductSubOneSuccPowCoeff_def]
  apply PowerSeries.sum_range_norm_coeff_pow_succ_le
  · simp
  · simpa only [PowerSeries.coeff_mk] using norm_expProductSubOneCoeff_le x y

open NormedSpace

/-- The coefficients of `exp(t x) * exp(t y) - 1` are absolutely summable in any
seminormed ℚ-algebra, with no restriction on the norms of the inputs. -/
theorem summable_norm_expProductSubOneCoeff (x y : R) :
    Summable (fun n ↦ ‖expProductSubOneCoeff x y n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_expProductSubOneCoeff_le_dividedPower x y) ?_
  simpa only [dividedPower_def] using expSeries_summable' (𝕂 := ℚ) (‖x‖ + ‖y‖)

open SeparationQuotient in
/-- In a complete seminormed ℚ-algebra the coefficients sum to the ordered product of
the exponentials minus one, even when the inputs do not commute. -/
theorem hasSum_expProductSubOneCoeff {A : Type*} [SeminormedRing A] [NormedAlgebra ℚ A]
    [CompleteSpace A] (x y : A) :
    HasSum (expProductSubOneCoeff x y) (exp x * exp y - 1) := by
  -- The quotient reflects convergence and lets us use the normed ring Cauchy product.
  have hind := isInducing_mk (X := A)
  have hsurj := surjective_mk (X := A)
  rw [← funext (mkRingHom_apply (R := A))] at hind hsurj
  rw [← hind.hasSum_iff, map_sub, map_mul, map_one, exp_eq_tsum_rat]
  simp only [← Function.Surjective.tsum_eq_tsum_of_hasSum_iff_hasSum
    hsurj (map_zero _) (fun {_} ↦ hind.hasSum_iff _ _),
    Function.comp_apply, map_rat_smul, map_pow]
  have hxy := hasSum_sum_range_mul_of_summable_norm
    (norm_expSeries_summable' (𝕂 := ℚ) (mkRingHom x))
    (norm_expSeries_summable' (𝕂 := ℚ) (mkRingHom y))
  refine (hxy.sub (hasSum_ite_eq 0 1)).congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, expProductSubOneCoeff_def, map_sub, PowerSeries.coeff_mul,
    PowerSeries.coeff_one, PowerSeries.coeff_mk, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    dividedPower_def, map_sum, map_mul, map_pow, map_rat_smul, apply_ite mkRingHom,
    map_one, map_zero]

end TauCeti.BCH
