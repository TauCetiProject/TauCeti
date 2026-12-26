/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.GaussianComparison

/-!
# Finite prime moments and their Gaussian counterparts

Over a complete period the fourth moment for `{2, 3}` is the model value `203 / 432`,
strictly below the Gaussian value `289 / 432` at the same variance `17 / 36`.
Even the sign of an odd moment can depend on the sample length. The third moment
for `{3}` is negative at length one, whereas it is positive over a complete period.
-/

open ArithmeticFunction Finset MeasureTheory ProbabilityTheory TauCeti.Probability

-- At length six the counting error vanishes, but the Gaussian comparison is still inexact.
example :
    let P : Finset ℕ := {2, 3}
    let V := ∑ p ∈ P, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)
    (∫ n, (primeDivisibilitySum P (fun _ ↦ 1) n - ∑ p ∈ P, (p : ℝ)⁻¹) ^ 4
        ∂(empiricalMeasure (· + 1) 5 : Measure ℕ)) -
      centralMoment id (2 * 2) (gaussianReal 0 V.toNNReal) = -43 / 216 := by
  dsimp only
  rw [centralMoment_id_two_mul_gaussianReal, integral_empiricalMeasure_add_one]
  norm_num [sum_range_succ, primeDivisibilitySum_apply, filter_insert, filter_singleton,
    Nat.doubleFactorial, Real.coe_toNNReal]

-- The only observation is 1, so the centered count is -1/3.
example : ∫ n, (primeDivisibilitySum {3} (fun _ ↦ 1) n - (3 : ℝ)⁻¹) ^ 3
    ∂(empiricalMeasure (· + 1) 0 : Measure ℕ) = -1 / 27 := by
  rw [integral_empiricalMeasure_add_one]
  norm_num [primeDivisibilitySum_apply, filter_singleton]
