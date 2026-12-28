/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Stable
import TauCeti.Probability.Distributions.Stable.Mean

/-!
# Examples of the spectrally positive stable normalization

At index two the process is Brownian motion multiplied by `√2`. At index `3 / 2` the
location shift in Nolan's parametrization is essential to centering the law. The values
of the density at zero and of the jump coefficient check the two Gamma normalizations.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal Real

namespace TauCeti.Examples.SpectrallyPositive

/-- Standard Brownian motion scaled to variance two has Laplace exponent `s ^ 2`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    IsStableSpectrallyPositive 2 (fun t ω ↦ √2 * B t ω) P := by
  have hL : IsLevyProcess (fun t ω ↦ √2 * B t ω) P := by
    simpa using (IsLevyProcess.of_isBrownianReal hB hm).affine 0 (√2)
  rw [isStableSpectrallyPositive_iff (by norm_num) hL]
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√2)
  rw [← (hB.hasLaw_eval 1).map_eq, Measure.map_map (by fun_prop) (hm 1)] at h
  have hvar : NNReal.mk ((√2) ^ 2) (sq_nonneg _) = 2 := by
    ext
    simp [Real.sq_sqrt]
  rw [hvar] at h
  simpa [Function.comp_def] using h

/-- The time-one Gaussian density at the origin is `1 / (2 √π)`. -/
example : stableDensity 2 1 0 = 1 / (2 * √π) := by
  rw [stableDensity_one_zero (by norm_num), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    Real.Gamma_one_half_eq]

/-- The scale at index `3 / 2` is the reciprocal cube root of two. -/
example : (stableScale (3 / 2) : ℝ) = (2 : ℝ) ^ (-1 / 3 : ℝ) := by
  rw [coe_stableScale (by norm_num), show π * (3 / 2) / 2 = π - π / 4 by ring,
    Real.cos_pi_sub, neg_neg, Real.cos_pi_div_four, Real.sqrt_div_self, Real.sqrt_eq_rpow]
  rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Nolan's location is the negative of the scale. -/
example : stableLocation (3 / 2) = -(stableScale (3 / 2) : ℝ) := by
  rw [stableLocation_def, show π * (3 / 2) / 2 = π - π / 4 by ring,
    Real.tan_pi_sub, Real.tan_pi_div_four, mul_neg_one]

/-- With the prescribed location, the mean vanishes. -/
example : ∫ x, x ∂stableMeasure (3 / 2) 1 (stableScale (3 / 2)) (stableLocation (3 / 2)) = 0 := by
  rw [integral_id_stableMeasure (by norm_num) (by simp),
    stableS1Location_stableScale_stableLocation]

/-- Using location zero instead gives a strictly positive mean. -/
example : 0 < ∫ x, x ∂stableMeasure (3 / 2) 1 (stableScale (3 / 2)) 0 := by
  rw [integral_id_stableMeasure (by norm_num) (by simp), stableS1Location_of_ne_one (by norm_num),
    show π * (3 / 2) / 2 = π - π / 4 by ring,
    Real.tan_pi_sub, Real.tan_pi_div_four]
  simpa using coe_stableScale_pos (α := 3 / 2) (by norm_num)

/-- The transition density at the origin at index `3 / 2`. -/
example : stableDensity (3 / 2) 1 0 = 1 / (3 / 2 * Real.Gamma (1 / 3)) := by
  rw [stableDensity_one_zero (by norm_num)]
  norm_num

/-- At index `3 / 2`, the jump density has coefficient `3 / (4 √π)`. -/
example {T : LevyTriplet} {m : ℝ}
    (h : HasLevyTriplet (stableMeasure (3 / 2) 1 (stableScale (3 / 2)) m) T) :
    T.levyMeasure = volume.withDensity (fun x : ℝ ↦
      if 0 < x then ENNReal.ofReal (3 / (4 * √π) * x ^ (-5 / 2 : ℝ)) else 0) := by
  have h₁ := Real.Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have h₂ := Real.Gamma_add_one (by norm_num : -(3 / 2 : ℝ) ≠ 0)
  rw [show (-1 : ℝ) / 2 + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h₁
  rw [show -(3 / 2 : ℝ) + 1 = -1 / 2 by norm_num] at h₂
  have hg : Real.Gamma (-(3 / 2)) = 4 * √π / 3 := by linear_combination -4 / 3 * h₁ + 2 / 3 * h₂
  rw [h.levyMeasure_of_stableMeasure_stableScale (by norm_num), hg]
  congr 1
  funext x
  rw [div_eq_inv_mul _ (4 * √π / 3), inv_div, show -(3 / 2 + 1 : ℝ) = -5 / 2 by norm_num]

end TauCeti.Examples.SpectrallyPositive
