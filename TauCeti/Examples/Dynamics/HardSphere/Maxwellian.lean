/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Maxwellian
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Examples: Maxwellians

* On the line, the Maxwellian with `β = 1` and `u = 0` is the density of `N(0, 1)`, with the value
  `1 / √(2π)` at `0`.
* `∫ exp(-β ‖v‖² / 2) dv = (2π / β)^(d/2)` in dimension `d`, the normalisation of the Maxwellian.
* **The factor `1/2` in the exponent.** On the line, the Maxwellian has variance `1 / β`. The
  normalised density `√(β/π) exp(-β v²)` without this factor is the Maxwellian with inverse
  temperature `2β`, and has variance `1 / (2β)`.
* **Scattering needs a unit normal.** On the line, scattering with the normal `2` sends the
  velocities `(1, 0)` to `(-3, 4)`, and the product of the Maxwellians changes.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.HardSphere
open scoped NNReal

namespace TauCeti.Examples.HardSphere

/-- **Check: the variance is `1 / β`.** For `β = 0` both sides are `0`. -/
theorem variance_withDensity_maxwellian (β : ℝ≥0) (u : ℝ) :
    Var[id; volume.withDensity fun v ↦ ENNReal.ofReal (maxwellian β u v)] = β⁻¹ := by
  rcases eq_or_ne β 0 with rfl | hβ
  · simp
  have h : volume.withDensity (fun v ↦ ENNReal.ofReal (maxwellian β u v)) = gaussianReal u β⁻¹ := by
    simp only [maxwellian_eq_gaussianPDFReal]
    simpa only [gaussianPDF_def] using (gaussianReal_of_var_ne_zero u (inv_ne_zero hβ)).symm
  rw [h, variance_id_gaussianReal, NNReal.coe_inv]

/-- The Maxwellian with `β = 1` and `u = 0` on the line has the value `1 / √(2π)` at `0`. -/
theorem maxwellian_one_zero_zero : maxwellian 1 (0 : ℝ) 0 = 1 / √(2 * π) := by
  simp [maxwellian_real_apply]

/-- In dimension `d`, the integral of `exp(-β ‖v‖² / 2)` is `(2π / β)^(d/2)`. This is Mathlib's
`GaussianFourier.integral_rexp_neg_mul_sq_norm` with `b = β / 2`; by it, the normalising factor of
`maxwellian_apply` is the right one. -/
theorem integral_exp_neg_mul_norm_sq_div_two {β : ℝ} (hβ : 0 < β) (d : ℕ) :
    ∫ v : EuclideanSpace ℝ (Fin d), exp (-β * ‖v‖ ^ 2 / 2) = (2 * π / β) ^ (d / 2 : ℝ) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d))
    (half_pos hβ)
  simp only [finrank_euclideanSpace_fin, ← neg_div, div_mul_eq_mul_div, div_div_eq_mul_div] at h
  rwa [mul_comm π 2] at h

/-- **Non-example: without the factor `1/2` in the exponent** the density is the Maxwellian with
inverse temperature `2β`. -/
theorem sqrt_mul_exp_neg_mul_sq_eq_maxwellian (β v : ℝ) :
    √(β / π) * exp (-β * v ^ 2) = maxwellian (2 * β) 0 v := by
  rw [maxwellian_real_apply, sub_zero, mul_div_mul_left _ _ two_ne_zero]
  congr 2
  ring

/-- So its variance is `1 / (2β)`. -/
theorem variance_withDensity_sqrt_mul_exp (β : ℝ≥0) :
    Var[id; volume.withDensity fun v ↦ ENNReal.ofReal (√(β / π) * exp (-β * v ^ 2))] =
      (2 * β)⁻¹ := by
  have h := variance_withDensity_maxwellian (2 * β) 0
  simp only [NNReal.coe_mul, NNReal.coe_ofNat] at h
  simpa only [sqrt_mul_exp_neg_mul_sq_eq_maxwellian] using h

/-- **Scattering needs a unit normal**: with the normal `2` on the line the product of the
Maxwellians is not conserved. -/
theorem maxwellian_scatter_two_mul_ne :
    maxwellian 1 (0 : ℝ) (scatter 2 (1, 0)).1 * maxwellian 1 (0 : ℝ) (scatter 2 (1, 0)).2 ≠
      maxwellian 1 (0 : ℝ) 1 * maxwellian 1 (0 : ℝ) 0 := by
  have h : scatter (2 : ℝ) (1, 0) = (-3, 4) := by
    rw [scatter_apply]
    norm_num
  have hlt {v w : ℝ} (hvw : w ^ 2 < v ^ 2) : maxwellian 1 (0 : ℝ) v < maxwellian 1 (0 : ℝ) w := by
    simp only [maxwellian_real_apply, sub_zero]
    gcongr ?_ * exp ?_
    linarith
  rw [h]
  exact (mul_lt_mul'' (hlt (by norm_num)) (hlt (by norm_num)) (maxwellian_nonneg zero_le_one _ _)
    (maxwellian_nonneg zero_le_one _ _)).ne

end TauCeti.Examples.HardSphere
