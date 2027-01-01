/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.HMinusOne
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic

/-!
# The `H⁻¹` norm of the coordinate under a real Gaussian

For the Gaussian `N(m, v)` on `ℝ`, the centred coordinate `x - m` has `H⁻¹` norm `v`. Gaussian
integration by parts gives `∫ (x - m) g = v ∫ g'`, which is at most `v (∫ g'²)^{1/2}` by Jensen's
inequality, and the test function `g = x - m`, which is not compactly supported but is admissible
by `MeasureTheory.Measure.ofReal_integral_mul_le_hMinusOneNorm_of_memLp`, attains the bound. For
the standard Gaussian this is `‖x‖_{H⁻¹} = 1`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

public section

namespace TauCeti.Probability

/-- Under the Gaussian `N(m, v)` on `ℝ`, the centred coordinate `x - m` has `H⁻¹` norm `v`. -/
theorem hMinusOneNorm_gaussianReal_sub (m : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).hMinusOneNorm (fun x ↦ x - m) = v := by
  apply le_antisymm
  · refine Measure.hMinusOneNorm_le_iff.2 fun g hg hc he ↦ ?_
    have hg1 : Differentiable ℝ g := hg.differentiable (by simp)
    have hdg : Continuous (deriv g) := hg.continuous_deriv (by simp)
    have hdc : HasCompactSupport (deriv g) := hc.deriv
    -- Gaussian integration by parts.
    rw [integral_sub_mul_eq_mul_integral_deriv_gaussianReal m v g hg1
      (((continuous_id.sub continuous_const).mul hg.continuous).integrable_of_hasCompactSupport
        hc.mul_left)
      (hdg.integrable_of_hasCompactSupport hdc)]
    simp only [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, sq_abs] at he
    -- Jensen's inequality `(∫ g')² ≤ ∫ g'²` for the probability measure `N(m, v)`.
    have hsq : (∫ x, deriv g x ∂gaussianReal m v) ^ 2 ≤ ∫ x, deriv g x ^ 2 ∂gaussianReal m v := by
      have h := variance_nonneg (deriv g) (gaussianReal m v)
      rw [variance_eq_sub (hdg.memLp_of_hasCompactSupport hdc)] at h
      simpa only [Pi.pow_apply, sub_nonneg] using h
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (v : ℝ) * ∫ x, deriv g x ∂gaussianReal m v
        ≤ v * 1 := by
          gcongr
          exact (le_abs_self _).trans <| (Real.abs_le_sqrt hsq).trans (Real.sqrt_le_one.2 he)
      _ = v := mul_one _
  · -- The test function `x - m`, whose derivative is `1`.
    have hd (x : ℝ) : ‖fderiv ℝ (fun y : ℝ ↦ y - m) x‖ = 1 := by
      rw [fderiv_sub_const, fderiv_fun_id, ContinuousLinearMap.norm_id]
    have hid : MemLp (fun x : ℝ ↦ x - m) 2 (gaussianReal m v) :=
      (memLp_id_gaussianReal' 2 (by simp)).sub (memLp_const m)
    have h := Measure.ofReal_integral_mul_le_hMinusOneNorm_of_memLp (g := fun x ↦ x - m) hid
      (contDiff_id.sub contDiff_const) hid (by simpa only [hd] using memLp_const (1 : ℝ))
      (by simp only [hd, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one, le_refl])
    have hvar : ∫ x, (x - m) * (x - m) ∂gaussianReal m v = v := by
      have h := variance_id_gaussianReal (μ := m) (v := v)
      rw [variance_eq_integral aemeasurable_id] at h
      simpa only [id, integral_id_gaussianReal, sq] using h
    rwa [hvar, ENNReal.ofReal_coe_nnreal] at h

/-- Under the standard Gaussian on `ℝ`, the coordinate has `H⁻¹` norm `1`. -/
theorem hMinusOneNorm_gaussianReal_zero_one_id : (gaussianReal 0 1).hMinusOneNorm id = 1 := by
  have h := hMinusOneNorm_gaussianReal_sub 0 1
  simp only [sub_zero, ENNReal.coe_one] at h
  exact h

end TauCeti.Probability
