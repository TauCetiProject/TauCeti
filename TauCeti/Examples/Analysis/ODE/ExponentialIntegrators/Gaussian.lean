/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.ProbabilityFlow
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gaussian probability flow in log signal-to-noise time

For centered Gaussian data with covariance `w I`, the noisy covariance at time `t` is
`V(t) I`, where `V(t) = α(t)² w + σ(t)²`. The probability flow rescales each initial point
by the ratio of standard deviations. For `0 ≤ w < 1` the velocity points strictly inwards
away from the origin. Reversing the sign of the noise prediction would send it outwards.

The exact predictor below uses `TauCeti.Probability.noisyScore_multivariateGaussian`.
-/

public section

noncomputable section

namespace TauCeti.Examples.ExponentialIntegrators

open TauCeti.ExponentialIntegrators TauCeti.Probability ProbabilityTheory Real
open scoped RealInnerProductSpace

-- At log signal-to-noise ratio zero, signal and noise have the same amplitude.
example : lsnrSignal 0 = 1 / √2 ∧ lsnrNoise 0 = 1 / √2 := by
  simp [lsnrSignal_def, lsnrNoise_def, sqrt_inv]

/-- The variance in each coordinate of the noised Gaussian with initial covariance
`w I` for `w ≥ 0`. -/
def lsnrGaussianVariance (w t : ℝ) : ℝ :=
  lsnrSignal t ^ 2 * w + lsnrNoise t ^ 2

theorem lsnrGaussianVariance_def (w t : ℝ) :
    lsnrGaussianVariance w t = lsnrSignal t ^ 2 * w + lsnrNoise t ^ 2 := (rfl)

variable {w : ℝ}

/-- Positive noise ensures positive variance even for a point mass at the origin. -/
theorem lsnrGaussianVariance_pos (hw : 0 ≤ w) (t : ℝ) : 0 < lsnrGaussianVariance w t := by
  rw [lsnrGaussianVariance_def]
  exact add_pos_of_nonneg_of_pos (by positivity) (pow_pos (lsnrNoise_pos t) 2)

/-- The variance changes at a rate proportional to its difference from one. -/
theorem hasDerivAt_lsnrGaussianVariance (w t : ℝ) :
    HasDerivAt (lsnrGaussianVariance w)
      (2 * lsnrNoise t ^ 2 * (lsnrGaussianVariance w t - 1)) t := by
  rw [funext (lsnrGaussianVariance_def w)]
  refine ((((hasDerivAt_lsnrSignal t).pow 2).mul_const w).add
    ((hasDerivAt_lsnrNoise t).pow 2)).congr_deriv ?_
  norm_num
  linear_combination -2 * lsnrNoise t ^ 2 * lsnrSignal_sq_add_lsnrNoise_sq t

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For centered isotropic Gaussian data the exact predictor is `ε(t, x) = σ(t) x / V(t)`. -/
theorem lsnrNoisePrediction_multivariateGaussian_smul_one (hw : 0 ≤ w) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    lsnrNoisePrediction (multivariateGaussian 0 (w • 1)) t x =
      (lsnrNoise t / lsnrGaussianVariance w t) • x := by
  rw [lsnrNoisePrediction_apply, noisyScore_multivariateGaussian _
    (Matrix.PosSemidef.one.smul hw) (lsnrNoise_pos t).ne', smul_zero, sub_zero]
  rw [smul_smul, ← add_smul, ← lsnrGaussianVariance_def, Matrix.nonsing_inv_smul]
  simp [Matrix.toLpLin_one, smul_smul, div_eq_mul_inv]

/-- **Exact Gaussian trajectory.** From `x₀` at time `t₀` the path
`x(t) = √V(t) / √V(t₀) • x₀` solves the noise-prediction ODE at every time. -/
theorem hasDerivAt_sqrt_lsnrGaussianVariance_div_smul (hw : 0 ≤ w) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (t : ℝ) :
    let x := fun r ↦ (√(lsnrGaussianVariance w r) / √(lsnrGaussianVariance w t₀)) • x₀
    HasDerivAt x (lsnrNoise t ^ 2 • x t - lsnrNoise t •
      lsnrNoisePrediction (multivariateGaussian 0 (w • 1)) t (x t)) t := by
  have hv := lsnrGaussianVariance_pos hw t
  have h := (hasDerivAt_lsnrGaussianVariance w t).sqrt hv.ne'
  refine ((h.div_const _).smul_const x₀).congr_deriv ?_
  rw [lsnrNoisePrediction_multivariateGaussian_smul_one hw]
  simp only [smul_smul, ← sub_smul]
  congr 1
  have hv₀ := lsnrGaussianVariance_pos hw t₀
  field_simp
  rw [sq_sqrt hv.le]
  ring

/-- For data variance below one and a nonzero state, the true velocity has negative
radial component and the field with the opposite noise sign has positive radial component. -/
theorem inner_sub_smul_lsnrNoisePrediction_neg_and_inner_add_pos (hw : 0 ≤ w)
    (hw₁ : w < 1) (t : ℝ) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    let ε := lsnrNoisePrediction (multivariateGaussian 0 (w • 1)) t x
    ⟪x, lsnrNoise t ^ 2 • x - lsnrNoise t • ε⟫ < 0 ∧
      0 < ⟪x, lsnrNoise t ^ 2 • x + lsnrNoise t • ε⟫ := by
  have hv := lsnrGaussianVariance_pos hw t
  have hv₁ : lsnrGaussianVariance w t < 1 := by
    rw [lsnrGaussianVariance_def]
    nlinarith [lsnrSignal_sq_add_lsnrNoise_sq t, pow_pos (lsnrSignal_pos t) 2]
  have hs := lsnrNoise_pos t
  have hx' := real_inner_self_pos.mpr hx
  simp only [lsnrNoisePrediction_multivariateGaussian_smul_one hw, inner_sub_right,
    inner_add_right, real_inner_smul_right]
  constructor
  · rw [sub_neg, ← mul_assoc, mul_lt_mul_iff_left₀ hx', sq]
    exact mul_lt_mul_of_pos_left ((lt_div_iff₀ hv).2 (mul_lt_of_lt_one_right hs hv₁)) hs
  · positivity

/-- For variance `0.04`, the scaling factor of the exact flow from `-3` to `2`
lies strictly between `0.23958` and `0.23959`. -/
theorem sqrt_lsnrGaussianVariance_div_mem_Ioo :
    √(lsnrGaussianVariance 0.04 2) / √(lsnrGaussianVariance 0.04 (-3)) ∈
      Set.Ioo 0.23958 0.23959 := by
  have h₂ : lsnrGaussianVariance 0.04 2 = 0.04 + 0.96 / (1 + exp 1 ^ 4) := by
    rw [lsnrGaussianVariance_def, eq_sub_of_add_eq (lsnrSignal_sq_add_lsnrNoise_sq 2),
      lsnrNoise_sq, sigmoid_def, neg_neg, exp_one_pow]
    norm_num
    ring
  have h₃ : lsnrGaussianVariance 0.04 (-3) = 1 - 0.96 / (1 + exp 1 ^ 6) := by
    rw [lsnrGaussianVariance_def, eq_sub_of_add_eq' (lsnrSignal_sq_add_lsnrNoise_sq (-3)),
      lsnrSignal_sq, sigmoid_def, exp_one_pow]
    norm_num
    ring
  have hv := lsnrGaussianVariance_pos (w := 0.04) (by norm_num) (-3)
  rw [← sqrt_div' _ hv.le, Set.mem_Ioo, lt_sqrt (by norm_num), sqrt_lt' (by norm_num),
    lt_div_iff₀ hv, div_lt_iff₀ hv, h₂, h₃]
  constructor
  · grw [exp_one_lt_d9.le]
    norm_num
  · grw [← exp_one_gt_d9.le]
    norm_num

end TauCeti.Examples.ExponentialIntegrators
