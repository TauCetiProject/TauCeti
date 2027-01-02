/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OrnsteinUhlenbeck.Basic

import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.NullSets

/-!
# The Ornstein–Uhlenbeck kernels: examples

For `t ≥ 0` the kernel `ouKernel t` sends `x` to the Gaussian law with mean `e^(-t) • x` and
covariance `(1 - e^(-2t)) • 1`, and for `t ≤ 0` to the point mass at `e^(-t) • x`. For `t ≥ 0` it
satisfies detailed balance with respect to the standard Gaussian law `γ`, and for `t > 0` it has
Mehler's kernel as a density with respect to `γ`. In every positive dimension these statements are
sharp.

* For `t < 0` the kernel does not satisfy detailed balance with respect to `γ`.
* At `t = 0` the kernel has no density with respect to `γ`.
* The covariance cannot be replaced by `(1 - e^(-t)) • 1`: the resulting kernel does not keep `γ`
  invariant at any time `t > 0`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **The time must be nonnegative in detailed balance.** At a negative time the kernel dilates, so
it increases the second moment of the standard Gaussian law and does not keep it invariant. -/
example {t : ℝ} (ht : t < 0) :
    ¬(ouKernel (ι := ι) t).IsReversible (stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  intro h
  let v : EuclideanSpace ℝ ι := EuclideanSpace.single (Classical.arbitrary ι) 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hmean := h.invariant.integral_integral
    (memLp_inner_stdGaussian v 2 ENNReal.ofNat_ne_top).integrable_sq
  simp_rw [← ouSemigroup_def, ouSemigroup_of_nonpos ht.le, inner_smul_right, mul_pow] at hmean
  rw [integral_const_mul, integral_sq_inner_stdGaussian, hv, one_pow, mul_one,
    ← Real.exp_natCast_mul, Real.exp_eq_one_iff] at hmean
  push_cast at hmean
  linarith

/-- **The time must be positive in Mehler's density.** At time `0` the kernel is the point mass at
the starting point, which is not absolutely continuous with respect to the standard Gaussian law. -/
example (x : EuclideanSpace ℝ ι) :
    ¬ouKernel 0 x ≪ stdGaussian (EuclideanSpace ℝ ι) := by
  intro h
  have h0 := h (stdGaussian_absolutelyContinuous_volume (measure_singleton x))
  simp [Kernel.id_apply] at h0

/-- **The noise variance `1 - e^(-2t)` cannot be replaced by `1 - e^(-t)`.** With the latter, a
standard Gaussian input gives an output whose coordinates have variance
`e^(-2t) + 1 - e^(-t) ≠ 1`, at every time `t > 0`. -/
example [DecidableEq ι] {t : ℝ} (ht : 0 < t) :
    ¬(gaussianKernel (ι := ι) (Real.exp (-t)) (1 - Real.exp (-t))).Invariant
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  intro h
  have h1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : 0 < Real.exp (-t) := Real.exp_pos _
  have hcomp := congrArg (fun κ ↦ κ 0) (gaussianKernel_comp (ι := ι) (c := 1) (v := 1)
    (c' := Real.exp (-t)) zero_le_one (sub_nonneg.2 h1.le))
  simp only [Kernel.comp_apply, gaussianKernel_apply, smul_zero, one_smul, mul_one,
    multivariateGaussian_zero_one, h.def] at hcomp
  -- Compare the variances of a coordinate under the two laws.
  let i : ι := Classical.arbitrary ι
  have hvar := congrArg (fun μ : Measure (EuclideanSpace ℝ ι) ↦ variance (fun x ↦ x i) μ) hcomp
  dsimp only at hvar
  rw [← multivariateGaussian_zero_one, variance_eval_multivariateGaussian Matrix.PosSemidef.one,
    variance_eval_multivariateGaussian (Matrix.PosSemidef.one.smul (by nlinarith))] at hvar
  simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at hvar
  nlinarith

end TauCeti.Probability
