/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convolution

import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.Gradient

/-!
# The gradient of a convolution of real functions

Let `p` and `q` be real functions on a separable real Hilbert space `F`. If `p` is integrable and
`q` is differentiable, bounded, with bounded gradient, then the gradient falls on `q` under the
integral: `∇(p ⋆ q)(z) = ∫ p(y) ∇q(z - y) dy`. This is the gradient form of
`MeasureTheory.hasFDerivAt_convolution_right_of_integrable_of_bounded`, read through the Riesz
isometry `InnerProductSpace.toDual`, which commutes with the integral; the same isometry carries
the measurable gradient to a strongly measurable derivative. Neither factor needs compact
support. For a measure invariant under translations and negation, the same holds with the roles
of the factors exchanged: `∇(p ⋆ q)(z) = ∫ q(z - y) ∇p(y) dy` when `q` is integrable and `p` is
differentiable, bounded, with bounded gradient. When both factors are integrable, differentiable,
bounded, with bounded gradients, the `θ`-weighted mean of the two formulas gives, for every real
`θ`, `∇(p ⋆ q)(z) = ∫ (θ q(z - y) ∇p(y) + (1 - θ) p(y) ∇q(z - y)) dy`.

## Main statements

* `MeasureTheory.Integrable.gradient_convolution_mul_eq_integral_right`: the derivative on the
  second factor.
* `MeasureTheory.Integrable.gradient_convolution_mul_eq_integral_left`: the derivative on the first
  factor.
* `MeasureTheory.Integrable.gradient_convolution_mul_eq_integral_smul_add_smul`: the `θ`-weighted
  mean of the two.
-/

public section

open ContinuousLinearMap

open scoped Convolution Gradient

namespace MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {μ : Measure F}
  {p q : F → ℝ} {M M' : ℝ}

/-- **The gradient of a convolution, derivative on the second factor.** If `p` is integrable and
`q` is differentiable, bounded, with bounded gradient, then `∇(p ⋆ q)(z) = ∫ p(y) ∇q(z - y) dy`. -/
theorem Integrable.gradient_convolution_mul_eq_integral_right (hp : Integrable p μ)
    (hq : Differentiable ℝ q) (hqM : ∀ x, |q x| ≤ M) (hq'M : ∀ x, ‖∇ q x‖ ≤ M') (z : F) :
    ∇ (p ⋆[mul ℝ ℝ, μ] q) z = ∫ y, p y • ∇ q (z - y) ∂μ := by
  -- `D q` is the image of the measurable `∇ q` under the Riesz isometry `toDual`.
  have hq' : StronglyMeasurable (fderiv ℝ q) := by
    have hfd : fderiv ℝ q = InnerProductSpace.toDual ℝ F ∘ ∇ q := by
      funext x
      simp [gradient]
    rw [hfd]
    exact (InnerProductSpace.toDual ℝ F).continuous.comp_stronglyMeasurable
      (TauCeti.measurable_gradient q).stronglyMeasurable
  have h := hasFDerivAt_convolution_right_of_integrable_of_bounded (mul ℝ ℝ) hp hq hq'
    (fun x ↦ (Real.norm_eq_abs _).trans_le (hqM x))
    (fun x ↦ (TauCeti.norm_gradient_eq_norm_fderiv _ x).symm.trans_le (hq'M x)) z
  refine (hasGradientAt_iff_hasFDerivAt.2 (h.congr_fderiv ?_)).gradient
  -- The Riesz isometry `toDual` commutes with the integral.
  have hcomm := (InnerProductSpace.toDual ℝ F).toContinuousLinearEquiv.integral_comp_comm
    (μ := μ) fun y ↦ p y • ∇ q (z - y)
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hcomm
  rw [← hcomm, convolution_def]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  ext v
  simp [gradient]

/-- **The gradient of a convolution, derivative on the first factor.** For a measure invariant
under translations and negation, if `q` is integrable and `p` is differentiable, bounded, with
bounded gradient, then `∇(p ⋆ q)(z) = ∫ q(z - y) ∇p(y) dy`. -/
theorem Integrable.gradient_convolution_mul_eq_integral_left [μ.IsAddLeftInvariant]
    [μ.IsNegInvariant] (hq : Integrable q μ) (hp : Differentiable ℝ p) (hpM : ∀ x, |p x| ≤ M)
    (hp'M : ∀ x, ‖∇ p x‖ ≤ M') (z : F) :
    ∇ (p ⋆[mul ℝ ℝ, μ] q) z = ∫ y, q (z - y) • ∇ p y ∂μ := by
  rw [convolution_symm (mul ℝ ℝ) flip_mul,
    hq.gradient_convolution_mul_eq_integral_right hp hpM hp'M, ← integral_sub_left_eq_self _ μ z]
  simp only [sub_sub_cancel]

/-- **The gradient of a convolution as a mixture.** For a measure invariant under translations
and negation, if `p` and `q` are integrable and differentiable, bounded, with bounded gradients,
then for every real `θ`, `∇(p ⋆ q)(z) = ∫ (θ q(z - y) ∇p(y) + (1 - θ) p(y) ∇q(z - y)) dy`. This is
the `θ`-weighted mean of `Integrable.gradient_convolution_mul_eq_integral_left` and
`Integrable.gradient_convolution_mul_eq_integral_right`. -/
theorem Integrable.gradient_convolution_mul_eq_integral_smul_add_smul [μ.IsAddLeftInvariant]
    [μ.IsNegInvariant] {Mq Mq' : ℝ} (hp : Integrable p μ) (hq : Integrable q μ)
    (hpd : Differentiable ℝ p) (hqd : Differentiable ℝ q) (hpM : ∀ x, |p x| ≤ M)
    (hp'M : ∀ x, ‖∇ p x‖ ≤ M') (hqM : ∀ x, |q x| ≤ Mq) (hq'M : ∀ x, ‖∇ q x‖ ≤ Mq') (θ : ℝ)
    (z : F) :
    ∇ (p ⋆[mul ℝ ℝ, μ] q) z =
      ∫ y, θ • (q (z - y) • ∇ p y) + (1 - θ) • (p y • ∇ q (z - y)) ∂μ := by
  have hi1 : Integrable (fun y ↦ θ • (q (z - y) • ∇ p y)) μ :=
    ((hq.comp_sub_left z).smul_bdd M' (TauCeti.measurable_gradient p).aestronglyMeasurable
      (.of_forall hp'M)).smul θ
  have hi2 : Integrable (fun y ↦ (1 - θ) • (p y • ∇ q (z - y))) μ :=
    (hp.smul_bdd Mq' ((TauCeti.measurable_gradient q).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
        (.of_forall fun y ↦ hq'M _)).smul (1 - θ)
  rw [integral_add hi1 hi2, MeasureTheory.integral_smul, MeasureTheory.integral_smul,
    ← hq.gradient_convolution_mul_eq_integral_left hpd hpM hp'M,
    ← hp.gradient_convolution_mul_eq_integral_right hqd hqM hq'M, ← add_smul, add_sub_cancel,
    one_smul]

end MeasureTheory
