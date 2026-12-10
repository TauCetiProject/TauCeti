/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OrnsteinUhlenbeck.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Probability.Distributions.Gaussian.Integrable

/-!
# The gradient commutes with the Ornstein–Uhlenbeck semigroup

Let `f` be differentiable on `EuclideanSpace ℝ ι` with derivative of polynomial growth,
`‖fderiv ℝ f y‖ ≤ C (1 + ‖y‖) ^ m`. Then for every real `t` the Ornstein–Uhlenbeck semigroup
`P_t f` is differentiable, and its gradient is the average of the gradient of `f` against the
kernel, damped by `e^(-t)`:
`∇ (P_t f) x = e^(-t) • ∫ y, ∇ f y ∂(ouKernel t x)`.
For `t ≥ 0` the integral is the Ornstein–Uhlenbeck semigroup applied to each coordinate of `∇ f`,
so this is the commutation `∇ P_t f = e^(-t) P_t ∇ f`; for `t < 0` the kernel is a point mass and
the statement is the chain rule for `x ↦ f (e^(-t) • x)`.

The proof differentiates Mehler's form `P_t f x = ∫ z, f (e^(-t) • x + √(1 - e^(-2t)) • z) ∂γ`
under the integral sign. The polynomial bound on the derivative bounds `f` itself polynomially,
and functions of polynomial growth are integrable against Gaussian laws, which supplies the
integrability and the domination.

The derivative statement is proved for functions valued in any separable Banach space
(`TauCeti.Probability.hasFDerivAt_integral_ouKernel`), so that it applies to the derivative of `f`
as well as to `f`.

## Main statements

* `TauCeti.Probability.hasFDerivAt_integral_ouKernel`: differentiation of
  `x ↦ ∫ y, g y ∂(ouKernel t x)` for a vector-valued `g` whose derivative grows polynomially.
* `TauCeti.Probability.fderiv_ouSemigroup`: `D (P_t f) x = e^(-t) • ∫ y, D f y ∂(ouKernel t x)`.
* `TauCeti.Probability.gradient_ouSemigroup`: `∇ (P_t f) x = e^(-t) • ∫ y, ∇ f y ∂(ouKernel t x)`.

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), proof of Theorem 2.25.
-/

public section

open MeasureTheory ProbabilityTheory Metric
open scoped Gradient

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F]

/-- A function of polynomial growth is integrable against every Ornstein–Uhlenbeck kernel. -/
private theorem integrable_ouKernel_of_norm_le {g : EuclideanSpace ℝ ι → F} {t : ℝ}
    {x : EuclideanSpace ℝ ι} (hg : AEStronglyMeasurable g (ouKernel t x)) {C : ℝ} {m : ℕ}
    (h : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖) ^ m) : Integrable g (ouKernel t x) :=
  memLp_one_iff_integrable.1 <|
    IsGaussian.hasGaussianLaw_id.memLp_comp_of_norm_le (g := g) hg h ENNReal.one_ne_top

/-- A function integrable against `ouKernel t x` is integrable in Mehler's form. -/
private theorem integrable_comp_of_integrable_ouKernel {g : EuclideanSpace ℝ ι → F} {t : ℝ}
    {x : EuclideanSpace ℝ ι} (hg : Integrable g (ouKernel t x)) :
    Integrable (fun z ↦ g (Real.exp (-t) • x + √(1 - Real.exp (-2 * t)) • z))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [ouKernel_apply_eq_map] at hg
  exact (integrable_map_measure hg.aestronglyMeasurable (by fun_prop)).1 hg

/-- **Differentiation under the Ornstein–Uhlenbeck kernel.** If `g` is differentiable with
derivative of polynomial growth, then `x ↦ ∫ y, g y ∂(ouKernel t x)` has derivative
`e^(-t) • ∫ y, fderiv ℝ g y ∂(ouKernel t x)` at every `x`, for every real `t`. -/
theorem hasFDerivAt_integral_ouKernel [NormedSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F]
    {g : EuclideanSpace ℝ ι → F} (hg : Differentiable ℝ g) {C : ℝ} {m : ℕ}
    (hg' : ∀ y, ‖fderiv ℝ g y‖ ≤ C * (1 + ‖y‖) ^ m) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun x ↦ ∫ y, g y ∂ouKernel t x)
      (Real.exp (-t) • ∫ y, fderiv ℝ g y ∂ouKernel t x) x := by
  set ρ := Real.exp (-t)
  set σ := √(1 - Real.exp (-2 * t))
  have hρ : 0 < ρ := Real.exp_pos _
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hg' 0)
  -- The derivatives of the integrands near `x` are dominated by a polynomial in `‖ρ • x + σ • z‖`.
  have hbound_int : Integrable (fun z ↦ ρ * C * (1 + ρ + ‖ρ • x + σ • z‖) ^ m)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    refine integrable_comp_of_integrable_ouKernel (g := fun y ↦ ρ * C * (1 + ρ + ‖y‖) ^ m)
      (integrable_ouKernel_of_norm_le (C := ρ * C * (1 + ρ) ^ m) (m := m) (by fun_prop)
        fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_assoc (ρ * C), ← mul_pow]
    gcongr
    nlinarith [norm_nonneg y]
  have hF_int : Integrable (fun z ↦ g (ρ • x + σ • z)) (stdGaussian (EuclideanSpace ℝ ι)) :=
    integrable_comp_of_integrable_ouKernel (integrable_ouKernel_of_norm_le
      hg.continuous.aestronglyMeasurable (hg.norm_le_mul_one_add_norm_pow_succ hg'))
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x' z ↦ g (ρ • x' + σ • z)) (F' := fun x' z ↦ ρ • fderiv ℝ g (ρ • x' + σ • z))
    (ball_mem_nhds x one_pos)
    (Filter.Eventually.of_forall fun x' ↦ (hg.continuous.comp (by fun_prop)).aestronglyMeasurable)
    hF_int (((measurable_fderiv ℝ g).comp (by fun_prop)).const_smul ρ).aestronglyMeasurable
    (ae_of_all _ fun z x' hx' ↦ ?_) hbound_int (ae_of_all _ fun z x' _ ↦ ?_)
  · have hfun : (fun x ↦ ∫ y, g y ∂ouKernel t x) =
        fun x' ↦ ∫ z, g (ρ • x' + σ • z) ∂stdGaussian (EuclideanSpace ℝ ι) :=
      funext fun x' ↦ integral_ouKernel_eq_integral_stdGaussian t g x'
    rwa [hfun, integral_ouKernel_eq_integral_stdGaussian, ← integral_smul]
  · -- Moving `x'` by less than `1` moves `ρ • x' + σ • z` by less than `ρ`.
    have hdist : ‖ρ • x' + σ • z‖ ≤ ρ + ‖ρ • x + σ • z‖ := by
      have h₁ : ‖ρ • (x' - x)‖ ≤ ρ := by
        rw [norm_smul, Real.norm_of_nonneg hρ.le]
        exact mul_le_of_le_one_right hρ.le (mem_ball_iff_norm.1 hx').le
      calc ‖ρ • x' + σ • z‖ = ‖ρ • (x' - x) + (ρ • x + σ • z)‖ := by
            rw [smul_sub]; abel_nf
        _ ≤ ρ + ‖ρ • x + σ • z‖ := (norm_add_le _ _).trans (by gcongr)
    rw [norm_smul, Real.norm_of_nonneg hρ.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hg' _).trans ?_) hρ.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) m) hC
  · have hlin : HasFDerivAt (fun x' ↦ ρ • x' + σ • z)
        (ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x' :=
      ((hasFDerivAt_id x').const_smul ρ).add_const _
    simpa [Function.comp_def] using (hg _).hasFDerivAt.comp x' hlin

/-- **The derivative commutes with the Ornstein–Uhlenbeck semigroup.** If `f` is differentiable
with derivative of polynomial growth, then `P_t f` has derivative
`e^(-t) • ∫ y, fderiv ℝ f y ∂(ouKernel t x)` at `x`, for every real `t`. -/
theorem hasFDerivAt_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hf' : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (ouSemigroup t f) (Real.exp (-t) • ∫ y, fderiv ℝ f y ∂ouKernel t x) x := by
  rw [show ouSemigroup t f = fun x ↦ ∫ y, f y ∂ouKernel t x from funext (ouSemigroup_def t f)]
  exact hasFDerivAt_integral_ouKernel hf hf' t x

/-- If `f` is differentiable with derivative of polynomial growth, then so is `P_t f`, for every
real `t`. -/
theorem differentiable_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hf' : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m) (t : ℝ) :
    Differentiable ℝ (ouSemigroup t f) :=
  fun x ↦ (hasFDerivAt_ouSemigroup hf hf' t x).differentiableAt

/-- The derivative of `P_t f` is `e^(-t)` times the average of the derivative of `f` against the
Ornstein–Uhlenbeck kernel, for `f` differentiable with derivative of polynomial growth and every
real `t`. -/
theorem fderiv_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hf' : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (ouSemigroup t f) x = Real.exp (-t) • ∫ y, fderiv ℝ f y ∂ouKernel t x :=
  (hasFDerivAt_ouSemigroup hf hf' t x).fderiv

/-- **The gradient commutes with the Ornstein–Uhlenbeck semigroup.** If `f` is differentiable
with derivative of polynomial growth, then `P_t f` has gradient
`e^(-t) • ∫ y, ∇ f y ∂(ouKernel t x)` at `x`, for every real `t`. -/
theorem hasGradientAt_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hf' : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (ouSemigroup t f) (Real.exp (-t) • ∫ y, ∇ f y ∂ouKernel t x) x := by
  have hint : Integrable (∇ f) (ouKernel t x) :=
    integrable_ouKernel_of_norm_le (measurable_gradient f).aestronglyMeasurable
      fun y ↦ (norm_gradient_eq_norm_fderiv f y).trans_le (hf' y)
  -- Over `ℝ`, the Riesz map `toDual` agrees with `innerSL`, which commutes with the integral.
  have hdual (v : EuclideanSpace ℝ ι) :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) v = innerSL ℝ v := by
    ext; simp only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hcomm : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (∫ y, ∇ f y ∂ouKernel t x) =
      ∫ y, fderiv ℝ f y ∂ouKernel t x := by
    rw [hdual, ← (innerSL ℝ).integral_comp_comm hint]
    simp_rw [← hdual, gradient, LinearIsometryEquiv.apply_symm_apply]
  rw [hasGradientAt_iff_hasFDerivAt, map_smulₛₗ, hcomm]
  simpa using hasFDerivAt_ouSemigroup hf hf' t x

/-- **The gradient commutes with the Ornstein–Uhlenbeck semigroup.** If `f` is differentiable
with derivative of polynomial growth, then `∇ (P_t f) x = e^(-t) • ∫ y, ∇ f y ∂(ouKernel t x)`
for every real `t`. -/
theorem gradient_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hf' : ∀ y, ‖fderiv ℝ f y‖ ≤ C * (1 + ‖y‖) ^ m) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    ∇ (ouSemigroup t f) x = Real.exp (-t) • ∫ y, ∇ f y ∂ouKernel t x :=
  (hasGradientAt_ouSemigroup hf hf' t x).gradient

end TauCeti.Probability
