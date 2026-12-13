/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.OrnsteinUhlenbeck.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.ParametricIntegral
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Probability.Distributions.Gaussian.Integrable

/-!
# The gradient commutes with the Ornstein–Uhlenbeck semigroup

Let `f` be a differentiable function on `EuclideanSpace ℝ ι` whose derivative grows at most
polynomially, `‖Df(x)‖ ≤ C (1 + ‖x‖) ^ m`. Then for every real time `t` the function `P_t f` is
differentiable, and its gradient is the average of `∇ f` against the kernel, damped by `e^(-t)`:

  `∇ (P_t f) x = e^(-t) ∫ ∇ f d(ouKernel t x)`.

In coordinates, every directional derivative commutes with the semigroup up to the factor
`e^(-t)`: `D(P_t f)(x) v = e^(-t) P_t (Df(·) v) x`. For `t ≥ 0` this is the identity
`∇ P_t f = e^(-t) P_t ∇ f`, the source of the gradient bounds behind the decay of variance and of
entropy; for `t < 0` it is the chain rule for `x ↦ f (e^(-t) • x)`.

The proof differentiates Mehler's form `P_t f x = ∫ f (e^(-t) • x + √(1 - e^(-2t)) • z) dγ(z)`
under the integral sign: near a point `x₀` the derivative of the integrand is dominated by a
polynomial in `‖z‖`, which the standard Gaussian law `γ` integrates.

## Main statements

* `TauCeti.Probability.hasGradientAt_ouSemigroup`: `P_t f` has gradient
  `e^(-t) ∫ ∇ f d(ouKernel t x)` at every `x`.
* `TauCeti.Probability.differentiable_ouSemigroup`: `P_t f` is differentiable.
* `TauCeti.Probability.gradient_ouSemigroup`: `∇ (P_t f) x = e^(-t) ∫ ∇ f d(ouKernel t x)`.
* `TauCeti.Probability.fderiv_ouSemigroup_apply`: `D(P_t f)(x) v = e^(-t) P_t (Df(·) v) x`.

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), proof of Theorem 2.25.
-/

public section

open MeasureTheory ProbabilityTheory Metric
open scoped Gradient RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- **The gradient of the Ornstein–Uhlenbeck semigroup.** If `f` is differentiable and
`‖Df(x)‖ ≤ C (1 + ‖x‖) ^ m` for every `x`, then for every real time `t` the function `P_t f` has
gradient `e^(-t) ∫ ∇ f d(ouKernel t x)` at `x`. -/
theorem hasGradientAt_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hf' : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (ouSemigroup t f) (Real.exp (-t) • ∫ y, ∇ f y ∂ouKernel t x) x := by
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  set ρ := Real.exp (-t)
  set σ := √(1 - Real.exp (-2 * t))
  have hρ : 0 ≤ ρ := (Real.exp_pos _).le
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hf' 0)
  set K := 1 + ρ * (‖x‖ + 1) + σ
  -- Near `x`, the Mehler substitution `z ↦ ρ • y + σ • z` grows at most linearly in `z`,
  -- uniformly in `y`, so a polynomial bound of degree `n` along it becomes one in `z`.
  have hpoly {a : EuclideanSpace ℝ ι → ℝ} {D : ℝ} (hD : 0 ≤ D) {n : ℕ}
      (ha : ∀ w, a w ≤ D * (1 + ‖w‖) ^ n) (y : EuclideanSpace ℝ ι) (hy : y ∈ ball x 1)
      (z : EuclideanSpace ℝ ι) : a (ρ • y + σ • z) ≤ D * K ^ n * (1 + ‖z‖) ^ n := by
    rw [mem_ball, dist_eq_norm] at hy
    have hy' : ρ * ‖y‖ ≤ ρ * (‖x‖ + 1) := by
      gcongr
      linarith [norm_le_norm_add_norm_sub' y x]
    have hz : 0 ≤ (1 + ρ * (‖x‖ + 1)) * ‖z‖ := by positivity
    have h := norm_add_le (ρ • y) (σ • z)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ, Real.norm_of_nonneg hσ] at h
    rw [mul_assoc, ← mul_pow]
    exact (ha _).trans (by gcongr; nlinarith)
  have hf0 := hf.norm_le_mul_one_add_norm_pow_succ hf'
  have hx : x ∈ ball x 1 := mem_ball_self one_pos
  have h := hasGradientAt_integral_of_dominated_of_gradient_le (μ := γ)
    (F := fun y z ↦ f (ρ • y + σ • z)) (F' := fun y z ↦ ρ • ∇ f (ρ • y + σ • z))
    (bound := fun z ↦ ρ * (C * K ^ m * (1 + ‖z‖) ^ m)) (ball_mem_nhds x one_pos)
    (.of_forall fun y ↦ (hf.continuous.comp (by fun_prop)).aestronglyMeasurable)
    ((((IsGaussian.integrable_one_add_norm_pow (m + 1)).const_mul ((‖f 0‖ + C) * K ^ (m + 1))).mono'
      (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
      (.of_forall (hpoly (a := fun w ↦ ‖f w‖) (by positivity) hf0 x hx))))
    (((measurable_gradient f).comp (by fun_prop)).const_smul ρ).aestronglyMeasurable
    (.of_forall fun z y hy ↦ by
      rw [norm_smul, Real.norm_of_nonneg hρ, norm_gradient_eq_norm_fderiv]
      exact mul_le_mul_of_nonneg_left (hpoly (a := fun w ↦ ‖fderiv ℝ f w‖) hC hf' y hy z) hρ)
    (((IsGaussian.integrable_one_add_norm_pow m).const_mul _).const_mul _)
    (.of_forall fun z y _ ↦ by
      have hA : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ρ • y + σ • z)
          (ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) y :=
        ((hasFDerivAt_id y).const_smul ρ).add_const (σ • z)
      rw [hasGradientAt_iff_hasFDerivAt]
      refine ((hf (ρ • y + σ • z)).hasFDerivAt.comp y hA).congr_fderiv ?_
      -- Both sides send `v` to `ρ * Df(ρ • y + σ • z) v`.
      ext v
      simp)
  have hfun : (fun y ↦ ∫ z, f (ρ • y + σ • z) ∂γ) = ouSemigroup t f :=
    funext fun y ↦ (ouSemigroup_eq_integral_stdGaussian t f y).symm
  rwa [hfun, integral_smul, ← integral_ouKernel_eq_integral_stdGaussian] at h

/-- If `f` is differentiable with derivative of at most polynomial growth, then `P_t f` is
differentiable for every real time `t`. -/
theorem differentiable_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hf' : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m) (t : ℝ) :
    Differentiable ℝ (ouSemigroup t f) :=
  fun x ↦ (hasGradientAt_ouSemigroup hf hf' t x).differentiableAt

/-- **The gradient commutes with the Ornstein–Uhlenbeck semigroup.** If `f` is differentiable
and `‖Df(x)‖ ≤ C (1 + ‖x‖) ^ m` for every `x`, then for every real time `t`,
`∇ (P_t f) x = e^(-t) ∫ ∇ f d(ouKernel t x)`. -/
theorem gradient_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hf' : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    ∇ (ouSemigroup t f) x = Real.exp (-t) • ∫ y, ∇ f y ∂ouKernel t x :=
  (hasGradientAt_ouSemigroup hf hf' t x).gradient

/-- **Directional derivatives commute with the Ornstein–Uhlenbeck semigroup.** If `f` is
differentiable and `‖Df(x)‖ ≤ C (1 + ‖x‖) ^ m` for every `x`, then for every real time `t` and
every direction `v`, `D(P_t f)(x) v = e^(-t) P_t (Df(·) v) x`. -/
theorem fderiv_ouSemigroup_apply {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {m : ℕ} (hf' : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m) (t : ℝ)
    (x v : EuclideanSpace ℝ ι) :
    fderiv ℝ (ouSemigroup t f) x v =
      Real.exp (-t) * ouSemigroup t (fun y ↦ fderiv ℝ f y v) x := by
  -- `∇ f` has polynomial growth, so it is integrable for the Gaussian law `ouKernel t x`.
  have hint : Integrable (∇ f) (ouKernel t x) :=
    memLp_one_iff_integrable.1 (IsGaussian.hasGaussianLaw_id.memLp_comp_of_norm_le
      (g := ∇ f) (measurable_gradient f).aestronglyMeasurable
      (fun y ↦ (norm_gradient_eq_norm_fderiv f y).trans_le (hf' y)) ENNReal.one_ne_top)
  rw [← inner_gradient_left, gradient_ouSemigroup hf hf' t x, real_inner_smul_left,
    real_inner_comm, ← integral_inner hint, ouSemigroup_def]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [real_inner_comm, inner_gradient_left]

end TauCeti.Probability
