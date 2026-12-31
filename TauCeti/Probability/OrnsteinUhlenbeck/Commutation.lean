/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OrnsteinUhlenbeck.BackwardEquation
public import TauCeti.Probability.OrnsteinUhlenbeck.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Probability.Distributions.Gaussian.Integrable

/-!
# The generator commutes with the Ornstein–Uhlenbeck semigroup

Let `f` be a function on `EuclideanSpace ℝ ι` such that `f` and `Df` are differentiable and the
second derivative grows at most polynomially, `‖D²f(x)‖ ≤ C (1 + ‖x‖) ^ m`; every `C²` function
with this growth qualifies. This file proves that the Ornstein–Uhlenbeck generator
`L f = Δ f - ⟪x, ∇ f⟫` commutes with the semigroup: `L (P_t f) = P_t (L f)` for `t ≥ 0`.
With the backward equation `TauCeti.Probability.hasDerivWithinAt_ouSemigroup`, this completes the
description of the time derivative of `P_t f x`: it is `P_t (L f) x = L (P_t f) x`.

The proof is the computation in space. Differentiating `P_t f x = ∫ f d(ouKernel t x)` twice under
the integral sign, each derivative brings out a factor `e^(-t)`:

  `D²(P_t f)(x) = e^(-2t) ∫ D²f d(ouKernel t x)`,  `Δ (P_t f) x = e^(-2t) P_t (Δ f) x`.

Together with `D(P_t f)(x) x = e^(-t) P_t (Df(·) x) x`
(`TauCeti.Probability.fderiv_ouSemigroup_apply`) this gives
`L (P_t f) x = e^(-2t) P_t (Δ f) x - e^(-t) P_t (Df(·) x) x`, and Stein's identity for the
Gaussian law `ouKernel t x` identifies the right side with `P_t (L f) x`
(`TauCeti.Probability.ouSemigroup_ouGenerator_eq_laplacian_sub_fderiv`).

The formulas for `D²(P_t f)` and `Δ (P_t f)` hold for every real `t`: for `t < 0` they are the
chain rule for `x ↦ f (e^(-t) • x)`. The commutation fails for `t < 0`: there
`L (P_t f) x - P_t (L f) x = (e^(-2t) - 1) Δ f (e^(-t) • x)`.

## Main statements

* `TauCeti.Probability.hasFDerivAt_fderiv_ouSemigroup`,
  `TauCeti.Probability.fderiv_fderiv_ouSemigroup`:
  `D²(P_t f)(x) = e^(-2t) ∫ D²f d(ouKernel t x)` for every real `t`.
* `TauCeti.Probability.laplacian_ouSemigroup`: `Δ (P_t f) x = e^(-2t) P_t (Δ f) x` for every
  real `t`.
* `TauCeti.Probability.ouGenerator_ouSemigroup`: `L (P_t f) x = P_t (L f) x` for `t ≥ 0`.

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Lemma 2.22 and its proof, and Example 8.13.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014),
  Propositions 11.26 and 11.27.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Laplacian

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- **The second derivative of the Ornstein–Uhlenbeck semigroup.** If `f` and `Df` are
differentiable and `‖D²f(x)‖ ≤ C (1 + ‖x‖) ^ m` for every `x`, then for every real time `t` the
derivative of `D(P_t f)` at `x` is `e^(-2t) ∫ D²f d(ouKernel t x)`. -/
theorem hasFDerivAt_fderiv_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (fderiv ℝ f)) {C : ℝ} {m : ℕ}
    (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C * (1 + ‖x‖) ^ m) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fderiv ℝ (ouSemigroup t f))
      (Real.exp (-2 * t) • ∫ y, fderiv ℝ (fderiv ℝ f) y ∂ouKernel t x) x := by
  have hD2 (y : EuclideanSpace ℝ ι) : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C * (1 + ‖y‖) ^ m :=
    (norm_fderiv_fderiv f y).trans_le (hf₂ y)
  -- `D(P_t f) = e^(-t) ∫ Df d(ouKernel t ·)`, and `Df` is differentiated under the kernel again.
  rw [funext (fderiv_ouSemigroup hf (hf'.norm_fderiv_le_mul_one_add_norm_pow_succ hf₂) t),
    show Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) by rw [← Real.exp_add]; ring_nf,
    mul_smul]
  exact (hasFDerivAt_integral_ouKernel hf' hD2 t x).const_smul (Real.exp (-t))

/-- **The second derivative of the Ornstein–Uhlenbeck semigroup.** If `f` and `Df` are
differentiable and `‖D²f(x)‖ ≤ C (1 + ‖x‖) ^ m` for every `x`, then for every real time `t`,
`D²(P_t f)(x) = e^(-2t) ∫ D²f d(ouKernel t x)`. -/
theorem fderiv_fderiv_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (fderiv ℝ f)) {C : ℝ} {m : ℕ}
    (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C * (1 + ‖x‖) ^ m) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (ouSemigroup t f)) x =
      Real.exp (-2 * t) • ∫ y, fderiv ℝ (fderiv ℝ f) y ∂ouKernel t x :=
  (hasFDerivAt_fderiv_ouSemigroup hf hf' hf₂ t x).fderiv

/-- **The Laplacian of the Ornstein–Uhlenbeck semigroup.** If `f` and `Df` are
differentiable and `‖D²f(x)‖ ≤ C (1 + ‖x‖) ^ m` for every `x`, then for every real time `t`,
`Δ (P_t f) x = e^(-2t) P_t (Δ f) x`: the Laplacian commutes with the semigroup up to the factor
`e^(-2t)`. -/
theorem laplacian_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (fderiv ℝ f)) {C : ℝ} {m : ℕ}
    (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C * (1 + ‖x‖) ^ m) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    Δ (ouSemigroup t f) x = Real.exp (-2 * t) * ouSemigroup t (Δ f) x := by
  -- `D²f` has polynomial growth, so it is integrable for the Gaussian law `ouKernel t x`. It is
  -- stated without a type ascription: elaborating `Integrable` at the nested type
  -- `E →L[ℝ] E →L[ℝ] ℝ` directly fails to find its `ContinuousENorm` instance.
  have hint := IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow (μ := ouKernel t x)
    (measurable_fderiv ℝ (fderiv ℝ f)).aestronglyMeasurable
    fun y ↦ (norm_fderiv_fderiv f y).trans_le (hf₂ y)
  -- The Laplacian is the trace of the second derivative, and the trace commutes with integrals.
  rw [laplacian_eq_traceL, fderiv_fderiv_ouSemigroup hf hf' hf₂ t x, map_smul,
    ← ContinuousLinearMap.integral_comp_comm _ hint, smul_eq_mul, ouSemigroup_def]
  simp_rw [← laplacian_eq_traceL]

/-- **The generator commutes with the Ornstein–Uhlenbeck semigroup.** If `f` and `Df` are
differentiable and `‖D²f(x)‖ ≤ C (1 + ‖x‖) ^ m` for every `x`, then for `t ≥ 0`,
`L (P_t f) x = P_t (L f) x`. This covers every `C²` function whose second derivative grows at most
polynomially.

For `t < 0` this fails: there `P_t f x = f (e^(-t) • x)`, and
`L (P_t f) x - P_t (L f) x = (e^(-2t) - 1) Δ f (e^(-t) • x)`. -/
theorem ouGenerator_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (fderiv ℝ f)) {C : ℝ} {m : ℕ}
    (hf₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C * (1 + ‖x‖) ^ m) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ ι) :
    ouGenerator (ouSemigroup t f) x = ouSemigroup t (ouGenerator f) x := by
  rw [ouGenerator_eq_laplacian_sub_fderiv, laplacian_ouSemigroup hf hf' hf₂ t x,
    fderiv_ouSemigroup_apply hf (hf'.norm_fderiv_le_mul_one_add_norm_pow_succ hf₂) t x x,
    ouSemigroup_ouGenerator_eq_laplacian_sub_fderiv hf' hf₂ ht x]

end TauCeti.Probability
