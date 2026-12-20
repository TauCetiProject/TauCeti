/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Probability.Distributions.Gaussian.Stein.Factor
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.ConditionalExpectation.ContinuousTest
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Conditional positivity of Stein factors

A real random variable `T` representing the covariance of `X` with smooth functions of
itself by `E[(X - E X) φ(X)] = E[φ'(X) T]` need not have a pointwise sign. Its conditional
expectation given `X` is nonnegative. In particular, this holds for the Stein factor of a
function of a standard Gaussian vector, by `ContDiff.integral_mul_comp_stdGaussian`.

The sign argument is due to Nourdin and Peccati. A nonnegative continuous test has an
increasing primitive vanishing at the mean. The product of this primitive with the
centred variable is nonnegative. The continuous-test criterion
`MeasureTheory.Integrable.condExp_comap_nonneg_iff` then gives the conditional sign,
including for laws with atoms.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus: From Stein's Method
  to Universality*, Cambridge University Press, 2012, Proposition 2.9.4, p. 54.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- **Conditional positivity of a Stein factor.** If `T` represents the integration-by-parts
identity for `X - c` against `C¹` functions of `X` with bounded derivative, then `E[T | X] ≥ 0`
almost surely. The centre `c` can in particular be the mean of `X`. -/
theorem condExp_nonneg_of_stein_identity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X T : Ω → ℝ} {c : ℝ}
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → (∃ C, ∀ x, |deriv φ x| ≤ C) →
      ∫ ω, (X ω - c) * φ (X ω) ∂μ = ∫ ω, deriv φ (X ω) * T ω ∂μ) :
    0 ≤ᵐ[μ] μ[T | MeasurableSpace.comap X inferInstance] := by
  -- Outside its domain Mathlib defines conditional expectation to be zero.
  by_cases hX : Measurable X
  swap
  · rw [condExp_of_not_le (mt measurable_iff_comap_le.2 hX)]
  by_cases hμ : SigmaFinite (μ.trim hX.comap_le)
  swap
  · rw [condExp_of_not_sigmaFinite hX.comap_le hμ]
  by_cases hT : Integrable T μ
  swap
  · rw [condExp_of_not_integrable hT]
  refine (hT.condExp_comap_nonneg_iff hX).2 fun g hg ↦ ?_
  have hd := funext (g.continuous.deriv_integral _ c)
  have he := h _ (g.continuous.contDiff_one_primitive c)
    ⟨‖g‖, fun x ↦ by rw [hd]; exact g.norm_coe_le_norm x⟩
  rw [hd] at he
  rw [← he]
  refine integral_nonneg fun ω ↦ ?_
  rcases le_total c (X ω) with hω | hω
  · exact mul_nonneg (sub_nonneg.2 hω) (intervalIntegral.integral_nonneg_of_forall hω hg)
  · rw [intervalIntegral.integral_symm]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hω)
      (neg_nonpos.2 (intervalIntegral.integral_nonneg_of_forall hω hg))

/-- **Conditional positivity of the Gaussian Stein factor.** For `Z` a standard Gaussian
vector and `g` a `C¹` function with polynomially growing gradient,
`E[T_g(Z) | g(Z)] ≥ 0` almost surely, regardless of the mean of `g(Z)`. -/
theorem _root_.ContDiff.condExp_gaussianSteinFactor_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hg' : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ m) :
    0 ≤ᵐ[stdGaussian E] (stdGaussian E)[gaussianSteinFactor g |
      MeasurableSpace.comap g inferInstance] := by
  obtain ⟨C, m, hC⟩ := hg'
  let c := ⨍ x, g x ∂stdGaussian E
  -- Centre the input and translate the test by the same amount. Only gradients enter the factor.
  have hT : gaussianSteinFactor (fun x ↦ g x - c) = gaussianSteinFactor g := by
    funext x
    simp only [gaussianSteinFactor_def, sub_eq_add_neg, gradient_add_const]
  refine condExp_nonneg_of_stein_identity (c := c) fun φ hφ hφ' ↦ ?_
  obtain ⟨B, hB⟩ := hφ'
  have hshift : ContDiff ℝ 1 (fun y ↦ φ (y + c)) := hφ.comp (contDiff_id.add contDiff_const)
  have h := (hg.sub (contDiff_const (c := c))).integral_mul_comp_stdGaussian
    ⟨C, m, by simpa only [fderiv_sub_const] using hC⟩ (integral_sub_average _ _) hshift
    ⟨B, fun y ↦ by rw [deriv_comp_add_const]; exact hB _⟩
  simpa only [sub_add_cancel, deriv_comp_add_const, hT] using h

end TauCeti.Probability
