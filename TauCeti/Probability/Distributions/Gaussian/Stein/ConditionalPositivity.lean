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
import TauCeti.Probability.Stein.ConditionalPositivity

/-!
# Conditional positivity of the Gaussian Stein factor

The covariance identity `ContDiff.integral_mul_comp_stdGaussian` and the sign criterion
`TauCeti.Probability.condExp_nonneg_of_stein_identity` give a nonnegative conditional
expectation for the Stein factor of a function of a standard Gaussian vector.
Subtracting the mean leaves the factor unchanged, so the function need not be centred.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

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
