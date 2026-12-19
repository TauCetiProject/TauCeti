/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Gradient
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic

/-!
# Weak derivative transfer against test gradients

A weak directional derivative transfers from the gradient of a differentiated scalar test
function to a vector field. The identity follows by testing the weak derivative against the
bundled test gradient and commuting its classical derivatives. As a consequence, weak
directional derivatives preserve weak solenoidality.
-/

public noncomputable section

open InnerProductSpace LineDeriv MeasureTheory Set TestFunction TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace TauCeti

section VectorForcing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} {Ω : Opens E} {e : E} {G H : E → E}

/-- A weak derivative of a vector field transfers from a test gradient to that field. -/
theorem integral_inner_gradient_lineDeriv_eq_neg
    (hG : HasWeakLineDerivOn μ Ω G H e) (φ : 𝓓(Ω, ℝ)) :
    letI : CompleteSpace E := hG.completeSpace
    ∫ x in Ω, ⟪G x, ∇ (∂_{e} φ : 𝓓(Ω, ℝ)) x⟫_ℝ ∂μ =
      -∫ x in Ω, ⟪H x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ := by
  let : CompleteSpace E := hG.completeSpace
  by_cases hE : FiniteDimensional ℝ E
  swap
  · rw [TestFunction.eq_zero_of_not_finiteDimensional φ hE]
    simp
  rw [TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient
    (∂_{e} φ : 𝓓(Ω, ℝ)) G (∂_{e} φ : 𝓓(Ω, ℝ)).tsupport_subset,
    TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient φ H φ.tsupport_subset]
  have h := hG.integral_inner_lineDeriv_eq_neg (gradientCLM φ)
  have hgrad (x : E) : lineDeriv ℝ (gradientCLM φ : E → E) x e =
      ∇ (∂_{e} φ : 𝓓(Ω, ℝ)) x := by
    calc
      _ = fderiv ℝ (gradientCLM φ : E → E) x e :=
        TestFunction.lineDeriv_eq_fderiv (gradientCLM φ) le_top x e
      _ = _ := by rw [gradientCLM_apply, TestFunction.fderiv_gradient_apply]
  simp only [hgrad] at h
  simpa only [gradientCLM_apply, real_inner_comm] using h

/-- A weak directional derivative of a solenoidal field is solenoidal. -/
theorem IsSolenoidalOn.of_hasWeakLineDerivOn [CompleteSpace E] (hG : IsSolenoidalOn μ Ω G)
    (hGH : HasWeakLineDerivOn μ Ω G H e) : IsSolenoidalOn μ Ω H := by
  refine isSolenoidalOn_iff.mpr ⟨hGH.locallyIntegrableOn_deriv, fun φ ↦ ?_⟩
  by_cases hE : FiniteDimensional ℝ E
  swap
  · rw [TestFunction.eq_zero_of_not_finiteDimensional φ hE]
    simp
  have h := integral_inner_gradient_lineDeriv_eq_neg hGH φ
  rw [TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient
    (∂_{e} φ : 𝓓(Ω, ℝ)) G (∂_{e} φ : 𝓓(Ω, ℝ)).tsupport_subset,
    (isSolenoidalOn_iff.mp hG).2] at h
  rw [TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient
    φ H φ.tsupport_subset] at h
  exact neg_eq_zero.mp h.symm

end VectorForcing

end TauCeti
