/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Gradient
public import TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation

/-!
# Differentiating divergence equations with finite coefficient regularity

A first weak derivative of an H¹ function, when itself H¹, commutes across the native
principal energy form with C¹ coefficients. The coefficient commutator is retained as a
vector-valued divergence forcing, so no second derivative of a coefficient is required.
The differentiated weak equation allows scalar and vector forcing with a weak derivative
in the chosen direction. No ellipticity, coefficient bounds or boundary condition is imposed.

## References

* L. C. Evans, *Partial Differential Equations*, Section 6.3.1, Theorem 2.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.10.
-/

public noncomputable section

open InnerProductSpace LineDeriv MeasureTheory Set TestFunction TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace TauCeti.PDE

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

end VectorForcing

section Principal

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)}

/-- The principal energy form against a test function is its conormal-gradient integral. -/
theorem energyFormH1_test_eq_setIntegral (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u : W1p μ Ω 2) (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ μ Ω 2 φ) =
      ∫ x in Ω, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
        (W1p.gradient u x) ∂μ := by
  rw [energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := μ) 2 φ] with x hx
  rw [W1p.gradient_ofTestFunctionₗ, hx]

/-- Differentiating scalar and vector forcing retains the C¹ coefficient commutator as divergence
forcing. Only weak directional derivatives of the forcing fields are assumed. -/
theorem energyFormH1_lineDeriv_eq_setIntegral_add_sub
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Ω)
    {f g : EuclideanSpace ℝ ι → ℝ} {G H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {u d : W1p μ Ω 2} {e : EuclideanSpace ℝ ι}
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ μ Ω 2 φ) =
      ∫ x in Ω, f x * φ x ∂μ +
        ∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂μ)
    (hd : HasWeakLineDerivOn μ Ω (W1p.value u) (W1p.value d) e)
    (hf : HasWeakLineDerivOn μ Ω f g e) (hG : HasWeakLineDerivOn μ Ω G H e)
    (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ μ Ω 2 φ) =
      ∫ x in Ω, g x * φ x ∂μ +
        ∫ x in Ω, ⟪H x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂μ -
        ∫ x in Ω, matrixBilinearForm
          (Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ a y i j) x e)
          (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient u x) ∂μ := by
  have hfφ : ∫ x in Ω, f x * lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x e ∂μ =
      -∫ x in Ω, g x * φ x ∂μ := by
    have h := hf.integral_lineDeriv_smul_eq_neg_integral_smul φ
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      ← setIntegral_smul_eq_integral_smul] at h
    simpa only [smul_eq_mul, mul_comm] using h
  rw [energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_hasWeakLineDerivOn ha hd, hu,
    integral_inner_gradient_lineDeriv_eq_neg hG, energyFormH1_test_eq_setIntegral]
  simp only [TestFunction.lineDerivOp_apply]
  rw [hfφ]
  ring

end Principal

end TauCeti.PDE
