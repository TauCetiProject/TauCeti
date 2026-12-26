/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Calculus.Gradient

/-!
# The Sobolev energy form against test functions

The principal energy form against a scalar test function is the integral pairing of its
classical gradient with the conormal gradient of the Sobolev function.

The weak equation `∫_U ∇φ ⬝ᵥ (a G) = 0` against test functions `φ` on `U` makes sense for any vector
field `G`, in particular for a classical or a weak gradient. It restricts to every open subset
(`TauCeti.PDE.setIntegral_matrixBilinearForm_eq_zero_of_le`) and follows from its classical form
`∫_U ⟨a G, ∇φ⟩ = 0` for smooth `φ` with compact support in `U`
(`TauCeti.PDE.setIntegral_matrixBilinearForm_eq_zero_of_forall_contDiff`).
-/

public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace TauCeti.PDE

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

section WeakEquation

variable {U V : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

omit [μ.IsAddHaarMeasure] in
/-- The weak equation `∫_U ∇φ ⬝ᵥ (a G) = 0` for a vector field `G`, against test functions on `U`,
restricts to every open `V ⊆ U`: a test function on `V`, extended by zero, is a test function on
`U`. The field `G` can be a classical or a weak gradient. -/
theorem setIntegral_matrixBilinearForm_eq_zero_of_le (hVU : V ≤ U)
    (heq : ∀ φ : 𝓓(U, ℝ), ∫ x in U,
      matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (G x) ∂μ = 0)
    (φ : 𝓓(V, ℝ)) :
    ∫ x in V, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (G x) ∂μ = 0 := by
  let ψ : 𝓓(U, ℝ) := TestFunction.monoCLM ℝ φ
  have hψ : (ψ : EuclideanSpace ℝ ι → ℝ) = φ := by simp [ψ, TestFunction.monoCLM_apply, hVU]
  have hzero (x : EuclideanSpace ℝ ι) (hx : x ∉ V) : ∇ (φ : EuclideanSpace ℝ ι → ℝ) x = 0 :=
    gradient_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)
  have hh := heq ψ
  simp only [hψ] at hh
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero U.isOpen.measurableSet hVU
    (fun x hx ↦ by simp [hzero x hx.2])] at hh
  exact hh

omit [μ.IsAddHaarMeasure] in
/-- The classical form `∫_U ⟨a G, ∇φ⟩ = 0` of the weak equation for a vector field `G`, for smooth
`φ` with compact support in `U`, gives its form `∫_U ∇φ ⬝ᵥ (a G) = 0` against test functions on `U`.
The field `G` can be a classical or a weak gradient. -/
theorem setIntegral_matrixBilinearForm_eq_zero_of_forall_contDiff [DecidableEq ι]
    (heq : ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∫ x in U, ⟪Matrix.toEuclideanLin (a x) (G x), ∇ φ x⟫_ℝ ∂μ = 0)
    (φ : 𝓓(U, ℝ)) :
    ∫ x in U, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (G x) ∂μ = 0 := by
  rw [← heq φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset]
  congr 1 with x
  rw [matrixBilinearForm_apply, ← Matrix.inner_toEuclideanCLM, real_inner_comm,
    ← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]

end WeakEquation

end TauCeti.PDE
