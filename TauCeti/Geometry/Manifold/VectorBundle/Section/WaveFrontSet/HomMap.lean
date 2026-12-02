/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Hom
public import TauCeti.Geometry.Manifold.DifferentialOperator.WaveFrontSet
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Bundle homomorphisms do not enlarge wave front sets

Let `A` be a smooth bundle homomorphism from `W₁` to `W₂` over a manifold `M`, acting on
functionals on bundle tests by the transpose of precomposition
(`TauCeti.BundleTest.precompHomDualCLM`); on distributional sections this is `u ↦ A u`. It acts on
sections as an operator of order `0` (`TauCeti.mapLinearMap_mem_differentialOperators_zero`), whose
transposes do not enlarge wave front sets
(`TauCeti.BundleTest.waveFrontSet_localOperatorDualCLM_subset`), so `WF(A u) ⊆ WF(u)`.

## Main declarations

* `TauCeti.BundleTest.IsMicrolocallySmoothAt.precompHomDualCLM`,
  `TauCeti.BundleTest.waveFrontSet_precompHomDualCLM_subset`: bundle homomorphisms do not enlarge
  wave front sets, `WF(A u) ⊆ WF(u)`.
-/

public noncomputable section

open Bundle Set Function TopologicalSpace ContMDiffSection
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti

/-! ### Wave front sets -/

section WaveFrontSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [LindelofSpace M]
  {F₁ F₂ G : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W₁ : M → Type*} [∀ x, AddCommGroup (W₁ x)] [∀ x, Module ℝ (W₁ x)]
  [∀ x, TopologicalSpace (W₁ x)] [TopologicalSpace (TotalSpace F₁ W₁)]
  [FiberBundle F₁ W₁] [VectorBundle ℝ F₁ W₁] [ContMDiffVectorBundle ∞ F₁ W₁ 𝓘(ℝ, E)]
  {W₂ : M → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  [∀ x, TopologicalSpace (W₂ x)] [∀ x, IsTopologicalAddGroup (W₂ x)]
  [∀ x, ContinuousSMul ℝ (W₂ x)] [TopologicalSpace (TotalSpace F₂ W₂)]
  [FiberBundle F₂ W₂] [VectorBundle ℝ F₂ W₂] [ContMDiffVectorBundle ∞ F₂ W₂ 𝓘(ℝ, E)]
  {L : M → Type*} [∀ x, AddCommGroup (L x)] [∀ x, Module ℝ (L x)]
  [∀ x, TopologicalSpace (L x)] [∀ x, IsTopologicalAddGroup (L x)]
  [∀ x, ContinuousSMul ℝ (L x)] [TopologicalSpace (TotalSpace G L)]
  [FiberBundle G L] [VectorBundle ℝ G L] [ContMDiffVectorBundle ∞ G L 𝓘(ℝ, E)]

namespace BundleTest

omit [FiniteDimensional ℝ F₁] in
/-- Precomposition with `A` is the action on tests of the bundle map `s ↦ s ∘ A`, an operator of
order `0` between sections of the hom bundles. -/
private theorem precompHomDualCLM_eq_localOperatorDualCLM
    (A : Cₛ^∞⟮𝓘(ℝ, E); F₁ →L[ℝ] F₂, fun x ↦ W₁ x →L[ℝ] W₂ x⟯)
    (T : BundleTest 𝓘(ℝ, E) (F₁ →L[ℝ] G) (fun x ↦ W₁ x →L[ℝ] L x) →L_c[ℝ] ℝ) :
    precompHomDualCLM G L ℝ A T = localOperatorDualCLM
      (mapLinearMap (fun x ↦ (ContinuousLinearMap.precomp (L x) (A x)).toLinearMap)
        A.contMDiff_precomp)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
        (mapLinearMap_mem_differentialOperators_zero _ _)) T := by
  ext s
  simp only [precompHomDualCLM_apply, localOperatorDualCLM_apply]
  congr 1
  ext x
  simp

/-- **Bundle homomorphisms preserve microlocal smoothness.** If a functional `T` on the tests with
values in `Hom(W₁, L)` is microlocally smooth at a covector, so is `s ↦ T (s ∘ A)`, for a smooth
bundle homomorphism `A : W₁ → W₂`. -/
theorem IsMicrolocallySmoothAt.precompHomDualCLM
    (A : Cₛ^∞⟮𝓘(ℝ, E); F₁ →L[ℝ] F₂, fun x ↦ W₁ x →L[ℝ] W₂ x⟯)
    {T : BundleTest 𝓘(ℝ, E) (F₁ →L[ℝ] G) (fun x ↦ W₁ x →L[ℝ] L x) →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ} (h : IsMicrolocallySmoothAt T x ξ) :
    IsMicrolocallySmoothAt (precompHomDualCLM G L ℝ A T) x ξ := by
  rw [precompHomDualCLM_eq_localOperatorDualCLM]
  exact h.localOperatorDualCLM (mapLinearMap_mem_differentialOperators_zero _ _)

/-- **Bundle homomorphisms do not enlarge wave front sets**: the wave front set of
`s ↦ T (s ∘ A)` lies in that of `T`. For distributional sections, `WF(A u) ⊆ WF(u)`. -/
theorem waveFrontSet_precompHomDualCLM_subset
    (A : Cₛ^∞⟮𝓘(ℝ, E); F₁ →L[ℝ] F₂, fun x ↦ W₁ x →L[ℝ] W₂ x⟯)
    (T : BundleTest 𝓘(ℝ, E) (F₁ →L[ℝ] G) (fun x ↦ W₁ x →L[ℝ] L x) →L_c[ℝ] ℝ) :
    waveFrontSet 𝓘(ℝ, E) (precompHomDualCLM G L ℝ A T) ⊆ waveFrontSet 𝓘(ℝ, E) T :=
  fun _ hp ↦ mem_waveFrontSet_iff.2 ⟨(mem_waveFrontSet_iff.1 hp).1,
    fun h ↦ (mem_waveFrontSet_iff.1 hp).2 (h.precompHomDualCLM A)⟩

end BundleTest

end WaveFrontSet

end TauCeti
