/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap

/-!
# Transposes of smooth bundle maps on functionals of bundle tests

Let `V` and `W` be smooth real vector bundles over a manifold `M` and let `ϕ x : V x → W x` be a
smooth family of fibrewise linear maps. It acts on bundle tests as the continuous linear map
`s ↦ (x ↦ ϕ x (s x))` (`TauCeti.BundleTest.mapCLM`). This file studies the transpose
`T ↦ T ∘ ϕ`, from the functionals on the tests of `W` to the functionals on the tests of `V`
(`TauCeti.BundleTest.mapDualCLM`), with values in any topological vector space.

When `V = B₂*` and `W = B₁*` are dual bundles, without density factor, and `ϕ` is the fibrewise
transpose of a bundle map `A : B₁ → B₂`, this is the action of `A` on distribution densities, from
those with values in `B₁` to those with values in `B₂`. (The action on distributional sections,
whose tests carry a density factor, is `TauCeti.BundleDistribution.mapCLM`.)

Over a finite-dimensional boundaryless Hausdorff Lindelöf manifold and for a bundle `V` of finite
rank, the transpose is that of a local operator (`TauCeti.BundleTest.localOperatorDualCLM`); the
definition here needs none of these hypotheses.

## Main declarations

* `TauCeti.BundleTest.mapDualCLM`: the transpose `T ↦ T ∘ ϕ`, a continuous linear map.
* `TauCeti.BundleTest.mapDualCLM_eq_localOperatorDualCLM`: comparison with the transpose of the
  local operator `ϕ`.
* `TauCeti.BundleTest.dsupport_mapDualCLM_subset`: `supp (T ∘ ϕ) ⊆ supp T`.
* `TauCeti.BundleTest.smulSectionDualCLM_mapDualCLM`: contracting `T ∘ ϕ` with a smooth section `s`
  is contracting `T` with `ϕ s`.
* `TauCeti.BundleTest.mapDualCLM_id`, `TauCeti.BundleTest.mapDualCLM_mapDualCLM`: functoriality.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and densities on manifolds, with values in vector bundles).
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I]
  {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [ContinuousConstSMul ℝ U]
  (ϕ : ∀ x, V x →ₗ[ℝ] W x)
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
    (fun p : TotalSpace F V ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G W)))

/-- The **transpose of a smooth bundle map** `ϕ` from `V` to `W`: a functional `T` on the tests of
`W` is sent to the functional `s ↦ T (ϕ s)` on the tests of `V`. It is a continuous linear map for
the topologies of uniform convergence on compact sets of tests. -/
def mapDualCLM : (BundleTest I G W →L_c[ℝ] U) →L[ℝ] BundleTest I F V →L_c[ℝ] U :=
  (mapCLM ϕ hϕ).precompCompactConvergenceCLM U

@[simp]
theorem mapDualCLM_apply (T : BundleTest I G W →L_c[ℝ] U) (s : BundleTest I F V) :
    mapDualCLM ϕ hϕ T s = T (mapCLM ϕ hϕ s) :=
  ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply _ _ _

/-- The transpose of a bundle map commutes with every scalar multiplication on the values, for
instance by complex numbers for complex-valued functionals. -/
@[simp]
theorem mapDualCLM_smul {R : Type*} [Monoid R] [DistribMulAction R U] [SMulCommClass ℝ R U]
    [ContinuousConstSMul R U] (c : R) (T : BundleTest I G W →L_c[ℝ] U) :
    mapDualCLM ϕ hϕ (c • T) = c • mapDualCLM ϕ hϕ T :=
  ContinuousLinearMap.precompCompactConvergenceCLM_smul _ c T

/-- The transpose of a bundle map `ϕ` is the transpose of the local operator
`ContMDiffSection.mapLinearMap ϕ`. -/
theorem mapDualCLM_eq_localOperatorDualCLM [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    [LindelofSpace M] [FiniteDimensional ℝ F] :
    mapDualCLM (U := U) ϕ hϕ = localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ)
      fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ := by
  ext T s
  rw [mapDualCLM_apply, localOperatorDualCLM_apply, mapCLM_eq_localOperatorCLM]

/-- A bundle map does not enlarge the support of a test. -/
theorem closure_mapCLM_ne_zero_subset (s : BundleTest I F V) :
    closure {x | mapCLM ϕ hϕ s x ≠ 0} ⊆ closure {x | s x ≠ 0} :=
  closure_mono fun x hx h ↦ hx (by rw [mapCLM_apply, h, map_zero])

/-- The transpose of a bundle map does not enlarge supports: `supp (T ∘ ϕ) ⊆ supp T`. -/
theorem dsupport_mapDualCLM_subset (T : BundleTest I G W →L_c[ℝ] U) :
    dsupport ⇑(mapDualCLM ϕ hϕ T) ⊆ dsupport ⇑T := by
  have h : ⇑(mapDualCLM ϕ hϕ T) = ⇑T ∘ ⇑(mapCLM ϕ hϕ) := funext fun s ↦ mapDualCLM_apply ϕ hϕ T s
  rw [h]
  exact dsupport_comp_subset_dsupport _ (closure_mapCLM_ne_zero_subset ϕ hϕ)

/-- **Contracting the transpose of a bundle map with a section**: `⟨T ∘ ϕ, s⟩ = ⟨T, ϕ s⟩`, for a
smooth section `s` of `V`. -/
theorem smulSectionDualCLM_mapDualCLM [FiniteDimensional ℝ E] (s : Cₛ^∞⟮I; F, V⟯)
    (T : BundleTest I G W →L_c[ℝ] U) :
    smulSectionDualCLM s (mapDualCLM ϕ hϕ T) =
      smulSectionDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ s) T := by
  ext φ
  simp only [smulSectionDualCLM_apply, mapDualCLM_apply]
  exact congrArg T (BundleTest.ext fun x ↦ by simp)

/-- The transpose of the identity bundle map is the identity. -/
@[simp]
theorem mapDualCLM_id (T : BundleTest I F V →L_c[ℝ] U) :
    mapDualCLM (fun x ↦ (LinearMap.id : V x →ₗ[ℝ] V x)) contMDiff_id T = T := by
  ext s
  rw [mapDualCLM_apply]
  exact congrArg T (BundleTest.ext fun x ↦ by simp)

/-- **Functoriality of transposes**: transposing by `ψ` and then by `ϕ` is transposing by
`ψ ∘ ϕ`. -/
theorem mapDualCLM_mapDualCLM {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {W' : M → Type*} [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)]
    [∀ x, TopologicalSpace (W' x)] [TopologicalSpace (TotalSpace G' W')] [FiberBundle G' W']
    [VectorBundle ℝ G' W'] [ContMDiffVectorBundle ∞ G' W' I] (ψ : ∀ x, W x →ₗ[ℝ] W' x)
    (hψ : ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, G')) ∞
      (fun p : TotalSpace G W ↦ (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace G' W')))
    (T : BundleTest I G' W' →L_c[ℝ] U) :
    mapDualCLM ϕ hϕ (mapDualCLM ψ hψ T) =
      mapDualCLM (fun x ↦ (ψ x).comp (ϕ x)) (hψ.comp hϕ) T := by
  ext s
  simp only [mapDualCLM_apply]
  exact congrArg T (BundleTest.ext fun x ↦ by simp)

end TauCeti.BundleTest
