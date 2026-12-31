/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.TotalSpace
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.DensityTranspose

/-!
# Density transposes of smooth bundle maps

Let `A` be a smooth section of the hom bundle `Hom(V, W)` over a manifold `M`. It acts on bundle
tests pointwise (`TauCeti.BundleTest.mapCLM`), and on the dual-density tests of `W` by
precomposition, `φ ↦ (x ↦ φ x ∘ A x)` (`TauCeti.BundleTest.precompCLM`). Since
`(φ x ∘ A x) (s x) = φ x (A x (s x))` at every point, precomposition is the density transpose of the
action on tests (`TauCeti.BundleTest.isDensityTranspose_mapCLM`). So the action of the operator
`s ↦ A s` on distributional sections, defined through its density transpose, is the action
`TauCeti.BundleDistribution.mapCLM` of the bundle map
(`TauCeti.BundleTest.extendBundleDistributionCLM_mapCLM`). This allows operators obtained from
others by composition with bundle maps to be extended to distributional sections.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributional sections of vector bundles).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti.BundleTest

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {A : ∀ x, V x →L[ℝ] W x}
  (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (A x)))

/-- **Precomposition is the density transpose of a bundle map**: for a smooth section `A` of the hom
bundle `Hom(V, W)`, `∫ (φ ∘ A) (s) = ∫ φ (A s)` for every dual-density test `φ` of `W` and every
test `s` of `V`. -/
theorem isDensityTranspose_mapCLM :
    (mapCLM (fun x ↦ (A x).toLinearMap)
      (contMDiff_totalSpace_of_contMDiff_hom hA)).IsDensityTranspose (precompCLM hA) :=
  ContinuousLinearMap.isDensityTranspose_iff.2 fun φ s ↦ by simp

end NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {A : ∀ x, V x →L[ℝ] W x}
  (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (A x)))

/-- The density transpose of a smooth bundle map is precomposition of dual-density tests with it. -/
theorem densityTranspose_mapCLM :
    (mapCLM (fun x ↦ (A x).toLinearMap)
      (contMDiff_totalSpace_of_contMDiff_hom hA)).densityTranspose = precompCLM hA :=
  (isDensityTranspose_mapCLM hA).densityTranspose_eq

/-- **The two actions of a bundle map on distributional sections agree**: extending the operator
`s ↦ A s` from tests to distributional sections through its density transpose gives the action
`TauCeti.BundleDistribution.mapCLM` of `A`. -/
theorem extendBundleDistributionCLM_mapCLM [FiniteDimensional ℝ G] :
    (mapCLM (fun x ↦ (A x).toLinearMap)
      (contMDiff_totalSpace_of_contMDiff_hom hA)).extendBundleDistributionCLM =
      BundleDistribution.mapCLM hA := by
  ext T φ
  rw [ContinuousLinearMap.extendBundleDistributionCLM_apply, densityTranspose_mapCLM hA,
    BundleDistribution.mapCLM_apply]

end TauCeti.BundleTest
