/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap

/-!
# Supports of distributional sections under bundle maps

A smooth section `A` of the hom bundle `Hom(V, W)` acts on the distributional sections of `V`
(`TauCeti.BundleDistribution.mapCLM`). This action is local: the support of `A T` lies in the
support of `T` (`TauCeti.BundleDistribution.dsupport_mapCLM_subset`). Since `A` sends the
distributional section of a section `u` to that of `x ↦ A x (u x)`, it follows that if `T` agrees
with `u` near a point, then `A T` agrees with `A u` near that point
(`TauCeti.BundleDistribution.notMem_dsupport_mapCLM_sub_ofSection`). So bundle maps preserve the
points near which a distributional section is smooth
(`TauCeti.BundleDistribution.exists_notMem_dsupport_mapCLM_sub_ofSection`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions on manifolds, with values in vector bundles).
-/

public section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti.BundleDistribution

open BundleTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {A : ∀ x, V x →L[ℝ] W x}
  (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (A x)))

/-- The distributional section `A T`, for a smooth bundle map `A`, is supported in the support of
`T`. -/
theorem dsupport_mapCLM_subset [LindelofSpace M] {U : Type} [AddCommGroup U] [Module ℝ U]
    [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousConstSMul ℝ U]
    (T : BundleDistribution I M F V U) :
    dsupport ⇑(mapCLM hA T) ⊆ dsupport ⇑T := by
  rw [mapCLM_eq_localOperatorDualCLM, ← precompCompactConvergenceCLM_mapCLM_eq_localOperatorDualCLM]
  exact dsupport_precompCompactConvergenceCLM_mapCLM_subset _ _ T

/-- If a distributional section `T` agrees near `x` with the distributional section of the locally
integrable section `u`, then `A T`, for a smooth bundle map `A`, agrees near `x` with that of
`y ↦ A y (u y)`. -/
theorem notMem_dsupport_mapCLM_sub_ofSection [MeasurableSpace E] [BorelSpace E]
    [SigmaCompactSpace M] {T : BundleDistribution I M F V} {x : M} {u : (x : M) → V x}
    (hu : LocallyIntegrableSection I F u) (hx : x ∉ dsupport ⇑(T - ofSection I F u)) :
    x ∉ dsupport ⇑(mapCLM hA T - ofSection I G fun y ↦ A y (u y)) := by
  rw [← mapCLM_ofSection hA hu, ← map_sub]
  exact fun h ↦ hx (dsupport_mapCLM_subset hA _ h)

/-- **Bundle maps preserve smoothness near a point.** If a distributional section `T` agrees near
`x` with the distributional section of a smooth section of `V`, then `A T`, for a smooth bundle map
`A`, agrees near `x` with the distributional section of a smooth section of `W`. -/
theorem exists_notMem_dsupport_mapCLM_sub_ofSection [MeasurableSpace E] [BorelSpace E]
    [SigmaCompactSpace M] {T : BundleDistribution I M F V} {x : M}
    (hT : ∃ u : Cₛ^∞⟮I; F, V⟯, x ∉ dsupport ⇑(T - ofSection I F u)) :
    ∃ w : Cₛ^∞⟮I; G, W⟯, x ∉ dsupport ⇑(mapCLM hA T - ofSection I G w) := by
  obtain ⟨u, hu⟩ := hT
  exact ⟨⟨_, hA.clm_bundle_apply u.contMDiff⟩, notMem_dsupport_mapCLM_sub_ofSection hA
    (u.contMDiff.continuous.locallyIntegrableSection I) hu⟩

end TauCeti.BundleDistribution
