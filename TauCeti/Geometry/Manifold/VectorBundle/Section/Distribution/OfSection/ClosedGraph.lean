/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Analysis.LocallyConvex.ClosedGraph
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Cutoff
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.DoubleDual

/-!
# Continuity of linear maps into the smooth sections, tested on dual densities

Let `V` be a smooth real vector bundle of finite rank over a boundaryless Hausdorff `σ`-compact
manifold `M`. A smooth section `u` of `V` pairs with the dual-density tests `φ` of `V` to the
numbers `∫ φ (u)`, the values of its distributional section
`TauCeti.BundleDistribution.ofSection`. For fixed `φ` this number is continuous in `u` for the `C^∞`
topology (`TauCeti.BundleDistribution.continuous_ofSection_apply`), and these numbers determine `u`.

So the closed graph theorem says that a linear map `L` from a barrelled space `A` to the smooth
sections of `V` is continuous for the `C^∞` topology as soon as every pairing `a ↦ ∫ φ (L a)` is
continuous (`ContMDiffSection.continuous_of_forall_continuous_ofSection_apply`). No estimate of the
derivatives of `L a` is needed. The space `A` may be a space of distributional sections
(`TauCeti.BundleTest.instBarrelledSpaceDual`), which is not metrizable.

## Main results

* `TauCeti.BundleDistribution.continuous_ofSection_apply`: `u ↦ ∫ φ (u)` is continuous on the smooth
  sections.
* `ContMDiffSection.continuous_of_forall_continuous_ofSection_apply`: the closed graph theorem for
  linear maps from a barrelled space to the smooth sections.

## References

* H. H. Schaefer, M. P. Wolff, *Topological Vector Spaces*, Chapter IV, §8 (the open mapping and
  closed graph theorems).
* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Chapter 10 (the Fréchet spaces of smooth functions).
-/

public section

open Bundle Set TopologicalSpace Topology
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]

/-- **The pairing `u ↦ ∫ φ (u)` with a fixed dual-density test `φ` is continuous on the smooth
sections** `u` of `V`, compactly supported or not, for the `C^∞` topology of any covering family of
frames. -/
theorem TauCeti.BundleDistribution.continuous_ofSection_apply (hcover : ∀ x, ∃ i, x ∈ U i)
    (φ : DualDensityTest I M F V) :
    letI := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
    Continuous fun u : Cₛ^∞⟮I; F, V⟯ ↦ BundleDistribution.ofSection I F (⇑u) φ := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  -- The pairing depends only on `g u`, for a cutoff `g` equal to `1` on the support of `φ`.
  obtain ⟨g, hg, hg1⟩ := φ.isCompact_tsupport.exists_contMDiffMap_one_nhds_hasCompactSupport I
  refine ((BundleTest.ofSectionApplyCLM φ).continuous.comp
    (BundleTest.continuous_cutoff e U hU hcover hg)).congr fun u ↦ ?_
  rw [Function.comp_apply, BundleTest.ofSectionApplyCLM_apply,
    ofSection_apply ((BundleTest.contMDiff _).continuous.locallyIntegrableSection I),
    ofSection_apply (u.contMDiff.continuous.locallyIntegrableSection I)]
  congr 1
  funext x
  by_cases hx : φ x = 0
  · simp [hx]
  · simp [hg1.self_of_nhdsSet x (subset_closure hx)]

/-- **The closed graph theorem for linear maps into the smooth sections.** Let `L` be a linear map
from a barrelled space `A` to the smooth sections of a bundle `V` of finite rank. If for every
dual-density test `φ` of `V` the pairing `a ↦ ∫ φ (L a)` is continuous, then `L` is continuous for
the `C^∞` topology of any covering family of frames. -/
theorem ContMDiffSection.continuous_of_forall_continuous_ofSection_apply
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I] (hcover : ∀ x, ∃ i, x ∈ U i)
    {A : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousSMul ℝ A] [BarrelledSpace ℝ A] (L : A →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (hL : ∀ φ : TauCeti.DualDensityTest I M F V,
      Continuous fun a ↦ TauCeti.BundleDistribution.ofSection I F (⇑(L a)) φ) :
    letI := frameTopology (I := I) (n := ∞) e U hU
    Continuous L := by
  let _ := frameUniformSpace (I := I) (n := ∞) e U hU
  have := isUniformAddGroup_frameUniformSpace (I := I) (n := ∞) e U hU
  have := metrizableSpace_frameTopology (I := I) (n := ∞) e U hU hcover
  have := continuousSMul_frameTopology (I := I) (n := ∞) e U hU
  have := locallyConvexSpace_frameTopology (I := I) (n := ∞) e U hU
  have := completeSpace_frameTopology (I := I) (n := ∞) e U hU hcover
  refine L.continuous_of_injective_comp_of_barrelledSpace
    (g := fun u φ ↦ TauCeti.BundleDistribution.ofSection I F (⇑u) φ)
    (continuous_pi (TauCeti.BundleDistribution.continuous_ofSection_apply e U hU hcover))
    (fun u v h ↦ TauCeti.BundleDistribution.ofContMDiffSection_injective ?_) (continuous_pi hL)
  simpa only [TauCeti.BundleDistribution.ofContMDiffSection_apply] using
    DFunLike.ext _ _ (congrFun h)
