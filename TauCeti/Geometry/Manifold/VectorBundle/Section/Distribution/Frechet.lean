/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable

/-!
# Bundle tests over a compact manifold form a Fréchet space

Over a compact manifold `M` every smooth section of a vector bundle `V` is compactly supported, and
the test topology of the bundle tests `TauCeti.BundleTest I F V` is the `C^∞` topology of the smooth
sections (`TauCeti.BundleTest.ofCompactSpaceCLE`). So the bundle tests are first countable and,
when the model fibre `F` is a Banach space, complete, hence, being locally convex and Hausdorff, a
Fréchet space. This makes the closed graph theorem available for maps into the bundle tests.

## Main results

* `TauCeti.BundleTest.instFirstCountableTopologyOfCompactSpace`: the bundle tests over a compact
  manifold are first countable.
* `TauCeti.BundleTest.completeSpace_rightUniformSpace`: they are complete when the model fibre is
  a Banach space, for the uniform structure of their additive topological group.

## References

* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Chapter 10 (the Fréchet spaces of smooth functions).
-/

public section

open Bundle ContMDiffSection TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **Bundle tests over a compact manifold are first countable.** -/
instance instFirstCountableTopologyOfCompactSpace : FirstCountableTopology (BundleTest I F V) := by
  let U (x : M) : Opens M := ⟨_, (trivializationAt F V x).open_baseSet⟩
  have hcover (x : M) : ∃ y, x ∈ U y := ⟨x, mem_baseSet_trivializationAt F V x⟩
  let _ := frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x) U
    fun _ ↦ subset_rfl
  have := metrizableSpace_frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x) U
    (fun _ ↦ subset_rfl) hcover
  exact (ofCompactSpaceCLE (I := I) (fun x : M ↦ trivializationAt F V x) U (fun _ ↦ subset_rfl)
    hcover).symm.toHomeomorph.isInducing.firstCountableTopology

variable (I F V) in
/-- **Bundle tests over a compact manifold are complete**, when the model fibre is a Banach space.
With the first countability of `TauCeti.BundleTest.instFirstCountableTopologyOfCompactSpace` they
form a Fréchet space. The uniform structure is that of the additive topological group, supplied
explicitly because the bundle tests carry only their topology. -/
theorem completeSpace_rightUniformSpace [CompleteSpace F] :
    let _ := IsTopologicalAddGroup.rightUniformSpace (BundleTest I F V)
    CompleteSpace (BundleTest I F V) := by
  let _ := IsTopologicalAddGroup.rightUniformSpace (BundleTest I F V)
  have : IsUniformAddGroup (BundleTest I F V) := isUniformAddGroup_of_addCommGroup
  let U (x : M) : Opens M := ⟨_, (trivializationAt F V x).open_baseSet⟩
  have hcover (x : M) : ∃ y, x ∈ U y := ⟨x, mem_baseSet_trivializationAt F V x⟩
  let _ := frameUniformSpace (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x) U
    fun _ ↦ subset_rfl
  have := isUniformAddGroup_frameUniformSpace (I := I) (n := ∞)
    (fun x : M ↦ trivializationAt F V x) U fun _ ↦ subset_rfl
  have := completeSpace_frameTopology (I := I) (n := ∞) (fun x : M ↦ trivializationAt F V x) U
    (fun _ ↦ subset_rfl) hcover
  -- A linear homeomorphism is a uniform equivalence.
  let e := ofCompactSpaceCLE (I := I) (fun x : M ↦ trivializationAt F V x) U (fun _ ↦ subset_rfl)
    hcover
  have he : IsUniformInducing e.symm :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := e.symm) e.symm.toHomeomorph.isInducing
  exact (completeSpace_congr (e := e.symm.toEquiv) he.isUniformEmbedding).2 inferInstance

end TauCeti.BundleTest
