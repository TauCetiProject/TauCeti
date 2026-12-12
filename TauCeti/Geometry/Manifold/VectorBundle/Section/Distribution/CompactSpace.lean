/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution

/-!
# Bundle tests on a compact manifold

On a compact manifold every smooth section of a vector bundle `V` is compactly supported, so the
smooth sections and the bundle tests `TauCeti.BundleTest I F V` are the same space
(`TauCeti.BundleTest.ofCompactSpace`). This file shows that they are the same topological vector
space: the test topology, the final locally convex topology of the fixed-compact support stages,
is the `C^∞` topology `ContMDiffSection.frameTopology` of any covering family of smooth frames
(`TauCeti.BundleTest.ofCompactSpaceCLE`). This follows from
`ContMDiffSection.compactlySupportedTopology_eq_induced`, by which on a compact base the test
topology is the one induced from the `C^∞` topology of all sections.

Consequently a continuous linear map on bundle tests, such as the action of a pseudodifferential
operator (`TauCeti.BundleTest.sectionPseudodifferentialCLM`), is continuous on smooth sections for
the `C^∞` topology.

## Main definitions

* `TauCeti.BundleTest.ofCompactSpaceCLE`: on a compact manifold, the smooth sections with the
  `C^∞` topology of a covering family of smooth frames, continuously identified with the bundle
  tests.
-/

public noncomputable section

open Bundle TopologicalSpace ContMDiffSection
open scoped ContDiff Manifold

namespace TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  (hcover : ∀ x : M, ∃ i, x ∈ U i)

/-- **Smooth sections of a compact manifold are bundle tests.** On a compact manifold, the smooth
sections with the `C^∞` topology `ContMDiffSection.frameTopology` of any covering family of smooth
frames are continuously linearly equivalent to the bundle tests, through
`TauCeti.BundleTest.ofCompactSpace`. -/
def ofCompactSpaceCLE :
    let _ := frameTopology (I := I) (n := ∞) e U hU
    Cₛ^∞⟮I; F, V⟯ ≃L[ℝ] BundleTest I F V := by
  let _ := frameTopology (I := I) (n := ∞) e U hU
  let _ := compactlySupportedTopology (I := I) (n := ∞) e U hU
  have hind := compactlySupportedTopology_eq_induced (I := I) (n := ∞) e U hU
  refine ContinuousLinearEquiv.mk (ofCompactSpace I F V) ?_ ?_
  · -- `ofCompactSpace` is the inclusion into compactly supported sections, which carry the
    -- topology induced from all sections, followed by `ofCompactlySupportedCLE`.
    refine ((ofCompactlySupportedCLE e U hU hcover).continuous.comp (f := fun s ↦
      (⟨s, compactlySupported_eq_top (I := I) (F := F) (n := ∞) (V := V) ▸ Submodule.mem_top⟩ :
        compactlySupported I F ∞ V)) ?_).congr fun s ↦ ext fun x ↦ by simp
    rw [hind]
    exact continuous_induced_rng.2 continuous_id
  · -- The inverse is `ofCompactlySupportedCLE⁻¹` followed by forgetting the compact support.
    refine (continuous_val_compactlySupportedTopology (I := I) (n := ∞) e U hU).comp
      (ofCompactlySupportedCLE e U hU hcover).symm.continuous |>.congr fun φ ↦ ?_
    exact ContMDiffSection.ext fun x ↦ by simp

/-- As a map, `TauCeti.BundleTest.ofCompactSpaceCLE` is `TauCeti.BundleTest.ofCompactSpace`. -/
@[simp]
theorem coe_ofCompactSpaceCLE :
    let _ := frameTopology (I := I) (n := ∞) e U hU
    ⇑(ofCompactSpaceCLE e U hU hcover) = ofCompactSpace I F V :=
  (rfl)

/-- As a map, the inverse of `TauCeti.BundleTest.ofCompactSpaceCLE` is the inverse of
`TauCeti.BundleTest.ofCompactSpace`. -/
@[simp]
theorem coe_ofCompactSpaceCLE_symm :
    let _ := frameTopology (I := I) (n := ∞) e U hU
    ⇑(ofCompactSpaceCLE e U hU hcover).symm = (ofCompactSpace I F V).symm :=
  (rfl)

end TauCeti.BundleTest
