/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Global
public import TauCeti.Geometry.Manifold.Topology
public import TauCeti.Topology.ConnectedComponents
import TauCeti.Geometry.Manifold.RegularValue.Fibre
import TauCeti.Geometry.Manifold.Sard.EqualDimension

/-!
# Degree on a finite union of components

The signed count of a finite fibre is additive over a finite partition into open submanifolds
with their restricted orientations. It follows that the degree of a smooth map from a compact
boundaryless manifold to a connected manifold is the sum of the degrees on its connected
components.
-/

public section

open Function Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E E' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

open Manifold.Orientation

/-- For a finite fibre, the signed count is the sum of the signed counts of the restrictions to
a finite partition into open submanifolds, each carrying the restricted source orientation. -/
theorem degreeAtRegularValue_eq_finsum_of_iSup_eq_top
    [IsManifold I 1 M] [IsManifold J 1 N] {ι κ : Type*} [Fintype ι] [Finite κ]
    (o : Manifold.Orientation I M ι) (o' : Manifold.Orientation J N ι)
    (U : κ → Opens M) (hdisj : Pairwise (Disjoint on U)) (hU : ⨆ i, U i = ⊤)
    {f : M → N} {y : N} (hfin : (f ⁻¹' {y}).Finite) :
    degreeAtRegularValue o o' f y =
      ∑ᶠ i, degreeAtRegularValue (o.restrict (U i)) o' (f ∘ (Subtype.val : U i → M)) y := by
  let S (i : κ) := f ⁻¹' {y} ∩ (U i : Set M)
  have hS : ⋃ i, S i = f ⁻¹' {y} := by
    change ⋃ i, f ⁻¹' {y} ∩ (U i : Set M) = f ⁻¹' {y}
    rw [← inter_iUnion, ← Opens.coe_iSup, hU, Opens.coe_top, inter_univ]
  have hd : Pairwise (Disjoint on S) := fun i j hij ↦
    (Opens.coe_disjoint.mpr (hdisj hij)).mono inter_subset_right inter_subset_right
  calc
    degreeAtRegularValue o o' f y = ∑ᶠ x ∈ ⋃ i, S i, orientationSign o o' f x := by
      rw [hS, degreeAtRegularValue_def]
    _ = ∑ᶠ i, ∑ᶠ x ∈ S i, orientationSign o o' f x :=
      finsum_mem_iUnion hd fun i ↦ hfin.subset inter_subset_left
    _ = ∑ᶠ i, degreeAtRegularValue (o.restrict (U i)) o'
        (f ∘ (Subtype.val : U i → M)) y := by
      apply finsum_congr
      intro i
      have hSi : S i = (Subtype.val : U i → M) '' ((f ∘ Subtype.val) ⁻¹' {y}) := by
        rw [preimage_comp, image_preimage_eq_inter_range, Subtype.range_val]
      rw [hSi, finsum_mem_image Subtype.val_injective.injOn, degreeAtRegularValue_def]
      refine finsum_mem_congr rfl fun x _ ↦ ?_
      rw [(isLocalDiffeomorph_subtype_val (I := I) (n := 1) x).orientationSign_comp
        one_ne_zero (o.restrict (U i)) o o' f,
        orientationSign_of_isOrientationPreservingAt (o.isOrientationPreservingAt_restrict (U i) x),
        mul_one]

/-- The degree of a smooth map from a compact boundaryless manifold to a connected boundaryless
manifold is the sum of the degrees on the connected components of the source, with their
restricted orientations. -/
theorem degree_eq_finsum_connectedComponents
    [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
    [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N] [SigmaCompactSpace N]
    [ConnectedSpace N] {k : ℕ}
    (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation J N (Fin k))
    {f : M → N} (hf : ContMDiff I J ∞ f) :
    let := I.locallyPathConnectedSpace_of_chartedSpace M
    degree o o' f = ∑ᶠ C : ConnectedComponents M,
      degree (o.restrict C.opens) o' (f ∘ (Subtype.val : C.opens → M)) := by
  let := I.locallyPathConnectedSpace_of_chartedSpace M
  have hdim := o.card_eq.symm.trans o'.card_eq
  obtain ⟨y, hy⟩ := (dense_isRegularValue hdim (hf.mdifferentiable (by simp))).nonempty
  have hproper := hf.continuous.isProperMap
  rw [degree_eq_degreeAtRegularValue o o' hf hproper hy]
  refine (degreeAtRegularValue_eq_finsum_of_iSup_eq_top o o' _
    ConnectedComponents.pairwise_disjoint_opens ConnectedComponents.iSup_opens
    (hy.finite_preimage_of_isProperMap hdim hproper)).trans ?_
  apply finsum_congr
  intro C
  let : CompactSpace C.opens :=
    isCompact_iff_compactSpace.mp (ConnectedComponents.isClopen_opens C).isClosed.isCompact
  have hlocal : IsLocalDiffeomorph I I ∞ (Subtype.val : C.opens → M) :=
    isLocalDiffeomorph_subtype_val
  have hsmooth := hf.comp hlocal.contMDiff
  exact (degree_eq_degreeAtRegularValue (o.restrict C.opens) o' hsmooth
    hsmooth.continuous.isProperMap (hlocal.isRegularValue_comp (by simp) hy)).symm

end TauCeti
