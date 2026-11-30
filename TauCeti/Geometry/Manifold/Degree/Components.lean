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
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Degree on a finite union of components

The signed count of a finite fibre is additive over a partition into open submanifolds with
their restricted orientations. Only finitely many pieces meet the fibre. The degree of a proper
smooth map between boundaryless manifolds, with connected target, is the sum of the degrees on
the connected components of the source.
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

private theorem finsum_orientationSign_inter_eq_degreeAtRegularValue_restrict
    [IsManifold I 1 M] [IsManifold J 1 N] {ι : Type*} [Fintype ι]
    (o : Manifold.Orientation I M ι) (o' : Manifold.Orientation J N ι)
    (U : Opens M) (f : M → N) (y : N) :
    ∑ᶠ x ∈ f ⁻¹' {y} ∩ (U : Set M), orientationSign o o' f x =
      degreeAtRegularValue (o.restrict U) o' (f ∘ (Subtype.val : U → M)) y := by
  have hU : f ⁻¹' {y} ∩ (U : Set M) =
      (Subtype.val : U → M) '' ((f ∘ Subtype.val) ⁻¹' {y}) := by
    rw [preimage_comp, image_preimage_eq_inter_range, Subtype.range_val]
  rw [hU, finsum_mem_image Subtype.val_injective.injOn, degreeAtRegularValue_def]
  refine finsum_mem_congr rfl fun x _ ↦ ?_
  rw [(isLocalDiffeomorph_subtype_val (I := I) (n := 1) x).orientationSign_comp
    one_ne_zero (o.restrict U) o o' f,
    orientationSign_of_isOrientationPreservingAt (o.isOrientationPreservingAt_restrict U x),
    mul_one]

/-- The signed count of a finite fibre is the sum of the signed counts on any disjoint open
partition, with the restricted source orientations. Only pieces that meet the fibre contribute. -/
theorem degreeAtRegularValue_eq_finsum_of_iSup_eq_top
    [IsManifold I 1 M] [IsManifold J 1 N] {ι κ : Type*} [Fintype ι]
    (o : Manifold.Orientation I M ι) (o' : Manifold.Orientation J N ι)
    (U : κ → Opens M) (hdisj : Pairwise (Disjoint on U)) (hU : ⨆ i, U i = ⊤)
    {f : M → N} {y : N} (hfin : (f ⁻¹' {y}).Finite) :
    degreeAtRegularValue o o' f y =
      ∑ᶠ i, degreeAtRegularValue (o.restrict (U i)) o' (f ∘ (Subtype.val : U i → M)) y := by
  have hCover : ⋃ i, f ⁻¹' {y} ∩ (U i : Set M) = f ⁻¹' {y} := by
    rw [← inter_iUnion, ← Opens.coe_iSup, hU, Opens.coe_top, inter_univ]
  have hd : Pairwise fun i j ↦ Disjoint (f ⁻¹' {y} ∩ (U i : Set M))
      (f ⁻¹' {y} ∩ (U j : Set M)) := fun i j hij ↦
    (Opens.coe_disjoint.mpr (hdisj hij)).mono inter_subset_right inter_subset_right
  let K := {i | (f ⁻¹' {y} ∩ (U i : Set M)).Nonempty}
  have hK : K.Finite := ((Set.finite_iUnion_iff hd).1 (by rw [hCover]; exact hfin)).2
  have hKCover : (⋃ i ∈ K, f ⁻¹' {y} ∩ (U i : Set M)) =
      ⋃ i, f ⁻¹' {y} ∩ (U i : Set M) := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨i, _, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i, ⟨x, hx⟩, hx⟩⟩
  have hzero (i : κ) (hi : i ∉ K) :
      degreeAtRegularValue (o.restrict (U i)) o' (f ∘ (Subtype.val : U i → M)) y = 0 := by
    apply degreeAtRegularValue_of_notMem_range
    rintro ⟨x, hx⟩
    exact hi ⟨x, mem_preimage.mpr (mem_singleton_iff.mpr hx), x.property⟩
  calc
    degreeAtRegularValue o o' f y =
        ∑ᶠ x ∈ ⋃ i ∈ K, f ⁻¹' {y} ∩ (U i : Set M), orientationSign o o' f x := by
      rw [hKCover, hCover, degreeAtRegularValue_def]
    _ = ∑ᶠ i ∈ K, ∑ᶠ x ∈ f ⁻¹' {y} ∩ (U i : Set M), orientationSign o o' f x :=
      finsum_mem_biUnion (fun _ _ _ _ hij ↦ hd hij) hK
        (fun _ _ ↦ hfin.subset inter_subset_left)
    _ = ∑ᶠ i ∈ K, degreeAtRegularValue (o.restrict (U i)) o'
        (f ∘ (Subtype.val : U i → M)) y :=
      finsum_mem_congr rfl fun i _ ↦ finsum_orientationSign_inter_eq_degreeAtRegularValue_restrict
        o o' (U i) f y
    _ = ∑ᶠ i ∈ univ, degreeAtRegularValue (o.restrict (U i)) o'
        (f ∘ (Subtype.val : U i → M)) y := by
      apply finsum_mem_inter_support_eq'
      intro i hi
      simp only [mem_univ, iff_true]
      by_contra hnot
      exact hi (hzero i hnot)
    _ = _ := finsum_mem_univ _

/-- The degree of a proper smooth map between boundaryless manifolds, with connected target,
is the sum of the degrees on the connected components of the source, with their restricted
orientations. -/
theorem degree_eq_finsum_connectedComponents
    [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N] [SigmaCompactSpace N]
    [ConnectedSpace N] {k : ℕ}
    (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation J N (Fin k))
    {f : M → N} (hf : ContMDiff I J ∞ f) (hfp : IsProperMap f) :
    let := I.locallyPathConnectedSpace_of_chartedSpace M
    degree o o' f = ∑ᶠ C : ConnectedComponents M,
      degree (o.restrict C.opens) o' (f ∘ (Subtype.val : C.opens → M)) := by
  let := I.locallyPathConnectedSpace_of_chartedSpace M
  let : SigmaCompactSpace M := hfp.sigmaCompactSpace
  have hdim := o.card_eq.symm.trans o'.card_eq
  obtain ⟨y, hy⟩ := (dense_isRegularValue hdim (hf.mdifferentiable (by simp))).nonempty
  rw [degree_eq_degreeAtRegularValue o o' hf hfp hy]
  refine (degreeAtRegularValue_eq_finsum_of_iSup_eq_top o o' _
    ConnectedComponents.pairwise_disjoint_opens ConnectedComponents.iSup_opens
    (hy.finite_preimage_of_isProperMap hdim hfp)).trans ?_
  apply finsum_congr
  intro C
  have hlocal : IsLocalDiffeomorph I I ∞ (Subtype.val : C.opens → M) :=
    isLocalDiffeomorph_subtype_val
  have hsmooth := hf.comp hlocal.contMDiff
  exact (degree_eq_degreeAtRegularValue (o.restrict C.opens) o' hsmooth
    (hfp.restrict (ConnectedComponents.isClopen_opens C).isClosed)
    (hlocal.isRegularValue_comp (by simp) hy)).symm

end TauCeti
