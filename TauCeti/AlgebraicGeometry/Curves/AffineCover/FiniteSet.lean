/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Mathlib.Topology.Maps.Basic
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.ProjectiveEmbedding
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Restrict
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component

/-!
# Affine neighborhoods of finite subsets of smooth proper curves

A finite subset of a smooth proper curve over a field lies in an affine open inside any given
open neighborhood. Each connected component is a regular proper integral curve and hence
projective. The union of the chosen opens in these finitely many disjoint components is affine.

For a family with closed projection and a map to the curve, suppose the image of the fibre
at a test point is finite. Some open neighborhood of that point has its whole preimage
mapping into one affine open of the curve, inside any prescribed open containing the image
of the fibre.

## References

* The Stacks Project, Lemma 33.43.4 (Tag 0A26) and Section 44.2 (Tag 0B94).
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]

include k in
private theorem exists_isAffineOpen_superset_of_connected [ConnectedSpace X]
    {s : Set X} {W : X.Opens} (hs : s.Finite) (hsW : s ⊆ W) :
    ∃ U : X.Opens, IsAffineOpen U ∧ s ⊆ U ∧ U ≤ W := by
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of k))
  have : IsIntegral X := isIntegral_of_connected_of_isRegularLocalRing_stalk X
  have : X.IsCurveOver k := IsCurveOver.of_smooth k X
  exact X.exists_isAffineOpen_superset_of_isProjectiveOver k hs hsW

include k in
/-- A finite set on a smooth proper curve lies in an affine open inside any open containing it,
including when the curve has several connected components. -/
theorem exists_isAffineOpen_superset_of_smoothOfRelativeDimension_one {s : Set X} {W : X.Opens}
    (hs : s.Finite) (hsW : s ⊆ W) : ∃ U : X.Opens, IsAffineOpen U ∧ s ⊆ U ∧ U ≤ W := by
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let j (C : ConnectedComponents X) := Scheme.Opens.ι C.opens
  have hchoose (C : ConnectedComponents X) :
      ∃ V : (Scheme.Opens.toScheme C.opens).Opens, IsAffineOpen V ∧ j C ⁻¹' s ⊆ V ∧
        V ≤ j C ⁻¹ᵁ W := by
    have : IsProper (Scheme.Opens.toScheme C.opens ↘ Spec (.of k)) := by
      rw [← Scheme.Opens.ι_comp_over]
      infer_instance
    exact exists_isAffineOpen_superset_of_connected (k := k)
      (hs.preimage (j C).isOpenEmbedding.injective.injOn) (Set.preimage_mono hsW)
  choose V hV hsV hVW using hchoose
  let U (C : ConnectedComponents X) := j C ''ᵁ V C
  have hUC (C : ConnectedComponents X) : U C ≤ C.opens :=
    Scheme.Opens.ι_image_le C.opens (V C)
  have hdisj : Pairwise fun C D : ConnectedComponents X ↦ Disjoint (U C) (U D) :=
    fun C D h ↦ (ConnectedComponents.pairwise_disjoint_opens h).mono (hUC C) (hUC D)
  refine ⟨⨆ C, U C, IsAffineOpen.iSup_of_disjoint
    (fun C ↦ (hV C).image_of_isOpenImmersion (j C)) hdisj, ?_, ?_⟩
  · intro x hx
    have hxC : x ∈ ((ConnectedComponents.mk x).opens : Set X) := by
      rw [ConnectedComponents.coe_opens_mk]
      exact mem_connectedComponent
    exact Opens.mem_iSup.mpr ⟨ConnectedComponents.mk x,
      ⟨⟨x, hxC⟩, hsV _ hx, rfl⟩⟩
  · refine iSup_le fun C ↦ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hVW C hy

include k in
/-- For a family with closed projection, if the image of the fibre at a test point is finite,
all points over some open neighborhood of that point map into one affine open of the curve.
The affine open can be chosen inside any prescribed open containing the image of the fibre. -/
theorem exists_isAffineOpen_image_preimage_subset_of_isClosedMap_of_smoothOfRelativeDimension_one
    {T Z : Scheme.{u}}
    (p : Z ⟶ T) (a : Z ⟶ X) (hp : IsClosedMap p) (t : T) {W : X.Opens}
    (ht : (a '' (p ⁻¹' {t})).Finite)
    (hW : a '' (p ⁻¹' {t}) ⊆ W) :
    ∃ (U : X.Opens) (V : T.Opens), IsAffineOpen U ∧ U ≤ W ∧ t ∈ V ∧
      a '' (p ⁻¹' (V : Set T)) ⊆ U := by
  obtain ⟨U, haU, hU, hUW⟩ :=
    exists_isAffineOpen_superset_of_smoothOfRelativeDimension_one (k := k) ht hW
  have h := hp.eventually_nhds_fiber (p := fun z ↦ a z ∈ U) t fun z hz ↦
    (U.isOpen.preimage a.continuous).mem_nhds (hU ⟨z, hz, rfl⟩)
  obtain ⟨V, hV, hVo, htV⟩ := mem_nhds_iff.mp h
  refine ⟨U, ⟨V, hVo⟩, haU, hUW, htV, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hV hz z (Set.mem_preimage.mpr (Set.mem_singleton _))

end AlgebraicGeometry.Scheme
