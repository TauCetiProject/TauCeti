/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Surface.Orientation.MappingClass
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.PunctureFixing

import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.LowDimTopology.Surface.Puncture.Permutation

/-!
# Boundary-relative mapping classes of marked and punctured surfaces

Removing finitely many marked interior points identifies the two orientation-preserving
mapping class groups relative to the boundary. On the compact surface the homeomorphisms
preserve the marks and the isotopies fix every mark. On the punctured surface both
homeomorphisms and isotopies fix the boundary pointwise. The identification commutes with the
action on the marked points.

The boundary-relative convention is the one in Farb and Margalit, *A Primer on Mapping
Class Groups*, §2.1.
-/

public noncomputable section

open Set
open scoped Manifold

namespace TauCeti.PuncturedSurface

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (S : PuncturedSurface X)

/-- The boundary as a subset of the complement of the marks. -/
abbrev boundaryInCompl : Set ((S.punctures : Set X)ᶜ : Set X) :=
  Subtype.val ⁻¹' (𝓡∂ 2).boundary X

/-- The preimage of the compact boundary in the complement is the intrinsic boundary
of the punctured carrier. -/
theorem boundaryInCompl_eq :
    S.boundaryInCompl = (𝓡∂ 2).boundary S.carrier :=
  (ModelWithCorners.boundary_open (u := S.carrier) (I := 𝓡∂ 2)).symm

/-- Boundary-relative ambient mapping classes preserving the orientation of the punctured
surface. -/
def orientationPreservingCarrierBoundaryRelMappingClasses :
    Subgroup (AmbientMappingClassGroupFixing S.boundaryInCompl) :=
  S.orientationPreservingCarrierMappingClasses.comap
    (AmbientMappingClassGroupFixing.toAmbientMappingClassGroup _)

/-- A boundary-relative carrier class preserves orientation exactly when its ambient class does. -/
theorem mem_orientationPreservingCarrierBoundaryRelMappingClasses_iff
    (a : AmbientMappingClassGroupFixing S.boundaryInCompl) :
    a ∈ S.orientationPreservingCarrierBoundaryRelMappingClasses ↔
      AmbientMappingClassGroupFixing.toAmbientMappingClassGroup S.boundaryInCompl a ∈
        S.orientationPreservingCarrierMappingClasses :=
  Subgroup.mem_comap

/-- A boundary-relative punctured class is oriented exactly when the ambient class of the
same representative is oriented. -/
theorem mk_mem_orientationPreservingCarrierBoundaryRelMappingClasses_iff
    (f : fixingSubgroup
      (((S.punctures : Set X)ᶜ : Set X) ≃ₜ ((S.punctures : Set X)ᶜ : Set X)) S.boundaryInCompl) :
    QuotientGroup.mk f ∈ S.orientationPreservingCarrierBoundaryRelMappingClasses ↔
      (QuotientGroup.mk f.val : AmbientMappingClassGroup S.carrier) ∈
        S.orientationPreservingCarrierMappingClasses := by
  rw [S.mem_orientationPreservingCarrierBoundaryRelMappingClasses_iff,
    AmbientMappingClassGroupFixing.toAmbientMappingClassGroup_mk]
  -- By coe_carrier, the carrier subtype is definitionally the complement of the punctures.
  exact Iff.rfl

/-- On the compact marked surface, fixing the boundary of the punctured carrier means
fixing the entire compact boundary pointwise. -/
theorem mem_markedHomeomorphFixingSubgroup_boundary_iff
    (e : homeomorphPreservingSet (S.punctures : Set X)) :
    e ∈ markedHomeomorphFixingSubgroup (S.punctures : Set X) S.boundaryInCompl ↔
      EqOn e.val id ((𝓡∂ 2).boundary X) := by
  have hImage : Subtype.val '' S.boundaryInCompl = (𝓡∂ 2).boundary X := by
    -- The image is taken from the carrier subtype (coe_carrier).
    exact S.boundaryInCompl_eq ▸ S.image_boundary_carrier
  rw [mem_markedHomeomorphFixingSubgroup_iff, hImage]

/-- Boundary-relative ambient mapping classes of the compact marked surface preserving its
orientation. -/
def orientationPreservingBoundaryRelMappingClasses :
    Subgroup (MarkedAmbientMappingClassGroupFixing (S.punctures : Set X)
      S.boundaryInCompl) :=
  have := S.compactSpace
  S.orientationPreservingCarrierBoundaryRelMappingClasses.comap
    (restrictComplMappingClassFixingEquiv S.punctures.finite_toSet S.hasConnectedPunctureBasis
      S.boundaryInCompl).toMonoidHom

/-- The restriction preserves orientation exactly when the compact marked class does. -/
@[simp]
theorem restrictComplMappingClassFixingEquiv_mem_orientationPreservingCarrierBoundaryRel_iff
    (a : MarkedAmbientMappingClassGroupFixing (S.punctures : Set X) S.boundaryInCompl) :
    letI := S.compactSpace
    restrictComplMappingClassFixingEquiv S.punctures.finite_toSet S.hasConnectedPunctureBasis
        S.boundaryInCompl a ∈ S.orientationPreservingCarrierBoundaryRelMappingClasses ↔
      a ∈ S.orientationPreservingBoundaryRelMappingClasses :=
  Subgroup.mem_comap.symm

/-- On the marked compact surface the orientation condition is read on the whole interior,
including the marks. -/
theorem mk_mem_orientationPreservingBoundaryRelMappingClasses_iff
    (e : markedHomeomorphFixingSubgroup (S.punctures : Set X) S.boundaryInCompl) :
    QuotientGroup.mk e ∈ S.orientationPreservingBoundaryRelMappingClasses ↔
      S.orientation.comap (e.val.val.restrictInterior (𝓡∂ 2)).isOpenEmbedding =
        S.orientation := by
  have := S.compactSpace
  rw [← S.restrictComplMappingClassFixingEquiv_mem_orientationPreservingCarrierBoundaryRel_iff,
    restrictComplMappingClassFixingEquiv_mk,
    S.mk_mem_orientationPreservingCarrierBoundaryRelMappingClasses_iff,
    restrictComplHomeomorphFixing_val, ← S.restrictCarrier_def]
  -- The restricted representative is on the carrier subtype (coe_carrier).
  exact S.mk_mem_orientationPreservingCarrierMappingClasses_iff (S.restrictCarrier e.val) |>.trans
    (S.carrierOrientation_comap_eq_iff e.val)

/-- Removing the marks identifies the boundary-relative orientation-preserving mapping class
groups of the marked and punctured surfaces. -/
def restrictOrientationPreservingBoundaryRelMappingClassEquiv :
    S.orientationPreservingBoundaryRelMappingClasses ≃*
      S.orientationPreservingCarrierBoundaryRelMappingClasses := by
  have := S.compactSpace
  let e := restrictComplMappingClassFixingEquiv S.punctures.finite_toSet S.hasConnectedPunctureBasis
    S.boundaryInCompl
  exact Subgroup.congrOfMapEq e (_root_.Subgroup.map_comap_eq_self_of_surjective e.surjective _)

/-- On underlying classes, the oriented equivalence is the relative restriction equivalence. -/
theorem coe_restrictOrientationPreservingBoundaryRelMappingClassEquiv_apply
    (a : S.orientationPreservingBoundaryRelMappingClasses) :
    letI := S.compactSpace
    (S.restrictOrientationPreservingBoundaryRelMappingClassEquiv a :
      AmbientMappingClassGroupFixing S.boundaryInCompl) =
      restrictComplMappingClassFixingEquiv S.punctures.finite_toSet S.hasConnectedPunctureBasis
        S.boundaryInCompl a.val := by
  unfold restrictOrientationPreservingBoundaryRelMappingClassEquiv
  exact Subgroup.coe_congrOfMapEq_apply _ _ a

/-- The oriented equivalence sends a marked representative to its restriction. -/
@[simp]
theorem coe_restrictOrientationPreservingBoundaryRelMappingClassEquiv_mk
    (e : markedHomeomorphFixingSubgroup (S.punctures : Set X) S.boundaryInCompl)
    (he : QuotientGroup.mk e ∈ S.orientationPreservingBoundaryRelMappingClasses) :
    (S.restrictOrientationPreservingBoundaryRelMappingClassEquiv ⟨QuotientGroup.mk e, he⟩ :
      AmbientMappingClassGroupFixing S.boundaryInCompl) =
      QuotientGroup.mk (restrictComplHomeomorphFixing (S.punctures : Set X) _ e) := by
  have := S.compactSpace
  rw [coe_restrictOrientationPreservingBoundaryRelMappingClassEquiv_apply,
    restrictComplMappingClassFixingEquiv_mk]

/-- The permutation of the punctures by a boundary-relative class. -/
def orientationPreservingBoundaryRelPuncturePerm :
    S.orientationPreservingCarrierBoundaryRelMappingClasses →* Equiv.Perm S.punctures :=
  S.orientationPreservingPuncturePerm.comp
    ((AmbientMappingClassGroupFixing.toAmbientMappingClassGroup S.boundaryInCompl).subgroupComap
      S.orientationPreservingCarrierMappingClasses)

/-- The boundary-relative puncture action is the ambient action of the same class. -/
@[simp]
theorem orientationPreservingBoundaryRelPuncturePerm_apply
    (a : S.orientationPreservingCarrierBoundaryRelMappingClasses) :
    letI := S.compactSpace
    S.orientationPreservingBoundaryRelPuncturePerm a =
      punctureMappingClassPerm S.punctures.finite_toSet S.hasConnectedPunctureBasis
        (AmbientMappingClassGroupFixing.toAmbientMappingClassGroup S.boundaryInCompl a.val) := by
  unfold orientationPreservingBoundaryRelPuncturePerm
  exact S.orientationPreservingPuncturePerm_apply
    ((AmbientMappingClassGroupFixing.toAmbientMappingClassGroup S.boundaryInCompl).subgroupComap
      S.orientationPreservingCarrierMappingClasses a)

/-- The permutation of the marked points by a boundary-relative class on the compact surface. -/
def orientationPreservingBoundaryRelMarkedPerm :
    S.orientationPreservingBoundaryRelMappingClasses →* Equiv.Perm S.punctures :=
  S.orientationPreservingBoundaryRelPuncturePerm.comp
    S.restrictOrientationPreservingBoundaryRelMappingClassEquiv.toMonoidHom

/-- Restricting to the punctured carrier commutes with the puncture permutation. -/
@[simp high]
theorem orientationPreservingBoundaryRelPuncturePerm_restrict
    (a : S.orientationPreservingBoundaryRelMappingClasses) :
    S.orientationPreservingBoundaryRelPuncturePerm
      (S.restrictOrientationPreservingBoundaryRelMappingClassEquiv a) =
      S.orientationPreservingBoundaryRelMarkedPerm a :=
  (rfl)

/-- The compact boundary-relative puncture action is the action of the representative on
the marks. -/
@[simp]
theorem orientationPreservingBoundaryRelMarkedPerm_mk
    (e : markedHomeomorphFixingSubgroup (S.punctures : Set X) S.boundaryInCompl)
    (he : QuotientGroup.mk e ∈ S.orientationPreservingBoundaryRelMappingClasses) :
    S.orientationPreservingBoundaryRelMarkedPerm ⟨QuotientGroup.mk e, he⟩ =
      markedSetPerm _ e.val := by
  have := S.compactSpace
  rw [← S.orientationPreservingBoundaryRelPuncturePerm_restrict,
    S.orientationPreservingBoundaryRelPuncturePerm_apply,
    coe_restrictOrientationPreservingBoundaryRelMappingClassEquiv_mk,
    AmbientMappingClassGroupFixing.toAmbientMappingClassGroup_mk, punctureMappingClassPerm_mk,
    restrictComplHomeomorphFixing_val, puncturePerm_restrictComplHomeomorph]

end TauCeti.PuncturedSurface
