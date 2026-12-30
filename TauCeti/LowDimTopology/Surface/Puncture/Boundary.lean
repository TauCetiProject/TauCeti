/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Surface.Puncture.Permutation
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.PunctureFixing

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
def orientationPreservingBoundaryMappingClasses :
    Subgroup (AmbientMappingClassGroupFixing S.boundaryInCompl) :=
  S.orientationPreservingCarrierMappingClasses.comap
    (AmbientMappingClassGroupFixing.toAmbientMappingClassGroup _)

/-- A boundary-relative punctured class is oriented exactly when the ambient class of the
same representative is oriented. -/
theorem mk_mem_orientationPreservingBoundaryMappingClasses_iff
    (f : fixingSubgroup
      (((S.punctures : Set X)ᶜ : Set X) ≃ₜ ((S.punctures : Set X)ᶜ : Set X)) S.boundaryInCompl) :
    QuotientGroup.mk f ∈ S.orientationPreservingBoundaryMappingClasses ↔
      (QuotientGroup.mk f.val : AmbientMappingClassGroup S.carrier) ∈
        S.orientationPreservingCarrierMappingClasses := by
  exact Iff.trans Subgroup.mem_comap
    ((congrArg (· ∈ S.orientationPreservingCarrierMappingClasses)
      (AmbientMappingClassGroupFixing.toAmbientMappingClassGroup_mk f)).to_iff)

/-- On the compact marked surface, fixing the boundary of the punctured carrier means
fixing the entire compact boundary pointwise. -/
theorem mem_markedHomeomorphFixingSubgroup_boundary_iff
    (e : homeomorphPreservingSet (S.punctures : Set X)) :
    e ∈ markedHomeomorphFixingSubgroup (S.punctures : Set X) S.boundaryInCompl ↔
      EqOn e.val id ((𝓡∂ 2).boundary X) := by
  have hImage : Subtype.val '' S.boundaryInCompl = (𝓡∂ 2).boundary X := by
    exact S.boundaryInCompl_eq ▸ S.image_boundary_carrier
  rw [mem_markedHomeomorphFixingSubgroup_iff, hImage]

/-- Boundary-relative ambient mapping classes of the compact marked surface preserving its
orientation. -/
def orientationPreservingMarkedBoundaryMappingClasses :
    Subgroup (MarkedAmbientMappingClassGroupFixing (S.punctures : Set X)
      S.boundaryInCompl) :=
  have := S.compactSpace
  S.orientationPreservingBoundaryMappingClasses.comap
    (restrictComplMappingClassFixingEquiv S.punctures.finite_toSet S.hasConnectedPunctureBasis
      S.boundaryInCompl).toMonoidHom

/-- On the marked compact surface the orientation condition is read on the whole interior,
including the marks. -/
theorem mk_mem_orientationPreservingMarkedBoundaryMappingClasses_iff
    (e : markedHomeomorphFixingSubgroup (S.punctures : Set X) S.boundaryInCompl) :
    QuotientGroup.mk e ∈ S.orientationPreservingMarkedBoundaryMappingClasses ↔
      S.orientation.comap (e.val.val.restrictInterior (𝓡∂ 2)).isOpenEmbedding =
        S.orientation := by
  have := S.compactSpace
  rw [orientationPreservingMarkedBoundaryMappingClasses, Subgroup.mem_comap,
    MulEquiv.coe_toMonoidHom, restrictComplMappingClassFixingEquiv_mk,
    S.mk_mem_orientationPreservingBoundaryMappingClasses_iff, restrictComplHomeomorphFixing_val,
    ← S.restrictCarrier_def]
  exact S.mk_mem_orientationPreservingCarrierMappingClasses_iff (S.restrictCarrier e.val) |>.trans
    (S.carrierOrientation_comap_eq_iff e.val)

/-- Removing the marks identifies the boundary-relative orientation-preserving mapping class
groups of the marked and punctured surfaces. -/
def restrictBoundaryMappingClassEquiv :
    S.orientationPreservingMarkedBoundaryMappingClasses ≃*
      S.orientationPreservingBoundaryMappingClasses := by
  have := S.compactSpace
  let e := restrictComplMappingClassFixingEquiv S.punctures.finite_toSet S.hasConnectedPunctureBasis
    S.boundaryInCompl
  exact (e.subgroupMap S.orientationPreservingMarkedBoundaryMappingClasses).trans
    (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self_of_surjective e.surjective _))

/-- The oriented equivalence sends a marked representative to its restriction. -/
@[simp]
theorem restrictBoundaryMappingClassEquiv_mk
    (e : markedHomeomorphFixingSubgroup (S.punctures : Set X) S.boundaryInCompl)
    (he : QuotientGroup.mk e ∈ S.orientationPreservingMarkedBoundaryMappingClasses) :
    (S.restrictBoundaryMappingClassEquiv ⟨QuotientGroup.mk e, he⟩ :
      AmbientMappingClassGroupFixing S.boundaryInCompl) =
      QuotientGroup.mk (restrictComplHomeomorphFixing (S.punctures : Set X) _ e) := by
  have := S.compactSpace
  exact restrictComplMappingClassFixingEquiv_mk
    S.punctures.finite_toSet S.hasConnectedPunctureBasis e

/-- The permutation of the punctures by a boundary-relative class. -/
def boundaryPuncturePerm :
    S.orientationPreservingBoundaryMappingClasses →* Equiv.Perm S.punctures :=
  have := S.compactSpace
  ((punctureMappingClassPerm S.punctures.finite_toSet S.hasConnectedPunctureBasis).comp
    (AmbientMappingClassGroupFixing.toAmbientMappingClassGroup S.boundaryInCompl)).domRestrict
      S.orientationPreservingBoundaryMappingClasses

/-- The boundary-relative puncture action is the ambient action of the same class. -/
@[simp]
theorem boundaryPuncturePerm_apply (a : S.orientationPreservingBoundaryMappingClasses) :
    letI := S.compactSpace
    S.boundaryPuncturePerm a =
      punctureMappingClassPerm S.punctures.finite_toSet S.hasConnectedPunctureBasis
        (AmbientMappingClassGroupFixing.toAmbientMappingClassGroup S.boundaryInCompl a.val) :=
  (rfl)

/-- The permutation of the marked points by a boundary-relative class on the compact surface. -/
def markedBoundaryPuncturePerm :
    S.orientationPreservingMarkedBoundaryMappingClasses →* Equiv.Perm S.punctures :=
  S.boundaryPuncturePerm.comp S.restrictBoundaryMappingClassEquiv.toMonoidHom

/-- Restricting to the punctured carrier commutes with the puncture permutation. -/
@[simp high]
theorem boundaryPuncturePerm_restrictBoundaryMappingClassEquiv
    (a : S.orientationPreservingMarkedBoundaryMappingClasses) :
    S.boundaryPuncturePerm (S.restrictBoundaryMappingClassEquiv a) =
      S.markedBoundaryPuncturePerm a :=
  (rfl)

/-- The compact boundary-relative puncture action is the action of the representative on
the marks. -/
@[simp]
theorem markedBoundaryPuncturePerm_mk
    (e : markedHomeomorphFixingSubgroup (S.punctures : Set X) S.boundaryInCompl)
    (he : QuotientGroup.mk e ∈ S.orientationPreservingMarkedBoundaryMappingClasses) :
    S.markedBoundaryPuncturePerm ⟨QuotientGroup.mk e, he⟩ = markedSetPerm _ e.val := by
  have := S.compactSpace
  rw [← S.boundaryPuncturePerm_restrictBoundaryMappingClassEquiv, S.boundaryPuncturePerm_apply,
    restrictBoundaryMappingClassEquiv_mk,
    AmbientMappingClassGroupFixing.toAmbientMappingClassGroup_mk, punctureMappingClassPerm_mk,
    restrictComplHomeomorphFixing_val, puncturePerm_restrictComplHomeomorph]

end TauCeti.PuncturedSurface
