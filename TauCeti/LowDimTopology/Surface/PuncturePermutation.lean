/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Surface.OrientationMappingClass

/-!
# The puncture permutation of an oriented mapping class

The restriction equivalence identifies the orientation-preserving subgroup of
the marked compact surface with the corresponding subgroup of ambient mapping
classes of the punctured carrier. The puncture permutation restricts to this
subgroup, and its kernel consists of the classes with pointwise-fixed punctures
(Farb and Margalit, *A Primer on Mapping Class Groups*, §4.2).
-/

public noncomputable section

open Set
open scoped Manifold

namespace TauCeti.PuncturedSurface

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (S : PuncturedSurface X)

/-- Restriction identifies marked compact-surface and punctured-surface ambient mapping classes. -/
def restrictMappingClassEquiv :
    (homeomorphPreservingSet (S.punctures : Set X) ⧸
      ambientIsotopicToIdRelSubgroup (S.punctures : Set X)) ≃*
      AmbientMappingClassGroup S.carrier :=
  have := S.compactSpace
  restrictComplAmbientMappingClassEquiv S.punctures.finite_toSet S.hasConnectedPunctureBasis

private theorem restrictCarrier_eq_restrictComplHomeomorph
    (e : homeomorphPreservingSet (S.punctures : Set X)) :
    S.restrictCarrier e = restrictComplHomeomorph (S.punctures : Set X) e := by
  ext y
  exact (S.coe_restrictCarrier_apply e y).trans (coe_restrictComplHomeomorph_apply e y).symm

@[simp]
theorem restrictMappingClassEquiv_mk (e : homeomorphPreservingSet (S.punctures : Set X)) :
    S.restrictMappingClassEquiv (QuotientGroup.mk e) = QuotientGroup.mk (S.restrictCarrier e) := by
  have := S.compactSpace
  unfold restrictMappingClassEquiv
  rw [S.restrictCarrier_eq_restrictComplHomeomorph e]
  exact restrictComplAmbientMappingClassEquiv_mk
    S.punctures.finite_toSet S.hasConnectedPunctureBasis e

/-- Orientation-preserving ambient mapping classes on the punctured carrier. -/
def orientationPreservingCarrierMappingClasses : Subgroup (AmbientMappingClassGroup S.carrier) :=
  S.orientationPreservingMappingClasses.map S.restrictMappingClassEquiv.toMonoidHom

/-- The orientation-preserving marked-to-punctured mapping-class equivalence. -/
def restrictOrientationPreservingMappingClassEquiv :
    S.orientationPreservingMappingClasses ≃* S.orientationPreservingCarrierMappingClasses :=
  S.restrictMappingClassEquiv.subgroupMap S.orientationPreservingMappingClasses

/-- Orientation preservation can be read directly from the action on the punctured interior. -/
theorem mk_mem_orientationPreservingCarrierMappingClasses_iff
    (f : S.carrier ≃ₜ S.carrier) :
    QuotientGroup.mk f ∈ S.orientationPreservingCarrierMappingClasses ↔
      S.carrierOrientation.comap (f.restrictInterior (𝓡∂ 2)).isOpenEmbedding =
        S.carrierOrientation := by
  have := S.compactSpace
  let e :=
    (restrictComplHomeomorphEquiv S.punctures.finite_toSet S.hasConnectedPunctureBasis).symm f
  have he' : restrictComplHomeomorph (S.punctures : Set X) e = f := by
    rw [← restrictComplHomeomorphEquiv_apply S.punctures.finite_toSet S.hasConnectedPunctureBasis]
    exact MulEquiv.apply_symm_apply _ f
  have he : S.restrictCarrier e = f :=
    (S.restrictCarrier_eq_restrictComplHomeomorph e).trans he'
  rw [← he, ← S.restrictMappingClassEquiv_mk e]
  refine Iff.trans ?_ (S.mk_mem_orientationPreservingMappingClasses_iff_carrier e)
  constructor
  · rintro ⟨g, hg, hgf⟩
    exact S.restrictMappingClassEquiv.injective hgf ▸ hg
  · intro h
    exact ⟨QuotientGroup.mk e, h, rfl⟩

/-- The orientation-preserving mapping class acts on the finite set of punctures by extending
a representative to the compact surface. -/
def orientationPreservingPuncturePerm :
    S.orientationPreservingCarrierMappingClasses →* Equiv.Perm S.punctures :=
  have := S.compactSpace
  (punctureMappingClassPerm S.punctures.finite_toSet S.hasConnectedPunctureBasis).comp
    S.orientationPreservingCarrierMappingClasses.subtype

/-- The pure group is the kernel of the puncture action on orientation-preserving classes. -/
def pureOrientationPreservingMappingClasses :
    Subgroup S.orientationPreservingCarrierMappingClasses :=
  S.orientationPreservingPuncturePerm.ker

/-- The permutation of an orientation-preserving marked mapping class is the permutation
of the marks by its representative. -/
@[simp]
theorem orientationPreservingPuncturePerm_restrict_mk
    (e : homeomorphPreservingSet (S.punctures : Set X))
    (he : QuotientGroup.mk e ∈ S.orientationPreservingMappingClasses) :
    S.orientationPreservingPuncturePerm
      (S.restrictOrientationPreservingMappingClassEquiv ⟨QuotientGroup.mk e, he⟩) =
      markedSetPerm (S.punctures : Set X) e := by
  have := S.compactSpace
  change punctureMappingClassPerm S.punctures.finite_toSet S.hasConnectedPunctureBasis
    (S.restrictMappingClassEquiv (QuotientGroup.mk e)) = _
  rw [restrictMappingClassEquiv_mk, S.restrictCarrier_eq_restrictComplHomeomorph e]
  change punctureMappingClassPerm S.punctures.finite_toSet S.hasConnectedPunctureBasis
    (QuotientGroup.mk (restrictComplHomeomorph (S.punctures : Set X) e)) = _
  rw [punctureMappingClassPerm_mk, puncturePerm_restrictComplHomeomorph]

/-- A class is pure exactly when its compact representative fixes every marked point. -/
theorem restrict_mk_mem_pureOrientationPreservingMappingClasses_iff
    (e : homeomorphPreservingSet (S.punctures : Set X))
    (he : QuotientGroup.mk e ∈ S.orientationPreservingMappingClasses) :
    S.restrictOrientationPreservingMappingClassEquiv ⟨QuotientGroup.mk e, he⟩ ∈
      S.pureOrientationPreservingMappingClasses ↔
      ∀ x ∈ (S.punctures : Set X), e.val x = x := by
  rw [pureOrientationPreservingMappingClasses, MonoidHom.mem_ker,
    orientationPreservingPuncturePerm_restrict_mk]
  constructor
  · intro h x hx
    have hp := DFunLike.congr_fun h (⟨x, hx⟩ : (S.punctures : Set X))
    exact (coe_markedSetPerm_apply e _).symm.trans (congrArg Subtype.val hp)
  · intro h
    ext x
    exact (coe_markedSetPerm_apply e x).trans (h x x.property)

/-- A pure orientation-preserving carrier class is represented by a marked homeomorphism
fixing each puncture, and every such representative gives a pure class. -/
theorem mem_pureOrientationPreservingMappingClasses_iff_exists
    (g : S.orientationPreservingCarrierMappingClasses) :
    g ∈ S.pureOrientationPreservingMappingClasses ↔
      ∃ (e : homeomorphPreservingSet (S.punctures : Set X))
        (he : QuotientGroup.mk e ∈ S.orientationPreservingMappingClasses),
        S.restrictOrientationPreservingMappingClassEquiv ⟨QuotientGroup.mk e, he⟩ = g ∧
        ∀ x ∈ (S.punctures : Set X), e.val x = x := by
  constructor
  · intro hg
    obtain ⟨a, ha⟩ := S.restrictOrientationPreservingMappingClassEquiv.surjective g
    obtain ⟨e, heq⟩ := QuotientGroup.mk_surjective a.val
    have he : QuotientGroup.mk e ∈ S.orientationPreservingMappingClasses :=
      heq.symm ▸ a.property
    have hrep : S.restrictOrientationPreservingMappingClassEquiv ⟨QuotientGroup.mk e, he⟩ = g :=
      (congrArg S.restrictOrientationPreservingMappingClassEquiv (Subtype.ext heq)).trans ha
    exact ⟨e, he, hrep,
      (S.restrict_mk_mem_pureOrientationPreservingMappingClasses_iff e he).1 (hrep.symm ▸ hg)⟩
  · rintro ⟨e, he, rfl, hfix⟩
    exact (S.restrict_mk_mem_pureOrientationPreservingMappingClasses_iff e he).2 hfix

end TauCeti.PuncturedSurface
