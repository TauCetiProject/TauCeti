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

/-- The oriented action is the ambient puncture permutation on the underlying class. -/
@[simp]
theorem orientationPreservingPuncturePerm_apply (g : S.orientationPreservingCarrierMappingClasses) :
    letI := S.compactSpace
    S.orientationPreservingPuncturePerm g =
      punctureMappingClassPerm S.punctures.finite_toSet S.hasConnectedPunctureBasis g.val := by
  unfold orientationPreservingPuncturePerm
  rfl

/-- On a carrier homeomorphism the oriented action is the permutation of its punctures. -/
theorem orientationPreservingPuncturePerm_mk (f : S.carrier ≃ₜ S.carrier)
    (hf : QuotientGroup.mk f ∈ S.orientationPreservingCarrierMappingClasses) :
    letI := S.compactSpace
    S.orientationPreservingPuncturePerm ⟨QuotientGroup.mk f, hf⟩ =
      puncturePerm S.punctures.finite_toSet S.hasConnectedPunctureBasis f := by
  have := S.compactSpace
  exact (S.orientationPreservingPuncturePerm_apply ⟨QuotientGroup.mk f, hf⟩).trans
    (punctureMappingClassPerm_mk S.punctures.finite_toSet S.hasConnectedPunctureBasis f)

/-- Pure classes are precisely the classes inducing the identity permutation on punctures. -/
theorem mem_pureOrientationPreservingMappingClasses_iff
    (g : S.orientationPreservingCarrierMappingClasses) :
    g ∈ S.pureOrientationPreservingMappingClasses ↔ S.orientationPreservingPuncturePerm g = 1 :=
  MonoidHom.mem_ker

/-- The permutation of an orientation-preserving marked mapping class is the permutation
of the marks by its representative. -/
theorem orientationPreservingPuncturePerm_restrict_mk
    (e : homeomorphPreservingSet (S.punctures : Set X))
    (he : QuotientGroup.mk e ∈ S.orientationPreservingMappingClasses) :
    S.orientationPreservingPuncturePerm
      (S.restrictOrientationPreservingMappingClassEquiv ⟨QuotientGroup.mk e, he⟩) =
      markedSetPerm (S.punctures : Set X) e := by
  have := S.compactSpace
  rw [orientationPreservingPuncturePerm_apply,
    coe_restrictOrientationPreservingMappingClassEquiv_apply]
  exact punctureMappingClassPerm_restrictComplAmbientMappingClassEquiv_mk
    S.punctures.finite_toSet S.hasConnectedPunctureBasis e

/-- A class is pure exactly when its compact representative fixes every marked point. -/
theorem restrict_mk_mem_pureOrientationPreservingMappingClasses_iff
    (e : homeomorphPreservingSet (S.punctures : Set X))
    (he : QuotientGroup.mk e ∈ S.orientationPreservingMappingClasses) :
    S.restrictOrientationPreservingMappingClassEquiv ⟨QuotientGroup.mk e, he⟩ ∈
      S.pureOrientationPreservingMappingClasses ↔
      ∀ x ∈ (S.punctures : Set X), e.val x = x := by
  have := S.compactSpace
  rw [mem_pureOrientationPreservingMappingClasses_iff, orientationPreservingPuncturePerm_apply,
    coe_restrictOrientationPreservingMappingClassEquiv_apply]
  exact MonoidHom.mem_ker.symm.trans (restrictComplAmbientMappingClassEquiv_mk_mem_ker_iff
    S.punctures.finite_toSet S.hasConnectedPunctureBasis e)

/-- A pure orientation-preserving carrier class is represented by a marked homeomorphism
fixing each puncture, and every such representative gives a pure class. -/
theorem mem_pureOrientationPreservingMappingClasses_iff_exists
    (g : S.orientationPreservingCarrierMappingClasses) :
    g ∈ S.pureOrientationPreservingMappingClasses ↔
      ∃ (e : homeomorphPreservingSet (S.punctures : Set X))
        (he : QuotientGroup.mk e ∈ S.orientationPreservingMappingClasses),
        S.restrictOrientationPreservingMappingClassEquiv ⟨QuotientGroup.mk e, he⟩ = g ∧
        ∀ x ∈ (S.punctures : Set X), e.val x = x := by
  have := S.compactSpace
  constructor
  · intro hg
    have hg' : g.val ∈ (punctureMappingClassPerm S.punctures.finite_toSet
        S.hasConnectedPunctureBasis).ker :=
      MonoidHom.mem_ker.2 ((S.orientationPreservingPuncturePerm_apply g).symm.trans
        ((S.mem_pureOrientationPreservingMappingClasses_iff g).1 hg))
    obtain ⟨e, hrep, hfix⟩ :=
      (mem_punctureMappingClassPerm_ker_iff_exists
        S.punctures.finite_toSet S.hasConnectedPunctureBasis g.val).1 hg'
    have hclass : S.restrictMappingClassEquiv (QuotientGroup.mk e) = g.val := hrep
    have he : QuotientGroup.mk e ∈ S.orientationPreservingMappingClasses :=
      (S.restrictMappingClassEquiv_mem_orientationPreservingCarrierMappingClasses_iff _).1
        (hclass.symm ▸ g.property)
    refine ⟨e, he, Subtype.ext ?_, hfix⟩
    rw [coe_restrictOrientationPreservingMappingClassEquiv_apply]
    exact hclass
  · rintro ⟨e, he, rfl, hfix⟩
    exact (S.restrict_mk_mem_pureOrientationPreservingMappingClasses_iff e he).2 hfix

end TauCeti.PuncturedSurface
