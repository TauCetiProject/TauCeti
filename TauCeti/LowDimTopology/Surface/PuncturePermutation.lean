/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Surface.OrientationMappingClass
public import Mathlib.GroupTheory.Index
import TauCeti.GroupTheory.Index.Ker

/-!
# The puncture permutation of an oriented mapping class

The restriction equivalence identifies the orientation-preserving subgroup of
the marked compact surface with the corresponding subgroup of ambient mapping
classes of the punctured carrier. The puncture permutation restricts to this
subgroup, and its kernel consists of the classes with pointwise-fixed punctures
(Farb and Margalit, *A Primer on Mapping Class Groups*, §4.2). Since the punctures form a finite
set, the pure group has finite index, dividing the factorial of the number of punctures.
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
  (punctureMappingClassPerm S.punctures.finite_toSet S.hasConnectedPunctureBasis).domRestrict
    S.orientationPreservingCarrierMappingClasses

/-- The pure group is the kernel of the puncture action on orientation-preserving classes. -/
def pureOrientationPreservingMappingClasses :
    Subgroup S.orientationPreservingCarrierMappingClasses :=
  S.orientationPreservingPuncturePerm.ker

/-- The pure group is the kernel of the puncture action on orientation-preserving classes. -/
theorem pureOrientationPreservingMappingClasses_eq_ker :
    S.pureOrientationPreservingMappingClasses = S.orientationPreservingPuncturePerm.ker :=
  (rfl)

/-- The pure group is normal, as the kernel of the puncture action. -/
instance : S.pureOrientationPreservingMappingClasses.Normal :=
  MonoidHom.normal_ker _

/-- The pure group has index dividing the factorial of the number of punctures. -/
theorem index_pureOrientationPreservingMappingClasses_dvd :
    S.pureOrientationPreservingMappingClasses.index ∣ (Nat.card S.punctures).factorial := by
  rw [pureOrientationPreservingMappingClasses_eq_ker]
  exact S.orientationPreservingPuncturePerm.index_ker_dvd_factorial

/-- The pure group has finite index, as the kernel of an action on finitely many punctures. So
`MulAction.finite_orbit_subgroup_iff_of_finiteIndex` compares finite orbits under the pure and
the orientation-preserving classes. -/
instance : S.pureOrientationPreservingMappingClasses.FiniteIndex :=
  Subgroup.finiteIndex_ker _

/-- A class is pure exactly when it acts trivially on the punctures. -/
@[simp]
theorem mem_pureOrientationPreservingMappingClasses_iff
    (g : S.orientationPreservingCarrierMappingClasses) :
    g ∈ S.pureOrientationPreservingMappingClasses ↔ S.orientationPreservingPuncturePerm g = 1 :=
  MonoidHom.mem_ker

/-- The oriented action is the ambient puncture permutation on the underlying class. -/
@[simp]
theorem orientationPreservingPuncturePerm_apply (g : S.orientationPreservingCarrierMappingClasses) :
    letI := S.compactSpace
    S.orientationPreservingPuncturePerm g =
      punctureMappingClassPerm S.punctures.finite_toSet S.hasConnectedPunctureBasis g.val := by
  unfold orientationPreservingPuncturePerm
  exact MonoidHom.domRestrict_apply _ _ g

/-- The permutation of an orientation-preserving marked mapping class is the permutation
of the marks by its representative. -/
@[simp high]
theorem orientationPreservingPuncturePerm_restrict_mk
    (e : homeomorphPreservingSet (S.punctures : Set X))
    (he : QuotientGroup.mk e ∈ S.orientationPreservingMappingClasses) :
    S.orientationPreservingPuncturePerm
      (S.restrictOrientationPreservingMappingClassEquiv ⟨QuotientGroup.mk e, he⟩) =
      markedSetPerm (S.punctures : Set X) e := by
  have := S.compactSpace
  rw [orientationPreservingPuncturePerm_apply,
    coe_restrictOrientationPreservingMappingClassEquiv_apply, restrictMappingClassEquiv_apply,
    restrictComplAmbientMappingClassEquiv_mk, punctureMappingClassPerm_mk,
    puncturePerm_restrictComplHomeomorph]

/-- A class is pure exactly when its underlying ambient class lies in the puncture kernel. -/
theorem mem_pureOrientationPreservingMappingClasses_iff_val_mem_ker
    (g : S.orientationPreservingCarrierMappingClasses) :
    letI := S.compactSpace
    g ∈ S.pureOrientationPreservingMappingClasses ↔
      g.val ∈
        (punctureMappingClassPerm S.punctures.finite_toSet S.hasConnectedPunctureBasis).ker := by
  rw [mem_pureOrientationPreservingMappingClasses_iff, orientationPreservingPuncturePerm_apply]
  exact MonoidHom.mem_ker.symm

/-- A class is pure exactly when its compact representative fixes every marked point. -/
@[simp high]
theorem restrict_mk_mem_pureOrientationPreservingMappingClasses_iff
    (e : homeomorphPreservingSet (S.punctures : Set X))
    (he : QuotientGroup.mk e ∈ S.orientationPreservingMappingClasses) :
    S.restrictOrientationPreservingMappingClassEquiv ⟨QuotientGroup.mk e, he⟩ ∈
      S.pureOrientationPreservingMappingClasses ↔
      ∀ x ∈ (S.punctures : Set X), e.val x = x := by
  have := S.compactSpace
  rw [mem_pureOrientationPreservingMappingClasses_iff_val_mem_ker,
    coe_restrictOrientationPreservingMappingClassEquiv_apply, restrictMappingClassEquiv_apply]
  exact restrictComplAmbientMappingClassEquiv_mk_mem_ker_iff _ _ e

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
    obtain ⟨e, hrep, hfix⟩ :=
      (mem_punctureMappingClassPerm_ker_iff_exists S.punctures.finite_toSet
        S.hasConnectedPunctureBasis g.val).1
        ((S.mem_pureOrientationPreservingMappingClasses_iff_val_mem_ker g).1 hg)
    have hclass : S.restrictMappingClassEquiv (QuotientGroup.mk e) = g.val :=
      (S.restrictMappingClassEquiv_apply _).trans hrep
    have he : QuotientGroup.mk e ∈ S.orientationPreservingMappingClasses :=
      (S.restrictMappingClassEquiv_mem_orientationPreservingCarrierMappingClasses_iff _).1
        (hclass.symm ▸ g.property)
    refine ⟨e, he, Subtype.ext ?_, hfix⟩
    rw [coe_restrictOrientationPreservingMappingClassEquiv_apply]
    exact hclass
  · rintro ⟨e, he, rfl, hfix⟩
    exact (S.restrict_mk_mem_pureOrientationPreservingMappingClasses_iff e he).2 hfix

end TauCeti.PuncturedSurface
