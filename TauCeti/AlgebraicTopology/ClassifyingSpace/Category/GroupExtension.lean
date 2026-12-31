/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Comma
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Localization
public import TauCeti.CategoryTheory.FiberedCategory.GroupExtension
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.HomotopyGroup
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.PiZero
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.TheoremB
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.CategoryTheory.FiberedCategory.Isofibration.Examples

/-!
# The classifying spaces of a group extension form a homotopy fibre sequence

The classifying space `BG` of a group `G` is here the classifying space of the category
`SingleObj G` with one object, and a homomorphism `φ : E →* G` induces the map `Bφ : BE → BG` of the
functor `φ.toFunctor`. The groups may lie in different universes.

Let `1 → N → E → G → 1` be a group extension. The functor `SingleObj E ⥤ SingleObj G` is an
isofibration between groupoids, because `E → G` is surjective, and its strict fibre is equivalent to
`SingleObj N`. So Quillen's Theorem B for prefibred functors shows that `BN → BE → BG` is a homotopy
fibre sequence: the map from `BN` to the homotopy fibre of `BE → BG`, given by the inclusion and
constant paths, is a weak homotopy equivalence. On fundamental groups the sequence is `N → E → G`.

For a homomorphism `φ : E →* G` which need not be surjective, the homotopy fibre of `Bφ` has one
path component for each left coset of the image of `φ`. So it is path-connected exactly when `φ` is
surjective, and surjectivity cannot be dropped above.

## Main definitions

* `GroupExtension.toHomotopyFiber S`: the map from `BN` to the homotopy fibre of `BE → BG`.
* `GroupExtension.homotopyFiberMulEquiv S`: the isomorphism from `N` to the fundamental group of the
  homotopy fibre of `BE → BG`.
* `MonoidHom.quotientRangeEquivZerothHomotopy φ`: the bijection from `G ⧸ φ.range` to the path
  components of the homotopy fibre of `Bφ`.

## Main results

* `GroupExtension.isWeakHomotopyEquivalence_toHomotopyFiber`: **the classifying spaces of a group
  extension form a homotopy fibre sequence.**
* `GroupExtension.mapOfEq_proj_homotopyFiberMulEquiv`: on fundamental groups, the projection of the
  homotopy fibre to `BE` is the inclusion `N → E`. The map `BE → BG` is `E → G` on fundamental
  groups by `TauCeti.CategoryTheory.classifyingSpace.mapOfEq_singleObjMulEquiv`.
* `MonoidHom.pathConnectedSpace_homotopyFiber_iff`: the homotopy fibre of `Bφ` is path-connected
  exactly when `φ` is surjective.

## References

* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, Corollary 3.8.1.
* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1.
-/

public section

open CategoryTheory TauCeti TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace

universe u₁ u₂ u₃

namespace MonoidHom

variable {E : Type u₂} {G : Type u₃} [Group E] [Group G] (φ : E →* G)

/-- **The homotopy fibre of `Bφ` has one path component for each left coset of the image of `φ`.**
The coset of `g` corresponds to the component of the vertex of `BE` with the edge path of `g`. -/
noncomputable def quotientRangeEquivZerothHomotopy :
    G ⧸ φ.range ≃
      ZerothHomotopy (MappingPathFiber (mapOfFunctor φ.toFunctor) (vertex (SingleObj.star G))) :=
  (Quotient.congr (singleObjMulEquiv G).toEquiv fun g g' ↦ by
    simp [QuotientGroup.leftRel_apply, ← map_inv, ← map_mul,
      (singleObjMulEquiv E).surjective.exists]).trans
    (MappingPathFiber.quotientRangeEquivZerothHomotopy _
      (mapOfFunctor_vertex φ.toFunctor (SingleObj.star E)))

/-- The coset of `g` corresponds to the path component of the vertex of `BE` with the edge path of
`g`. -/
@[simp]
theorem quotientRangeEquivZerothHomotopy_mk (g : G) :
    φ.quotientRangeEquivZerothHomotopy g =
      ⟦⟨(vertex (SingleObj.star E), ((edge (X := SingleObj.star G) (Y := SingleObj.star G) g).cast
          (mapOfFunctor_vertex φ.toFunctor (SingleObj.star E)) rfl).toContinuousMap),
        Path.source _, Path.target _⟩⟧ := by
  rw [← MappingPathFiber.quotientRangeEquivZerothHomotopy_mk, ← singleObjMulEquiv_apply,
    quotientRangeEquivZerothHomotopy, Equiv.trans_apply]
  -- By definition, the coset of `g` is `Quotient.mk _ g`.
  exact congrArg _ (Quotient.congr_mk _ _ g)

/-- The homotopy fibre of `Bφ` is path-connected exactly when `φ` is surjective. -/
theorem pathConnectedSpace_homotopyFiber_iff :
    PathConnectedSpace
        (MappingPathFiber (mapOfFunctor φ.toFunctor) (vertex (SingleObj.star G))) ↔
      Function.Surjective φ := by
  have h : ⇑(FundamentalGroup.mapOfEq (mapOfFunctor φ.toFunctor)
      (mapOfFunctor_vertex φ.toFunctor (SingleObj.star E))) ∘ singleObjMulEquiv E =
      singleObjMulEquiv G ∘ φ := funext (mapOfEq_singleObjMulEquiv φ)
  refine (MappingPathFiber.pathConnectedSpace_iff_surjective_mapOfEq
    (mapOfFunctor_vertex φ.toFunctor (SingleObj.star E))).trans ?_
  rw [← (singleObjMulEquiv E).surjective.of_comp_iff, h, EquivLike.comp_surjective]

end MonoidHom

namespace GroupExtension

variable {N : Type u₁} {E : Type u₂} {G : Type u₃} [Group N] [Group E] [Group G]
  (S : GroupExtension N E G)

/-- For a group extension `1 → N → E → G → 1`, the map from `BN` to the homotopy fibre of `BE → BG`
given by the map `BN → BE` and constant paths. -/
noncomputable def toHomotopyFiber :
    C(classifyingSpace (SingleObj N),
      MappingPathFiber (mapOfFunctor S.rightHom.toFunctor) (vertex (SingleObj.star G))) :=
  classifyingSpace.toHomotopyFiber _ _ S.inl_toFunctor_comp_rightHom_toFunctor

/-- The points of the homotopy fibre of `BE → BG` given by `S.toHomotopyFiber`. -/
@[simp]
theorem toHomotopyFiber_val (p : classifyingSpace (SingleObj N)) :
    (S.toHomotopyFiber p).val =
      (mapOfFunctor S.inl.toFunctor p, ContinuousMap.const _ (vertex (SingleObj.star G))) := by
  simp [toHomotopyFiber]

/-- The map `S.toHomotopyFiber` is a lift of the map `BN → BE`. -/
@[simp]
theorem proj_comp_toHomotopyFiber :
    (MappingPathFiber.proj _ _).comp S.toHomotopyFiber = mapOfFunctor S.inl.toFunctor := by
  simp [toHomotopyFiber]

/-- **The classifying spaces of a group extension form a homotopy fibre sequence.** For a group
extension `1 → N → E → G → 1`, the map from `BN` to the homotopy fibre of `BE → BG` is a weak
homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_toHomotopyFiber :
    S.toHomotopyFiber.IsWeakHomotopyEquivalence := by
  have := MonoidHom.isIsofibration_toFunctor S.rightHom_surjective
  rw [toHomotopyFiber, isWeakHomotopyEquivalence_toHomotopyFiber_iff]
  exact isWeakHomotopyEquivalence_mapOfFunctor _

/-- For a group extension `1 → N → E → G → 1`, the fundamental group of the homotopy fibre of
`BE → BG` is `N`. -/
noncomputable def homotopyFiberMulEquiv :
    N ≃* FundamentalGroup (MappingPathFiber (mapOfFunctor S.rightHom.toFunctor)
      (vertex (SingleObj.star G))) (S.toHomotopyFiber (vertex (SingleObj.star N))) :=
  (singleObjMulEquiv N).trans
    (.ofBijective _ (S.isWeakHomotopyEquivalence_toHomotopyFiber.mapOfEq_bijective rfl))

/-- The isomorphism `S.homotopyFiberMulEquiv` is `N ≃* π₁(BN)` followed by the map induced by
`S.toHomotopyFiber`. -/
theorem homotopyFiberMulEquiv_apply (n : N) :
    S.homotopyFiberMulEquiv n =
      FundamentalGroup.mapOfEq S.toHomotopyFiber rfl (singleObjMulEquiv N n) :=
  (rfl)

/-- On fundamental groups, the projection of the homotopy fibre of `BE → BG` to `BE` is the
inclusion `N → E` of the group extension. -/
@[simp]
theorem mapOfEq_proj_homotopyFiberMulEquiv (n : N) :
    FundamentalGroup.mapOfEq (y := vertex (SingleObj.star E)) (MappingPathFiber.proj _ _)
        ((ContinuousMap.congr_fun S.proj_comp_toHomotopyFiber _).trans (mapOfFunctor_vertex _ _))
        (S.homotopyFiberMulEquiv n) =
      singleObjMulEquiv E (S.inl n) := by
  rw [homotopyFiberMulEquiv_apply]
  exact (FundamentalGroup.mapOfEq_mapOfEq_eq_mapOfEq S.proj_comp_toHomotopyFiber _ _
    (mapOfFunctor_vertex _ _) _).trans (mapOfEq_singleObjMulEquiv S.inl n)

end GroupExtension
