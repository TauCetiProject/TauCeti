/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.AutomorphismGroupSpace.GroupSpace
public import TauCeti.AlgebraicGeometry.Stack.IsomGroupoid
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Isom.Stabilizer

/-!
# The automorphism group space as a stabilizer

Let `X` be a stack in groupoids over schemes whose diagonal is representable by algebraic spaces,
for instance an algebraic stack, and let `x : U ⟶ X` be a morphism from an algebraic space, for
instance a smooth atlas presenting `X`. Its isomorphisms form a groupoid in algebraic spaces
`(U, U ×_X U)` (`StackInGroupoids.Hom.isomGroupoidSpace`). For a point
`p : T ⟶ U` with values in a scheme, for instance in the spectrum of a field, the automorphism group
algebraic space `G_{x p}` of the object `x p` of `X` over `T` is the stabilizer of the groupoid at
`p` (Stacks, Morphisms of Stacks, Lemma 101.5.7). An automorphism `a` of the pullback `f^* (x p)`
along `f : V ⟶ T` corresponds to the arrow of the groupoid from `f^* p` to itself which `a` is.

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids.automorphismGroupSpace.groupSpaceIsoStabilizerAt`:
  the isomorphism of group algebraic spaces over `T` from `G_{x p}` to the stabilizer at `p` of the
  groupoid of isomorphisms of `x`. Its underlying morphism is
  `TauCeti.CategoryTheory.GroupoidObject.isom.autToStabilizer`.

## References

* Stacks Project, Morphisms of Stacks, Lemma 101.5.7
-/

public noncomputable section

open CategoryTheory Opposite Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.automorphismGroupSpace

open _root_.AlgebraicGeometry TauCeti.CategoryTheory

universe u

variable {X : StackInGroupoids.{u}} {U : Sheaf Scheme.fppfTopology.{u} (Type u)}
  (h : IsRepresentableBySpaces (diagonal X)) (hU : Spaces.IsAlgebraicSpace U.obj)
  (x : (ofSheaf U).Hom X) {T : Scheme.{u}} (p : U.obj.obj (op T))

/-- **The automorphism group space of a point is the stabilizer of a presentation** (Stacks,
Morphisms of Stacks, Lemma 101.5.7). For a morphism `x : U ⟶ X` from an algebraic space to a stack
whose diagonal is representable by algebraic spaces and a point `p : T ⟶ U` with values in a scheme,
the automorphism group algebraic space `G_{x p}` over `T` is isomorphic to the stabilizer at `p` of
the groupoid in algebraic spaces `(U, U ×_X U)` of isomorphisms of `x`. An automorphism `a` of
`f^* (x p)`, for `f : V ⟶ T`, corresponds to the arrow from `f^* p` to itself which `a` is. -/
def groupSpaceIsoStabilizerAt :
    (groupSpace (objApp (P := U.obj) x (a := .mk (op T)) p) h).toGrp ≅
      ((Hom.isomGroupoidSpace x hU
        (Hom.isAlgebraicSpace_isomGroupoid_R_of_diagonal h hU x)).stabilizerAt
          (CategoryTheory.yonedaEquiv.symm p)).toGrp :=
  -- The source is the group object `(Over.sigmaGrp T).obj _` of the presheaf of automorphisms
  -- (`toGrp_groupSpace`). The target is
  -- `Grp.mk ((Over.pullback _).obj (Hom.isomGroupoid x).stabilizer)` by definition of
  -- `Groups.Groupoid.stabilizerAt`, since the groupoid object underlying
  -- `Hom.isomGroupoidSpace x _ _` is `Hom.isomGroupoid x`.
  GroupoidObject.isom.automorphismGrpIsoStabilizer.{u + 1} (P := U.obj) x p

/-- The morphism underlying `groupSpaceIsoStabilizerAt` sends a point `(f, a)` of `G_{x p}` to the
arrow from `f^* p` to itself which `a` is: it is `GroupoidObject.isom.autToStabilizer`. -/
@[simp]
lemma groupSpaceIsoStabilizerAt_hom_hom_hom :
    (groupSpaceIsoStabilizerAt h hU x p).hom.hom.hom =
      GroupoidObject.isom.autToStabilizer.{u + 1} (P := U.obj) x p :=
  -- `groupSpaceIsoStabilizerAt` is `automorphismGrpIsoStabilizer x p`, with the source and the
  -- target identified by definition as explained there.
  GroupoidObject.isom.automorphismGrpIsoStabilizer_hom_hom_hom.{u + 1} (P := U.obj) x p

end TauCeti.AlgebraicGeometry.StackInGroupoids.automorphismGroupSpace
