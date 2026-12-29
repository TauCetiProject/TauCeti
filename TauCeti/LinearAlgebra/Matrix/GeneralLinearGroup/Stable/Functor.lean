/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Ring.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable

/-!
# Stable general linear groups and algebraic `K₁` as functors of rings

The stable general linear group `GL_∞(R)`, its elementary subgroup `E_∞(R)` and algebraic
`K₁(R)` are functorial in the ring `R`, which may be noncommutative or zero. This file bundles
them as functors on Mathlib's category `RingCat`, the form in which their compatibility with
colimits of rings is stated.

The bodies of the functors are not exposed. The object isomorphisms identify their values with
the usual groups, and the `map_objIso_hom` and `map_objIso_inv` lemmas describe their maps as the
homomorphisms induced by ring homomorphisms.

The three functors are built on the template of the finite-rank functor
`TauCeti.generalLinearGroupFunctor`, with its unexposed body, object isomorphisms and map formulas.

## Main definitions

* `TauCeti.stableGeneralLinearGroupFunctor`: the functor `R ↦ GL_∞(R)`.
* `TauCeti.stableElementarySubgroupFunctor`: the functor `R ↦ E_∞(R)`.
* `TauCeti.algebraicK1Functor`: the functor `R ↦ K₁(R)`, with values in commutative groups.
* `TauCeti.stableGeneralLinearGroupFunctorCompAbelianizeIso`: `K₁` is the abelianization of
  `GL_∞`, naturally in the ring.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti

/-! ## The stable general linear group -/

/-- The functor sending a ring `R` to its stable general linear group `GL_∞(R)` and a ring
homomorphism to entrywise application on invertible matrices. -/
def stableGeneralLinearGroupFunctor : RingCat.{u} ⥤ GrpCat.{u} where
  obj R := GrpCat.of (StableGeneralLinearGroup R)
  map f := GrpCat.ofHom (StableGeneralLinearGroup.map f.hom)
  map_id _ := by ext : 1; exact StableGeneralLinearGroup.map_id
  map_comp f g := by ext : 1; exact StableGeneralLinearGroup.map_comp f.hom g.hom

/-- The value of the stable general linear group functor at `R` is `GL_∞(R)`. -/
def _root_.RingCat.stableGeneralLinearGroupFunctorObjIso (R : RingCat.{u}) :
    stableGeneralLinearGroupFunctor.obj R ≅ GrpCat.of (StableGeneralLinearGroup R) :=
  Iso.refl _

/-- Under the canonical object identifications, the functor acts by
`TauCeti.StableGeneralLinearGroup.map`. -/
@[simp]
theorem _root_.RingCat.Hom.stableGeneralLinearGroupFunctor_map_objIso_hom
    {R S : RingCat.{u}} (f : R ⟶ S)
    (x : stableGeneralLinearGroupFunctor.obj R) :
    (RingCat.stableGeneralLinearGroupFunctorObjIso S).hom
        (stableGeneralLinearGroupFunctor.map f x) =
      StableGeneralLinearGroup.map f.hom
        ((RingCat.stableGeneralLinearGroupFunctorObjIso R).hom x) :=
  (rfl)

/-- Mapping an element of `GL_∞(R)` through the canonical object identifications agrees with
`TauCeti.StableGeneralLinearGroup.map`. -/
@[simp]
theorem _root_.RingCat.Hom.stableGeneralLinearGroupFunctor_map_objIso_inv
    {R S : RingCat.{u}} (f : R ⟶ S)
    (x : StableGeneralLinearGroup R) :
    stableGeneralLinearGroupFunctor.map f
        ((RingCat.stableGeneralLinearGroupFunctorObjIso R).inv x) =
      (RingCat.stableGeneralLinearGroupFunctorObjIso S).inv
        (StableGeneralLinearGroup.map f.hom x) :=
  (rfl)

/-! ## The stable elementary subgroup -/

/-- The functor sending a ring `R` to its stable elementary subgroup `E_∞(R)` and a ring
homomorphism to entrywise application on elementary matrices. -/
def stableElementarySubgroupFunctor : RingCat.{u} ⥤ GrpCat.{u} where
  obj R := GrpCat.of (StableGeneralLinearGroup.elementarySubgroup R)
  map f := GrpCat.ofHom (StableGeneralLinearGroup.elementarySubgroupMap f.hom)
  map_id _ := by ext : 1; exact StableGeneralLinearGroup.elementarySubgroupMap_id
  map_comp f g := by
    ext : 1; exact StableGeneralLinearGroup.elementarySubgroupMap_comp f.hom g.hom

/-- The value of the stable elementary subgroup functor at `R` is `E_∞(R)`. -/
def _root_.RingCat.stableElementarySubgroupFunctorObjIso (R : RingCat.{u}) :
    stableElementarySubgroupFunctor.obj R ≅
      GrpCat.of (StableGeneralLinearGroup.elementarySubgroup R) :=
  Iso.refl _

/-- Under the canonical object identifications, the functor acts by
`TauCeti.StableGeneralLinearGroup.elementarySubgroupMap`. -/
@[simp]
theorem _root_.RingCat.Hom.stableElementarySubgroupFunctor_map_objIso_hom
    {R S : RingCat.{u}} (f : R ⟶ S)
    (x : stableElementarySubgroupFunctor.obj R) :
    (RingCat.stableElementarySubgroupFunctorObjIso S).hom
        (stableElementarySubgroupFunctor.map f x) =
      StableGeneralLinearGroup.elementarySubgroupMap f.hom
        ((RingCat.stableElementarySubgroupFunctorObjIso R).hom x) :=
  (rfl)

/-- Mapping an element of `E_∞(R)` through the canonical object identifications agrees with
`TauCeti.StableGeneralLinearGroup.elementarySubgroupMap`. -/
@[simp]
theorem _root_.RingCat.Hom.stableElementarySubgroupFunctor_map_objIso_inv
    {R S : RingCat.{u}} (f : R ⟶ S)
    (x : StableGeneralLinearGroup.elementarySubgroup R) :
    stableElementarySubgroupFunctor.map f
        ((RingCat.stableElementarySubgroupFunctorObjIso R).inv x) =
      (RingCat.stableElementarySubgroupFunctorObjIso S).inv
        (StableGeneralLinearGroup.elementarySubgroupMap f.hom x) :=
  (rfl)

/-! ## Algebraic `K₁` -/

/-- The functor sending a ring `R` to algebraic `K₁(R)` and a ring homomorphism to the induced
homomorphism of classes of invertible matrices. -/
def algebraicK1Functor : RingCat.{u} ⥤ CommGrpCat.{u} where
  obj R := CommGrpCat.of (AlgebraicK1 R)
  map f := CommGrpCat.ofHom (AlgebraicK1.map f.hom)
  map_id _ := by ext : 1; exact AlgebraicK1.map_id
  map_comp f g := by ext : 1; exact AlgebraicK1.map_comp f.hom g.hom

/-- The value of the algebraic `K₁` functor at `R` is `K₁(R)`. -/
def _root_.RingCat.algebraicK1FunctorObjIso (R : RingCat.{u}) :
    algebraicK1Functor.obj R ≅ CommGrpCat.of (AlgebraicK1 R) :=
  Iso.refl _

/-- Under the canonical object identifications, the functor acts by `TauCeti.AlgebraicK1.map`. -/
@[simp]
theorem _root_.RingCat.Hom.algebraicK1Functor_map_objIso_hom {R S : RingCat.{u}} (f : R ⟶ S)
    (x : algebraicK1Functor.obj R) :
    (RingCat.algebraicK1FunctorObjIso S).hom (algebraicK1Functor.map f x) =
      AlgebraicK1.map f.hom ((RingCat.algebraicK1FunctorObjIso R).hom x) :=
  (rfl)

/-- Mapping a class in `K₁(R)` through the canonical object identifications agrees with
`TauCeti.AlgebraicK1.map`. -/
@[simp]
theorem _root_.RingCat.Hom.algebraicK1Functor_map_objIso_inv
    {R S : RingCat.{u}} (f : R ⟶ S) (x : AlgebraicK1 R) :
    algebraicK1Functor.map f ((RingCat.algebraicK1FunctorObjIso R).inv x) =
      (RingCat.algebraicK1FunctorObjIso S).inv (AlgebraicK1.map f.hom x) :=
  (rfl)

/-- Algebraic `K₁` is the abelianization of the stable general linear group, naturally in the
ring. -/
def stableGeneralLinearGroupFunctorCompAbelianizeIso :
    stableGeneralLinearGroupFunctor.{u} ⋙ GrpCat.abelianize ≅ algebraicK1Functor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    ext : 1
    exact Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun x ↦
      (AlgebraicK1.map_of f.hom x).symm)

/-- The natural isomorphism from the abelianization of `GL_∞` to `K₁` sends the class of
`x : GL_∞(R)` to its class in `K₁(R)`. -/
@[simp]
theorem _root_.RingCat.stableGeneralLinearGroupFunctorCompAbelianizeIso_hom_app_of (R : RingCat.{u})
    (x : stableGeneralLinearGroupFunctor.obj R) :
    dsimp% (RingCat.algebraicK1FunctorObjIso R).hom
        (stableGeneralLinearGroupFunctorCompAbelianizeIso.hom.app R
          (Group.Abelianization.of x : Group.Abelianization _)) =
      Group.Abelianization.of ((RingCat.stableGeneralLinearGroupFunctorObjIso R).hom x) :=
  (rfl)

end TauCeti
