/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# General linear groups as a functor of semirings

For a finite index type `ι`, entrywise application of a semiring homomorphism gives a group
homomorphism on `GL ι`. This defines `TauCeti.generalLinearGroupFunctor`. The object isomorphisms
`TauCeti.generalLinearGroupFunctorObjIso` identify its values with the usual matrix groups, and
`TauCeti.generalLinearGroupFunctor_map_objIso_hom` describes its maps under these identifications.

The construction uses `Units.map` applied to `RingHom.mapMatrix`, so it works for arbitrary
semirings, including noncommutative and subsingleton ones.
-/

public section

open CategoryTheory Matrix

universe w u

namespace TauCeti

-- The body is exposed so that the groups `(generalLinearGroupFunctor ι).obj R` are seen to be
-- `GL ι R`.
/-- The functor sending a semiring `R` to `GL ι R` and a semiring homomorphism to entrywise
application on invertible matrices. -/
@[expose] def generalLinearGroupFunctor (ι : Type w) [Fintype ι] [DecidableEq ι] :
    SemiRingCat.{u} ⥤ GrpCat.{max w u} where
  obj R := GrpCat.of (GL ι R)
  map f := GrpCat.ofHom (Units.map f.hom.mapMatrix.toMonoidHom)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The value of the general linear group functor is canonically the usual matrix group. -/
def generalLinearGroupFunctorObjIso (ι : Type w) [Fintype ι] [DecidableEq ι]
    (R : SemiRingCat.{u}) :
    (generalLinearGroupFunctor ι).obj R ≅ GrpCat.of (GL ι R) :=
  Iso.refl _

/-- Under the canonical object identifications, the functor acts entrywise. -/
@[simp]
theorem generalLinearGroupFunctor_map_objIso_hom (ι : Type w) [Fintype ι] [DecidableEq ι]
    {R S : SemiRingCat.{u}} (f : R ⟶ S) (x : (generalLinearGroupFunctor ι).obj R) :
    (generalLinearGroupFunctorObjIso ι S).hom ((generalLinearGroupFunctor ι).map f x) =
      Units.map f.hom.mapMatrix.toMonoidHom ((generalLinearGroupFunctorObjIso ι R).hom x) :=
  (rfl)

/-- Mapping an ordinary invertible matrix through the canonical object identifications agrees
with entrywise application. -/
@[simp]
theorem generalLinearGroupFunctor_map_objIso_inv (ι : Type w) [Fintype ι] [DecidableEq ι]
    {R S : SemiRingCat.{u}} (f : R ⟶ S) (y : GL ι R) :
    (generalLinearGroupFunctor ι).map f ((generalLinearGroupFunctorObjIso ι R).inv y) =
      (generalLinearGroupFunctorObjIso ι S).inv (Units.map f.hom.mapMatrix.toMonoidHom y) :=
  (rfl)

end TauCeti
