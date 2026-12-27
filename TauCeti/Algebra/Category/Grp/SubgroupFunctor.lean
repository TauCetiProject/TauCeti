/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Subgroup functors of a group-valued functor

Let `F` be a functor to groups and let `S X` be a subgroup of `F.obj X` for every object `X`. If
every map of `F` sends `S X` into `S Y`, the subgroups form a functor to groups, with a natural
inclusion into `F`.

## Main definitions

* `GrpCat.subgroupFunctor`: the functor of a stable family of subgroups.
* `GrpCat.subgroupFunctorIncl`: its natural inclusion into the ambient functor.
-/

public section

open CategoryTheory

universe w

namespace GrpCat

variable {C : Type*} [Category* C] (F : C ⥤ GrpCat.{w}) (S : (X : C) → Subgroup (F.obj X))
  (hS : ∀ {X Y : C} (f : X ⟶ Y), S X ≤ (S Y).comap (F.map f).hom)

/-- The group-valued functor of a family of subgroups `S X` of the values of a functor `F`, stable
under the maps of `F`. A morphism acts by the restriction of the map of `F`. -/
-- The object carrier must unfold when downstream modules evaluate natural transformations.
@[expose] def subgroupFunctor : C ⥤ GrpCat.{w} where
  obj X := of (S X)
  map {X Y} f := ofHom <| ((F.map f).hom.domRestrict (S X)).codRestrict (S Y) fun x ↦
    Subgroup.mem_comap.mp (hS f x.property)
  map_id X := by
    ext x
    simp
  map_comp f g := by
    rw [← ofHom_comp]
    ext x
    simp

/-- The value of the functor at `X` is the subgroup `S X`. -/
@[simp]
theorem subgroupFunctor_obj (X : C) : (subgroupFunctor F S hS).obj X = of (S X) :=
  rfl

/-- A morphism acts by the restriction of the map of `F` to the subgroups. -/
@[simp]
theorem subgroupFunctor_map {X Y : C} (f : X ⟶ Y) :
    (subgroupFunctor F S hS).map f = ofHom
      (((F.map f).hom.domRestrict (S X)).codRestrict (S Y) fun x ↦
        Subgroup.mem_comap.mp (hS f x.property)) :=
  rfl

/-- The inclusion of a stable family of subgroups into the ambient functor is natural. -/
def subgroupFunctorIncl : subgroupFunctor F S hS ⟶ F where
  app X := ofHom (S X).subtype
  naturality X Y f := by
    dsimp only [subgroupFunctor_obj, subgroupFunctor_map]
    ext x
    simp

/-- The component of the inclusion at `X` is the inclusion of the subgroup `S X`. -/
@[simp]
theorem subgroupFunctorIncl_app (X : C) :
    (subgroupFunctorIncl F S hS).app X = ofHom (S X).subtype :=
  (rfl)

end GrpCat
