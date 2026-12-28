/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp

/-!
# Group-valued functors as group objects in type-valued functors

A functor `F : C ⥤ GrpCat` defines a group object in the cartesian monoidal category of functors
`C ⥤ Type`, with the multiplication, unit and inverse of the groups `F(X)`. This file constructs
the group object, functorially in `F`. The universes of `C` and of the groups are independent.

## Main declarations

* `CategoryTheory.Functor.toGrpObject`: the group object of a group-valued functor.
* `CategoryTheory.Functor.toGrpObjectMap`, `CategoryTheory.Functor.toGrpObjectIso`: the
  morphism, or isomorphism, of group objects induced by a natural transformation, or isomorphism.
* `CategoryTheory.Functor.toGrpObjectFunctor`: the functor given by these group objects and
  morphisms. It is fully faithful (`CategoryTheory.Functor.fullyFaithfulToGrpObjectFunctor`).
* `CategoryTheory.Functor.toGrpObjectCompIso`: the group object of `G ⋙ F` is the restriction along
  `G` of the group object of `F`.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj CategoryTheory.MonoidalCategory

namespace CategoryTheory.Functor

universe w v v' u u'

noncomputable section

variable {C : Type u} [Category.{v} C]

/-- Regard a group-valued functor as a group object in type-valued functors. -/
def toGrpObject (F : C ⥤ GrpCat.{w}) : Grp (C ⥤ Type w) where
  X := F ⋙ forget GrpCat.{w}
  grp :=
    { one :=
        { app := fun X => ↾fun _ => (1 : F.obj X)
          naturality := by
            intro X Y f
            ext _
            exact (F.map f).hom.map_one.symm }
      mul :=
        { app := fun X => ↾fun p => p.1 * p.2
          naturality := by
            intro X Y f
            ext p
            -- The functor-category tensor map acts componentwise on the two entries.
            change (F.map f) p.1 * (F.map f) p.2 = (F.map f) (p.1 * p.2)
            exact ((F.map f).hom.map_mul p.1 p.2).symm }
      one_mul := by
        ext X p
        exact one_mul p.2
      mul_one := by
        ext X p
        exact mul_one p.1
      mul_assoc := by
        ext X p
        exact mul_assoc p.1.1 p.1.2 p.2
      inv :=
        { app := fun X => ↾fun x => x⁻¹
          naturality := by
            intro X Y f
            ext x
            -- Naturality is the inverse-preservation law of the component homomorphism.
            change ((F.map f) x)⁻¹ = (F.map f) x⁻¹
            exact ((F.map f).hom.map_inv x).symm }
      left_inv := by
        ext X p
        exact inv_mul_cancel p
      right_inv := by
        ext X p
        exact mul_inv_cancel p }

/-- The multiplication of `toGrpObject F` is, at `X`, that of the group `F.obj X`. -/
theorem toGrpObject_mul_app_apply (F : C ⥤ GrpCat.{w}) (X : C) (x y : F.obj X) :
    (μ[(toGrpObject F).X]).app X (x, y) = x * y :=
  rfl

/-- The unit of `toGrpObject F` is, at `X`, that of the group `F.obj X`. -/
theorem toGrpObject_one_app_apply (F : C ⥤ GrpCat.{w}) (X : C)
    (x : (𝟙_ (C ⥤ Type w)).obj X) : (η[(toGrpObject F).X]).app X x = (1 : F.obj X) :=
  rfl

/-- The inverse of `toGrpObject F` is, at `X`, that of the group `F.obj X`. -/
theorem toGrpObject_inv_app_apply (F : C ⥤ GrpCat.{w}) (X : C) (x : F.obj X) :
    (ι[(toGrpObject F).X]).app X x = x⁻¹ :=
  rfl

/-- A natural transformation of group-valued functors is a morphism of their associated group
objects in type-valued functors. -/
def toGrpObjectMap {F G : C ⥤ GrpCat.{w}} (α : F ⟶ G) :
    toGrpObject F ⟶ toGrpObject G :=
  Grp.homMk'' (Functor.whiskerRight α (forget GrpCat.{w}))
    (one_f := by
      dsimp [toGrpObject]
      ext X p
      -- Evaluating at the tensor unit reduces the group-object law to preservation of `1`.
      change (α.app X) 1 = 1
      exact (α.app X).hom.map_one)
    (mul_f := by
      dsimp [toGrpObject]
      ext X p
      -- The group-object multiplication is pointwise multiplication in every value group.
      change (α.app X) ((p.1 : F.obj X) * (p.2 : F.obj X)) =
        (α.app X) (p.1 : F.obj X) * (α.app X) (p.2 : F.obj X)
      exact (α.app X).hom.map_mul p.1 p.2)

/-- The morphism of group objects associated to `α` is `α` on underlying type-valued functors. -/
@[simp]
theorem toGrpObjectMap_hom_hom {F G : C ⥤ GrpCat.{w}} (α : F ⟶ G) :
    (toGrpObjectMap α).hom.hom = Functor.whiskerRight α (forget GrpCat.{w}) :=
  rfl

/-- Passing to group objects in type-valued functors preserves identities. -/
@[simp]
theorem toGrpObjectMap_id (F : C ⥤ GrpCat.{w}) : toGrpObjectMap (𝟙 F) = 𝟙 (toGrpObject F) := by
  apply Grp.hom_ext
  rw [toGrpObjectMap_hom_hom]
  exact Functor.whiskerRight_id' _

/-- Passing to group objects in type-valued functors preserves composition. -/
@[simp]
theorem toGrpObjectMap_comp {F G K : C ⥤ GrpCat.{w}} (α : F ⟶ G) (β : G ⟶ K) :
    toGrpObjectMap (α ≫ β) = toGrpObjectMap α ≫ toGrpObjectMap β := by
  apply Grp.hom_ext
  rw [Grp.comp_hom_hom, toGrpObjectMap_hom_hom, toGrpObjectMap_hom_hom,
    toGrpObjectMap_hom_hom, Functor.whiskerRight_comp]
  rfl

/-- A natural isomorphism of group-valued functors induces an isomorphism of their associated
group objects in type-valued functors. -/
def toGrpObjectIso {F G : C ⥤ GrpCat.{w}} (e : F ≅ G) :
    toGrpObject F ≅ toGrpObject G where
  hom := toGrpObjectMap e.hom
  inv := toGrpObjectMap e.inv
  hom_inv_id := by
    ext X x
    exact congrArg (fun f ↦ f x) (e.hom_inv_id_app X)
  inv_hom_id := by
    ext X x
    exact congrArg (fun f ↦ f x) (e.inv_hom_id_app X)

/-- The forward map of the group-object isomorphism induced by a natural isomorphism is the
group-object map induced by its forward natural transformation. -/
@[simp]
theorem toGrpObjectIso_hom {F G : C ⥤ GrpCat.{w}} (e : F ≅ G) :
    (toGrpObjectIso e).hom = toGrpObjectMap e.hom := by
  rw [toGrpObjectIso.eq_1]

/-- The inverse map of the group-object isomorphism induced by a natural isomorphism is the
group-object map induced by its inverse natural transformation. -/
@[simp]
theorem toGrpObjectIso_inv {F G : C ⥤ GrpCat.{w}} (e : F ≅ G) :
    (toGrpObjectIso e).inv = toGrpObjectMap e.inv := by
  rw [toGrpObjectIso.eq_1]

/-- The functor sending a group-valued functor to its group object in type-valued functors. -/
@[simps]
def toGrpObjectFunctor : (C ⥤ GrpCat.{w}) ⥤ Grp (C ⥤ Type w) where
  obj := toGrpObject
  map := toGrpObjectMap

/-- Homomorphisms between the group objects of two group-valued functors are the natural
transformations between these functors. -/
def fullyFaithfulToGrpObjectFunctor :
    (toGrpObjectFunctor : (C ⥤ GrpCat.{w}) ⥤ Grp (C ⥤ Type w)).FullyFaithful where
  preimage {F G} ψ :=
    { app X := GrpCat.ofHom (MonoidHom.mk' (fun x : F.obj X ↦ (ψ.hom.hom.app X x : G.obj X))
        -- Evaluate `μ ≫ ψ = (ψ ⊗ₘ ψ) ≫ μ` at `(x, y)`. By definition `ψ ⊗ₘ ψ` acts
        -- componentwise, so the right-hand side is `μ` at `(ψ x, ψ y)`.
        fun x y ↦ (congrArg (ψ.hom.hom.app X) (toGrpObject_mul_app_apply F X x y)).symm.trans <|
          (congr($(IsMonHom.mul_hom (f := ψ.hom.hom)).app X (x, y))).trans
            (toGrpObject_mul_app_apply G X _ _))
      naturality X Y f := by
        ext x
        exact NatTrans.naturality_apply ψ.hom.hom f x }

instance full_toGrpObjectFunctor :
    (toGrpObjectFunctor : (C ⥤ GrpCat.{w}) ⥤ Grp (C ⥤ Type w)).Full :=
  fullyFaithfulToGrpObjectFunctor.full

instance faithful_toGrpObjectFunctor :
    (toGrpObjectFunctor : (C ⥤ GrpCat.{w}) ⥤ Grp (C ⥤ Type w)).Faithful :=
  fullyFaithfulToGrpObjectFunctor.faithful

section Precomposition

variable {D : Type u'} [Category.{v'} D] (G : D ⥤ C) (F : C ⥤ GrpCat.{w})

/-- Passing to group objects in type-valued functors commutes with precomposition with a functor
`G : D ⥤ C`, which preserves finite products of type-valued functors. -/
def toGrpObjectCompIso :
    toGrpObject (G ⋙ F) ≅ ((whiskeringLeft D C (Type w)).obj G).mapGrp.obj (toGrpObject F) :=
  Grp.mkIso (.refl _)

/-- The morphism of type-valued functors underlying `toGrpObjectCompIso G F` is the identity. -/
@[simp]
theorem toGrpObjectCompIso_hom_hom_hom :
    (toGrpObjectCompIso G F).hom.hom.hom = 𝟙 (G ⋙ F ⋙ forget GrpCat.{w}) :=
  rfl

/-- The morphism of type-valued functors underlying the inverse of `toGrpObjectCompIso G F` is the
identity. -/
@[simp]
theorem toGrpObjectCompIso_inv_hom_hom :
    (toGrpObjectCompIso G F).inv.hom.hom = 𝟙 (G ⋙ F ⋙ forget GrpCat.{w}) :=
  rfl

end Precomposition

end

end CategoryTheory.Functor
