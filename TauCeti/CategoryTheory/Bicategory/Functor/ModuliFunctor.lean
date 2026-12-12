/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.IsomorphismClasses

/-!
# The functor of fibre isomorphism classes

A category-valued pseudofunctor on a locally discrete bicategory gives a set-valued functor
by taking isomorphism classes in every fibre. The unit and composition comparisons become
equalities on the quotient. A strong transformation induces a natural transformation of these
functors. On the opposite of a site this gives the moduli presheaf.

## Main definitions

* `CategoryTheory.Pseudofunctor.moduliFunctor`: the functor of fibre isomorphism classes.
* `CategoryTheory.Pseudofunctor.moduliLift`: functions on fibre objects that are invariant under
  isomorphism descend to isomorphism classes.
* `CategoryTheory.Pseudofunctor.StrongTrans.moduliFunctorMap`: the induced natural transformation.

## References

* Stacks Project, Tags 04SC and 06QD.
-/

public section

open CategoryTheory Bicategory

universe u v u' v'

namespace CategoryTheory.Pseudofunctor

variable {B₀ : Type u} [Category.{v} B₀]

/-- The functor of isomorphism classes of objects in the fibres of a pseudofunctor. -/
def moduliFunctor (F : LocallyDiscrete B₀ ⥤ᵖ Cat.{v', u'}) : B₀ ⥤ Type u' where
  obj U := isomorphismClasses.obj (F.obj (.mk U))
  map f := isomorphismClasses.map (F.map f.toLoc)
  map_id U := by
    ext x
    induction x using Quotient.inductionOn with
    | _ x => exact Quotient.sound ⟨F.idIso x⟩
  map_comp f g := by
    ext x
    induction x using Quotient.inductionOn with
    | _ x => exact Quotient.sound ⟨F.compIso f g (f ≫ g) rfl x⟩

variable (F : LocallyDiscrete B₀ ⥤ᵖ Cat.{v', u'})

/-- The value of the moduli functor is the quotient of the objects of the fibre. -/
theorem moduliFunctor_obj (U : B₀) :
    F.moduliFunctor.obj U = Quotient (isIsomorphicSetoid (F.obj (.mk U))) :=
  (rfl)

/-- The isomorphism class represented by a fibre object. -/
def moduliClass {U : B₀} (x : F.obj (.mk U)) : F.moduliFunctor.obj U :=
  Quotient.mk _ x

/-- Two objects represent the same class precisely when they are isomorphic in their fibre. -/
theorem moduliClass_eq_iff {U : B₀} {x y : F.obj (.mk U)} :
    F.moduliClass x = F.moduliClass y ↔ Nonempty (x ≅ y) := by
  unfold moduliClass
  exact ⟨Quotient.exact, fun ⟨e⟩ => Quotient.sound ⟨e⟩⟩

/-- Every isomorphism class has a representative in the fibre. -/
theorem moduliClass_surjective (U : B₀) : Function.Surjective (F.moduliClass (U := U)) :=
  Quotient.mk_surjective

/-- A function on the objects of a fibre which takes the same value on isomorphic objects
descends to the isomorphism classes of that fibre. -/
def moduliLift {U : B₀} {A : Sort*} (f : F.obj (.mk U) → A)
    (hf : ∀ x y : F.obj (.mk U), Nonempty (x ≅ y) → f x = f y) : F.moduliFunctor.obj U → A :=
  Quotient.lift f hf

/-- The descended function takes the value of the given function on each representative. -/
@[simp]
theorem moduliLift_moduliClass {U : B₀} {A : Sort*} (f : F.obj (.mk U) → A)
    (hf : ∀ x y : F.obj (.mk U), Nonempty (x ≅ y) → f x = f y) (x : F.obj (.mk U)) :
    F.moduliLift f hf (F.moduliClass x) = f x :=
  (rfl)

/-- Transport of a class along an arrow is represented by transport of a representative. -/
@[simp]
theorem moduliFunctor_map_moduliClass {U V : B₀} (f : U ⟶ V) (x : F.obj (.mk U)) :
    F.moduliFunctor.map f (F.moduliClass x) =
      F.moduliClass ((F.map f.toLoc).toFunctor.obj x) := by
  exact (F.map f.toLoc).toFunctor.isomorphismClasses_map_mk x

namespace StrongTrans

variable {F G : LocallyDiscrete B₀ ⥤ᵖ Cat.{v', u'}}

/-- A strong transformation sends the class of an object to the class of its image. -/
def moduliFunctorMap (η : StrongTrans F G) : F.moduliFunctor ⟶ G.moduliFunctor where
  app U := isomorphismClasses.map (η.app (.mk U))
  naturality {_ _} f := by
    ext x
    obtain ⟨x, rfl⟩ := F.moduliClass_surjective _ x
    exact Quotient.sound ⟨η.naturalityObjIso f.toLoc x⟩

@[simp]
theorem moduliFunctorMap_app_moduliClass (η : StrongTrans F G) {U : B₀}
    (x : F.obj (.mk U)) :
    η.moduliFunctorMap.app U (F.moduliClass x) =
      G.moduliClass ((η.app (.mk U)).toFunctor.obj x) := by
  exact (η.app (.mk U)).toFunctor.isomorphismClasses_map_mk x

open scoped Pseudofunctor.StrongTrans

/-- The identity transformation induces the identity on the moduli functor. -/
@[simp]
theorem moduliFunctorMap_id (F : LocallyDiscrete B₀ ⥤ᵖ Cat.{v', u'}) :
    (𝟙 F : F ⟶ F).moduliFunctorMap = 𝟙 F.moduliFunctor := by
  ext U : 2
  apply ConcreteCategory.hom_ext
  intro c
  obtain ⟨x, rfl⟩ := F.moduliClass_surjective U c
  simp only [moduliFunctorMap_app_moduliClass, StrongTrans.categoryStruct_id_app,
    Cat.Hom.id_toFunctor, Functor.id_obj, NatTrans.id_app, types_id_apply]

/-- The induced natural transformations preserve composition of strong transformations. -/
@[simp]
theorem moduliFunctorMap_comp {H : LocallyDiscrete B₀ ⥤ᵖ Cat.{v', u'}}
    (η : F ⟶ G) (θ : G ⟶ H) :
    (η ≫ θ).moduliFunctorMap = η.moduliFunctorMap ≫ θ.moduliFunctorMap := by
  ext U : 2
  apply ConcreteCategory.hom_ext
  intro c
  obtain ⟨x, rfl⟩ := F.moduliClass_surjective U c
  simp only [moduliFunctorMap_app_moduliClass, NatTrans.comp_app, types_comp_apply,
    StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj]

end StrongTrans

end CategoryTheory.Pseudofunctor
