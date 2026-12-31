/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Strong transformations and full subpseudofunctors

Let `F : Pseudofunctor B Cat` and let `P : F.ObjectProperty` be a property of the objects of its
values which is stable under the functors `F.map f`, so that the objects with `P` form a full
subpseudofunctor `P.fullsubcategory` of `F`. A strong transformation `η : G ⟶ F` whose values have
`P` factors through `P.fullsubcategory`. The smallest property invariant under isomorphism with this
feature is membership in the essential images of the components of `η`.

## Main declarations

* `CategoryTheory.Pseudofunctor.ObjectProperty.lift`: the factorization of a strong transformation
  through a full subpseudofunctor containing its values.
* `CategoryTheory.Pseudofunctor.StrongTrans.essImageObjectProperty`: the essential images of the
  components of a strong transformation.
* `CategoryTheory.Pseudofunctor.ObjectProperty.inverseImage`: the inverse image of a property of
  objects under a strong transformation.
-/

public section

universe w₁ v₁ u₁ v' u'

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

namespace ObjectProperty

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G : Pseudofunctor B Cat.{v', u'}}
  (P : F.ObjectProperty) [P.IsClosedUnderMapObj]

/-- A strong transformation `η : G ⟶ F` whose values have the property `P` factors through the full
subpseudofunctor of `F` of the objects with `P`. -/
@[expose]
def lift (η : StrongTrans G F) (h : ∀ (X : B) (x : G.obj X), P.prop X ((η.app X).toFunctor.obj x)) :
    StrongTrans G P.fullsubcategory where
  app X := ((P.prop X).lift (η.app X).toFunctor (h X)).toCatHom
  naturality f := Cat.Hom.isoMk
    (NatIso.ofComponents (fun x ↦ (P.prop _).isoMk ((Cat.Hom.toNatIso (η.naturality f)).app x))
      fun φ ↦ ObjectProperty.hom_ext _ ((η.naturality f).hom.toNatTrans.naturality φ))
  naturality_naturality {X Y f g} α := by
    ext x
    refine ObjectProperty.hom_ext _ ?_
    exact congrArg (fun t ↦ t.toNatTrans.app x) (η.naturality_naturality α)
  naturality_id X := by
    ext x
    refine ObjectProperty.hom_ext _ ?_
    exact congrArg (fun t ↦ t.toNatTrans.app x) (η.naturality_id X)
  naturality_comp f g := by
    ext x
    refine ObjectProperty.hom_ext _ ?_
    exact congrArg (fun t ↦ t.toNatTrans.app x) (η.naturality_comp f g)

/-- The object of `F` underlying the value at `x` of the factorization of `η` is `η x`. -/
@[simp]
lemma lift_app_toFunctor_obj_obj (η : StrongTrans G F)
    (h : ∀ (X : B) (x : G.obj X), P.prop X ((η.app X).toFunctor.obj x)) (X : B) (x : G.obj X) :
    (((P.lift η h).app X).toFunctor.obj x).obj = (η.app X).toFunctor.obj x :=
  (rfl)

/-- The morphism of `F` underlying the value at `φ` of the factorization of `η` is `η φ`. -/
@[simp]
lemma lift_app_toFunctor_map_hom (η : StrongTrans G F)
    (h : ∀ (X : B) (x : G.obj X), P.prop X ((η.app X).toFunctor.obj x)) (X : B) {x y : G.obj X}
    (φ : x ⟶ y) :
    (((P.lift η h).app X).toFunctor.map φ).hom = (η.app X).toFunctor.map φ :=
  (rfl)

/-- The factorization of `η` through `P.fullsubcategory`, followed by the inclusion, is `η`. -/
def liftCompιIso (η : G ⟶ F) (h : ∀ (X : B) (x : G.obj X), P.prop X ((η.app X).toFunctor.obj x)) :
    P.lift η h ≫ ObjectProperty.ι P ≅ η :=
  StrongTrans.isoMk (fun X ↦ Iso.refl (η.app X)) fun f ↦ by
    ext x
    -- The associators and the naturality isomorphisms of the inclusion have identity components.
    change 𝟙 _ ≫ (η.naturality f).hom.toNatTrans.app x =
      (𝟙 _ ≫ (η.naturality f).hom.toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
        (F.map f).toFunctor.map (𝟙 _)
    simp

end ObjectProperty

namespace StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G : Pseudofunctor B Cat.{v', u'}}
  (η : StrongTrans F G)

/-- The property of being, up to isomorphism, a value of the strong transformation `η : F ⟶ G`. -/
def essImageObjectProperty : G.ObjectProperty where
  prop X := (η.app X).toFunctor.essImage

@[simp]
lemma essImageObjectProperty_prop (X : B) :
    η.essImageObjectProperty.prop X = (η.app X).toFunctor.essImage :=
  (rfl)

instance isClosedUnderMapObj_essImageObjectProperty :
    η.essImageObjectProperty.IsClosedUnderMapObj where
  map_obj h f := η.map_obj_mem_essImage f h

instance isClosedUnderIsomorphisms_essImageObjectProperty :
    η.essImageObjectProperty.IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms X := inferInstanceAs
    (η.app X).toFunctor.essImage.IsClosedUnderIsomorphisms

end StrongTrans

/-! ### Inverse images along a strong transformation -/

namespace ObjectProperty

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G : Pseudofunctor B Cat.{v', u'}}

-- The body is exposed, like that of Mathlib's `CategoryTheory.ObjectProperty.inverseImage`, so that
-- membership unfolds. The proofs about `TauCeti.AlgebraicGeometry.Substack.comap` use this.
/-- The *inverse image* of a property `P` of the objects of the values of `G` under a strong
transformation `η : F ⟶ G`: an object has it if its image under `η` has `P`. -/
@[expose]
def inverseImage (P : G.ObjectProperty) (η : StrongTrans F G) : F.ObjectProperty where
  prop X := (P.prop X).inverseImage (η.app X).toFunctor

variable (P : G.ObjectProperty) (η : StrongTrans F G)

/-- An object has the inverse image of `P` if and only if its image has `P`. -/
@[simp]
lemma inverseImage_prop_iff {X : B} (x : F.obj X) :
    (P.inverseImage η).prop X x ↔ P.prop X ((η.app X).toFunctor.obj x) := Iff.rfl

instance isClosedUnderIsomorphisms_inverseImage [P.IsClosedUnderIsomorphisms] :
    (P.inverseImage η).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms X := inferInstanceAs
    ((P.prop X).inverseImage (η.app X).toFunctor).IsClosedUnderIsomorphisms

instance isClosedUnderMapObj_inverseImage [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderMapObj] :
    (P.inverseImage η).IsClosedUnderMapObj where
  map_obj {_ Y x} hx f := (P.prop Y).prop_of_iso (η.naturalityObjIso f x).symm (P.map_obj hx f)

end ObjectProperty

end CategoryTheory.Pseudofunctor
