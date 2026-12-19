/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Strong transformations into `Cat` from their components

A strong transformation between pseudofunctors on a locally discrete bicategory with values in
`Cat` is given by functors between the fibres, natural isomorphisms comparing them with the
pullback functors, and the unit and composition coherences of these isomorphisms, stated on
objects (`CategoryTheory.Pseudofunctor.StrongTrans.ofComponents`). The coherence of the naturality
isomorphisms with the `2`-morphisms holds automatically because the source bicategory is locally
discrete.

The data are stated with functors and natural isomorphisms of categories rather than with
`1`- and `2`-morphisms of `Cat`, so that the coherences are equations between morphisms in the
fibres of the target.
-/

public section

universe w u

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type*} [Category* B] {F H : LocallyDiscrete B ⥤ᵖ Cat.{w, u}}

/-- A strong transformation between pseudofunctors on a locally discrete bicategory with values in
`Cat`, from its functors `φ a` on the fibres, its naturality isomorphisms `e f` and their unit and
composition coherences, stated on objects. -/
-- The body is exposed so that the components and the naturality isomorphisms are `φ` and `e` by
-- definition.
@[expose] def ofComponents (φ : ∀ a, F.obj a ⥤ H.obj a)
    (e : ∀ {a b} (f : a ⟶ b), (F.map f).toFunctor ⋙ φ b ≅ φ a ⋙ (H.map f).toFunctor)
    (hid : ∀ a x, (e (𝟙 a)).hom.app x ≫ (H.mapId a).hom.toNatTrans.app ((φ a).obj x) =
      (φ a).map ((F.mapId a).hom.toNatTrans.app x))
    (hcomp : ∀ {a b c} (f : a ⟶ b) (g : b ⟶ c) x,
      (e (f ≫ g)).hom.app x ≫ (H.mapComp f g).hom.toNatTrans.app ((φ a).obj x) =
        (φ c).map ((F.mapComp f g).hom.toNatTrans.app x) ≫
          (e g).hom.app ((F.map f).toFunctor.obj x) ≫ (H.map g).toFunctor.map ((e f).hom.app x)) :
    F ⟶ H where
  app a := (φ a).toCatHom
  naturality f := Cat.Hom.isoMk (e f)
  naturality_naturality η := naturality_naturality_of_locallyDiscrete F H
    (fun a ↦ (φ a).toCatHom) (fun f ↦ Cat.Hom.isoMk (e f)) η
  naturality_id a :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _ (hid a)
  naturality_comp f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ (hcomp f g)

section

variable (φ : ∀ a, F.obj a ⥤ H.obj a)
  (e : ∀ {a b} (f : a ⟶ b), (F.map f).toFunctor ⋙ φ b ≅ φ a ⋙ (H.map f).toFunctor)
  (hid : ∀ a x, (e (𝟙 a)).hom.app x ≫ (H.mapId a).hom.toNatTrans.app ((φ a).obj x) =
    (φ a).map ((F.mapId a).hom.toNatTrans.app x))
  (hcomp : ∀ {a b c} (f : a ⟶ b) (g : b ⟶ c) x,
    (e (f ≫ g)).hom.app x ≫ (H.mapComp f g).hom.toNatTrans.app ((φ a).obj x) =
      (φ c).map ((F.mapComp f g).hom.toNatTrans.app x) ≫
        (e g).hom.app ((F.map f).toFunctor.obj x) ≫ (H.map g).toFunctor.map ((e f).hom.app x))

/-- The components of `ofComponents` are the given functors. -/
@[simp]
lemma ofComponents_app_toFunctor (a : LocallyDiscrete B) :
    ((ofComponents φ e hid hcomp).app a).toFunctor = φ a :=
  rfl

/-- The naturality isomorphisms of `ofComponents` are the given natural isomorphisms. -/
@[simp]
lemma ofComponents_naturality_hom_toNatTrans_app {a b : LocallyDiscrete B} (f : a ⟶ b)
    (x : F.obj a) :
    ((ofComponents φ e hid hcomp).naturality f).hom.toNatTrans.app x = (e f).hom.app x :=
  rfl

/-- The inverses of the naturality isomorphisms of `ofComponents` are those of the given natural
isomorphisms. -/
@[simp]
lemma ofComponents_naturality_inv_toNatTrans_app {a b : LocallyDiscrete B} (f : a ⟶ b)
    (x : F.obj a) :
    ((ofComponents φ e hid hcomp).naturality f).inv.toNatTrans.app x = (e f).inv.app x :=
  rfl

end

end CategoryTheory.Pseudofunctor.StrongTrans
