/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Transport of morphisms along a pseudofunctor to `Cat`

Let `F` be a pseudofunctor from a category `J` to `Cat`. A morphism `φ : F a X ⟶ F b Y` in `F k`,
for `a : i ⟶ k` and `b : j ⟶ k`, has a transport along `c : k ⟶ l`. It is the image of `φ`
under `F c`, conjugated by the coherence isomorphisms `F (a ≫ c) X ≅ F c (F a X)`. This file
defines the transport and proves that it respects identities and composition, in the arrow `c` and
in the morphism `φ`. For a strict diagram of categories `K : J ⥤ Cat`, the transport along
`K.toPseudofunctor'` of an identity of objects is an identity of objects
(`CategoryTheory.Functor.toPseudofunctor'_pushHom_eqToHom`).

This is the covariant form of `CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom`.

## Main definitions

* `CategoryTheory.Pseudofunctor.pushHom`: the transport of a morphism `F a X ⟶ F b Y` along `c`, as
  a morphism `F (a ≫ c) X ⟶ F (b ≫ c) Y`.
-/

public section

universe v' u' v u

namespace CategoryTheory

open Bicategory Pseudofunctor

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}

namespace Pseudofunctor

variable {i j k l m n : J} {X : F.obj (.mk i)} {Y : F.obj (.mk j)} {Z : F.obj (.mk m)}

/-- The transport of a morphism `φ : F a X ⟶ F b Y` along `c`, as a morphism `F ac X ⟶ F bc Y` for
`ac = a ≫ c` and `bc = b ≫ c`. This is the covariant form of
`CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom`. -/
def pushHom {a : i ⟶ k} {b : j ⟶ k}
    (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y)
    (c : k ⟶ l) (ac : i ⟶ l) (bc : j ⟶ l) (hac : a ≫ c = ac := by cat_disch)
    (hbc : b ≫ c = bc := by cat_disch) :
    (F.map ac.toLoc).toFunctor.obj X ⟶ (F.map bc.toLoc).toFunctor.obj Y :=
  (F.compIso a c ac hac X).hom ≫ (F.map c.toLoc).toFunctor.map φ ≫ (F.compIso b c bc hbc Y).inv

/-- The transport is the image under `F c`, conjugated by the coherence isomorphisms of `F`. -/
lemma pushHom_eq {a : i ⟶ k} {b : j ⟶ k}
    (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y)
    (c : k ⟶ l) (ac : i ⟶ l) (bc : j ⟶ l) (hac : a ≫ c = ac) (hbc : b ≫ c = bc) :
    pushHom φ c ac bc hac hbc =
      (F.compIso a c ac hac X).hom ≫ (F.map c.toLoc).toFunctor.map φ ≫
        (F.compIso b c bc hbc Y).inv :=
  (rfl)

/-- Transport along an identity is the identity. -/
@[simp]
lemma pushHom_id {a : i ⟶ k} {b : j ⟶ k}
    (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y) :
    pushHom φ (𝟙 k) a b (Category.comp_id a) (Category.comp_id b) = φ := by
  rw [pushHom, compIso_comp_id_hom, compIso_comp_id_inv, idIso_hom_naturality,
    Iso.inv_hom_id_assoc]

/-- Transport in two steps is transport along the composite. -/
@[simp]
lemma pushHom_pushHom {a : i ⟶ k} {b : j ⟶ k}
    (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y)
    (c : k ⟶ l) (ac : i ⟶ l) (bc : j ⟶ l) (d : l ⟶ n) (acd : i ⟶ n) (bcd : j ⟶ n)
    (hac : a ≫ c = ac) (hbc : b ≫ c = bc) (hacd : ac ≫ d = acd) (hbcd : bc ≫ d = bcd) :
    pushHom (pushHom φ c ac bc hac hbc) d acd bcd hacd hbcd =
      pushHom φ (c ≫ d) acd bcd (by rw [← hacd, ← hac, Category.assoc])
        (by rw [← hbcd, ← hbc, Category.assoc]) := by
  dsimp only [pushHom]
  rw [Functor.map_comp_assoc, Functor.map_comp_assoc,
    F.map_compIso_inv_comp_compIso_inv b c d bc (c ≫ d) bcd hbc rfl hbcd,
    F.compIso_hom_comp_map_compIso_hom_assoc a c d ac (c ≫ d) acd hac rfl hacd,
    F.compIso_naturality_2_assoc c d (c ≫ d) rfl φ]

/-- Transport preserves identities. -/
@[simp]
lemma pushHom_id_hom {a : i ⟶ k} (c : k ⟶ l) (ac : i ⟶ l) (hac : a ≫ c = ac) :
    pushHom (𝟙 ((F.map a.toLoc).toFunctor.obj X)) c ac ac hac hac = 𝟙 _ := by
  simp [pushHom]

/-- Transport preserves composition. -/
@[reassoc]
lemma pushHom_comp {a : i ⟶ k} {b : j ⟶ k} {b' : m ⟶ k}
    (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y)
    (ψ : (F.map b.toLoc).toFunctor.obj Y ⟶ (F.map b'.toLoc).toFunctor.obj Z)
    (c : k ⟶ l) (ac : i ⟶ l) (bc : j ⟶ l) (b'c : m ⟶ l) (hac : a ≫ c = ac) (hbc : b ≫ c = bc)
    (hb'c : b' ≫ c = b'c) :
    pushHom (φ ≫ ψ) c ac b'c hac hb'c =
      pushHom φ c ac bc hac hbc ≫ pushHom ψ c bc b'c hbc hb'c := by
  simp [pushHom]

/-- The transport of the image of a morphism `f` of `F i` is the image of `f`. -/
@[simp]
lemma pushHom_map {X' : F.obj (.mk i)} (f : X ⟶ X') {a : i ⟶ k} (c : k ⟶ l) (ac : i ⟶ l)
    (hac : a ≫ c = ac) :
    pushHom ((F.map a.toLoc).toFunctor.map f) c ac ac hac hac =
      (F.map ac.toLoc).toFunctor.map f :=
  F.compIso_naturality_2 a c ac hac f

end Pseudofunctor

namespace Functor

variable (K : J ⥤ Cat.{v', u'})

/-- The transport of an identity of objects along a strict diagram of categories is an identity of
objects. -/
@[simp]
theorem toPseudofunctor'_pushHom_eqToHom {i j k l : J} {X : K.toPseudofunctor'.obj (.mk i)}
    {Y : K.toPseudofunctor'.obj (.mk j)} {a : i ⟶ k} {b : j ⟶ k}
    (h : (K.toPseudofunctor'.map a.toLoc).toFunctor.obj X =
      (K.toPseudofunctor'.map b.toLoc).toFunctor.obj Y)
    (c : k ⟶ l) (ac : i ⟶ l) (bc : j ⟶ l) (hac : a ≫ c = ac) (hbc : b ≫ c = bc) :
    pushHom (eqToHom h) c ac bc hac hbc =
      eqToHom (by
        subst hac hbc
        exact (congrArg (fun F ↦ F.toFunctor.obj X) (K.map_comp a c)).trans
          ((congrArg (K.map c).toFunctor.obj h).trans
            (congrArg (fun F ↦ F.toFunctor.obj Y) (K.map_comp b c)).symm)) := by
  rw [pushHom_eq, toPseudofunctor'_compIso_hom, toPseudofunctor'_compIso_inv, eqToHom_map,
    eqToHom_trans, eqToHom_trans]

end Functor

end CategoryTheory
