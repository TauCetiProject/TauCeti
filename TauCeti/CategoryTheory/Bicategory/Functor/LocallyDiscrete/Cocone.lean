/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.PushHom

/-!
# Pseudo-cocones on diagrams of categories

The indexing category is arbitrary. The comparison isomorphisms respect identities by coherence.
-/

public section

universe w' w v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor

variable {J : Type u} [Category.{v} J] (F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'})
  (D : Type w) [Category.{w'} D]

/-- A pseudo-cocone on `F` with values in a category `D` of arbitrary size: functors `F j ⥤ D` and
isomorphisms `F a ⋙ app j ≅ app i` for `a : i ⟶ j` that are compatible with composition. The
compatibility with identities follows
(`TauCeti.CategoryTheory.FilteredTwoColimit.Cocone.iso_id_hom_app`). -/
structure Cocone where
  /-- The functor on the stage `j`. -/
  app (j : J) : F.obj (.mk j) ⥤ D
  /-- The comparison isomorphism for an arrow of stages. -/
  iso {i j : J} (a : i ⟶ j) : (F.map a.toLoc).toFunctor ⋙ app j ≅ app i
  /-- The comparison isomorphism of a composite. -/
  iso_comp_hom_app {i j k : J} (a : i ⟶ j) (b : j ⟶ k) (ab : i ⟶ k) (h : a ≫ b = ab)
    (X : F.obj (.mk i)) :
    (iso ab).hom.app X =
      (app k).map (F.compIso a b ab h X).hom ≫
        (iso b).hom.app ((F.map a.toLoc).toFunctor.obj X) ≫ (iso a).hom.app X

variable {F D} (c : Cocone F D)

namespace Cocone

variable {i j k l : J}

/-- The inverse of the comparison isomorphism of a composite. -/
theorem iso_comp_inv_app (a : i ⟶ j) (b : j ⟶ k) (ab : i ⟶ k) (h : a ≫ b = ab)
    (X : F.obj (.mk i)) :
    (c.iso ab).inv.app X =
      (c.iso a).inv.app X ≫ (c.iso b).inv.app ((F.map a.toLoc).toFunctor.obj X) ≫
        (c.app k).map (F.compIso a b ab h X).inv := by
  rw [← cancel_epi ((c.iso ab).hom.app X), Iso.hom_inv_id_app, c.iso_comp_hom_app a b ab h]
  simp [← Functor.map_comp]

/-- The value of a pseudo-cocone on the transport of a morphism to a later stage. -/
theorem map_pushHom {X : F.obj (.mk i)} {Y : F.obj (.mk j)} {a : i ⟶ k} {b : j ⟶ k}
    (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y)
    (d : k ⟶ l) (ad : i ⟶ l) (bd : j ⟶ l) (ha : a ≫ d = ad) (hb : b ≫ d = bd) :
    (c.iso ad).inv.app X ≫ (c.app l).map (pushHom φ d ad bd ha hb) ≫ (c.iso bd).hom.app Y =
      (c.iso a).inv.app X ≫ (c.app k).map φ ≫ (c.iso b).hom.app Y := by
  have h : (c.iso d).inv.app ((F.map a.toLoc).toFunctor.obj X) ≫
      (c.app l).map ((F.map d.toLoc).toFunctor.map φ) ≫
        (c.iso d).hom.app ((F.map b.toLoc).toFunctor.obj Y) = (c.app k).map φ :=
    NatIso.naturality_1 (c.iso d) φ
  rw [c.iso_comp_inv_app a d ad ha, c.iso_comp_hom_app b d bd hb, ← h]
  simp [pushHom_eq]

/-- The comparison isomorphism of an identity is given by the coherence isomorphism of `F`. -/
theorem iso_id_hom_app (X : F.obj (.mk i)) :
    (c.iso (𝟙 i)).hom.app X = (c.app i).map (F.idIso X).hom := by
  have h := c.iso_comp_hom_app (𝟙 i) (𝟙 i) (𝟙 i) (Category.comp_id _) X
  have h₁ : (c.app i).map ((F.map (𝟙 i).toLoc).toFunctor.map (F.idIso X).hom) ≫
      (c.iso (𝟙 i)).hom.app X = (c.iso (𝟙 i)).hom.app _ ≫ (c.app i).map (F.idIso X).hom :=
    (c.iso (𝟙 i)).hom.naturality (F.idIso X).hom
  rw [F.compIso_id_comp_hom (𝟙 i) (Category.comp_id _)] at h
  rw [← cancel_epi ((c.iso (𝟙 i)).hom.app ((F.map (𝟙 i).toLoc).toFunctor.obj X)), ← h₁]
  exact ((Iso.eq_inv_comp ((c.app i).mapIso
    ((F.map (𝟙 i).toLoc).toFunctor.mapIso (F.idIso X)))).1 h).symm

end Cocone

end TauCeti.CategoryTheory.FilteredTwoColimit
