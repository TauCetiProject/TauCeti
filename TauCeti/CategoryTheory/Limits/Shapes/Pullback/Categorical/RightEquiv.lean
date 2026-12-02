/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Changing the right leg of a categorical pullback

A functor between the right-hand categories and an invertible comparison over the common
target give a functor of categorical pullbacks. An equivalence on the right gives an
equivalence of the categorical pullbacks.
-/

public section

namespace CategoryTheory.Limits.CategoricalPullback

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  (F : A ⥤ B) {G' : C ⥤ B} {G : D ⥤ B} (K : C ⥤ D) (e : G' ≅ K ⋙ G)

/-- Change the right leg using a functor compatible with the maps into the common target. -/
def mapRight : CategoricalPullback F G' ⥤ CategoricalPullback F G where
  obj x := ⟨x.fst, K.obj x.snd, x.iso ≪≫ e.app x.snd⟩
  map {x y} f := ⟨f.fst, K.map f.snd, by
    have h := e.hom.naturality f.snd
    simp only [Functor.comp_map] at h
    simp only [Iso.trans_hom, Category.assoc, f.w_assoc]
    exact congrArg (x.iso.hom ≫ ·) h⟩

/-- The image object under the right-leg comparison. -/
@[simp]
lemma mapRight_obj (x : CategoricalPullback F G') :
    (mapRight F K e).obj x = ⟨x.fst, K.obj x.snd, x.iso ≪≫ e.app x.snd⟩ :=
  (rfl)

-- Apply the projection rules before simp expands the projections of composed morphisms.

/-- The first projection of the image arrow, after identifying the endpoints by
`mapRight_obj`. -/
@[simp↓]
lemma mapRight_map_fst {x y : CategoricalPullback F G'} (f : x ⟶ y) :
    (eqToHom (mapRight_obj F K e x).symm ≫ (mapRight F K e).map f ≫
      eqToHom (mapRight_obj F K e y)).fst = f.fst := by
  have hx : eqToHom (mapRight_obj F K e x).symm = 𝟙 _ := rfl
  have hy : eqToHom (mapRight_obj F K e y) = 𝟙 _ := rfl
  erw [hx, hy, Category.comp_id, Category.id_comp]
  rfl

/-- The second projection of the image arrow, after identifying the endpoints by
`mapRight_obj`. -/
@[simp↓]
lemma mapRight_map_snd {x y : CategoricalPullback F G'} (f : x ⟶ y) :
    (eqToHom (mapRight_obj F K e x).symm ≫ (mapRight F K e).map f ≫
      eqToHom (mapRight_obj F K e y)).snd = K.map f.snd := by
  have hx : eqToHom (mapRight_obj F K e x).symm = 𝟙 _ := rfl
  have hy : eqToHom (mapRight_obj F K e y) = 𝟙 _ := rfl
  erw [hx, hy, Category.comp_id, Category.id_comp]
  rfl

instance faithful_mapRight [K.Faithful] : (mapRight F K e).Faithful where
  map_injective h := by
    have hfst := congrArg (fun k ↦ k.fst) h
    have hsnd := congrArg (fun k ↦ k.snd) h
    exact hom_ext hfst (K.map_injective hsnd)

noncomputable instance full_mapRight [K.Full] : (mapRight F K e).Full where
  map_surjective {x y} f := by
    let a : x.fst ⟶ y.fst := f.fst
    let b : x.snd ⟶ y.snd := K.preimage f.snd
    have hb : K.map b = f.snd := K.map_preimage _
    have hn : G'.map b ≫ e.hom.app y.snd = e.hom.app x.snd ≫ G.map (K.map b) :=
      e.hom.naturality b
    have hw : F.map a ≫ (y.iso.hom ≫ e.hom.app y.snd) =
        (x.iso.hom ≫ e.hom.app x.snd) ≫ G.map f.snd := f.w
    refine ⟨⟨a, b, ?_⟩, hom_ext rfl hb⟩
    rw [← cancel_mono (e.hom.app y.snd), Category.assoc, Category.assoc, hn, hb]
    exact hw.trans (Category.assoc _ _ _)

instance essSurj_mapRight [K.EssSurj] : (mapRight F K e).EssSurj where
  mem_essImage x := by
    let i := K.objObjPreimageIso x.snd
    let y : CategoricalPullback F G' :=
      ⟨x.fst, K.objPreimage x.snd, x.iso ≪≫ (G.mapIso i).symm ≪≫ (e.app _).symm⟩
    refine ⟨y, ⟨mkIso (Iso.refl _) i ?_⟩⟩
    -- `mkIso` asks for the square of its two components. The source structure isomorphism
    -- reduces to the preimage object's pasted isomorphism followed by `e`.
    change F.map (𝟙 x.fst) ≫ x.iso.hom =
      ((x.iso ≪≫ (G.mapIso i).symm ≪≫ (e.app _).symm) ≪≫ e.app _).hom ≫ G.map i.hom
    simp [Category.assoc, ← Functor.map_comp]

instance isEquivalence_mapRight [K.IsEquivalence] : (mapRight F K e).IsEquivalence where

end CategoryTheory.Limits.CategoricalPullback
