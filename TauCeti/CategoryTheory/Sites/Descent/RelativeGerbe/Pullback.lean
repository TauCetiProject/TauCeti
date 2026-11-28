/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

/-!
# Base change of relative gerbes

A relative gerbe `F ⟶ H` stays a relative gerbe after pullback along any strong transformation
`G ⟶ H`. In the canonical 2-fibre product, local lifts along the second projection retain their
second component and use the relative gerbe property for their first component.

## References

* [The Stacks Project, Lemma 8.11.5](https://stacks.math.columbia.edu/tag/06NY)
-/

public section

open CategoryTheory Opposite Bicategory Limits
open TauCeti.Stack

namespace CategoryTheory.Pseudofunctor.StrongTrans

universe u v u' v'

variable {C : Type u} [Category.{v} C]
  {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', max u' v'}}
  (α : StrongTrans F H) (β : StrongTrans G H) {J : GrothendieckTopology C}

/-- The second projection of the 2-fibre product of a relative gerbe with an arbitrary strong
transformation is a relative gerbe. -/
theorem isRelativeGerbe_twoFiberProduct_snd [α.IsRelativeGerbe J] :
    (twoFiberProduct.snd α β).IsRelativeGerbe J where
  exists_covering_lift {U} y := by
    obtain ⟨R, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := α) (J := J)
      ((β.app (.mk (op U))).toFunctor.obj y)
    refine ⟨R, hR, fun V f hf ↦ ?_⟩
    obtain ⟨x, ⟨e⟩⟩ := h f hf
    exact ⟨⟨x, _, e ≪≫ (β.naturalityObjIso f.op.toLoc y).symm⟩, ⟨Iso.refl _⟩⟩
  exists_covering_liftIso {U} P Q b := by
    change twoFiberProduct.Fiber α β (op U) at P Q
    change P.snd ≅ Q.snd at b
    let e := P.iso ≪≫ (β.app (.mk (op U))).toFunctor.mapIso b ≪≫ Q.iso.symm
    obtain ⟨R, hR, h⟩ := IsRelativeGerbe.exists_covering_liftIso (η := α) (J := J) e
    refine ⟨R, hR, fun V f hf ↦ ?_⟩
    obtain ⟨a, ha⟩ := h f hf
    let b' := (G.map f.op.toLoc).toFunctor.mapIso b
    refine ⟨CategoricalPullback.mkIso a b' ?_, ?_⟩
    · change (α.app (.mk (op V))).toFunctor.map a.hom ≫
          (twoFiberProduct.mapIso α β f.op Q).hom =
        (twoFiberProduct.mapIso α β f.op P).hom ≫ (β.app (.mk (op V))).toFunctor.map b'.hom
      have hb := (β.naturality f.op.toLoc).inv.toNatTrans.naturality b.hom
      change (H.map f.op.toLoc).toFunctor.map ((β.app (.mk (op U))).toFunctor.map b.hom) ≫
          (β.naturality f.op.toLoc).inv.toNatTrans.app Q.snd =
        (β.naturality f.op.toLoc).inv.toNatTrans.app P.snd ≫
          (β.app (.mk (op V))).toFunctor.map b'.hom at hb
      have he : e.hom =
          P.iso.hom ≫ (β.app (.mk (op U))).toFunctor.map b.hom ≫ Q.iso.inv := rfl
      rw [ha, he, twoFiberProduct.mapIso_hom α β f.op P, twoFiberProduct.mapIso_hom α β f.op Q]
      simp only [Functor.map_comp, Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
      have hQ : (H.map f.op.toLoc).toFunctor.map Q.iso.inv ≫
          (H.map f.op.toLoc).toFunctor.map Q.iso.hom = 𝟙 _ := by
        rw [← Functor.map_comp, Iso.inv_hom_id, Functor.map_id]
      rw [reassoc_of% hQ, hb]
    · change b'.hom = 𝟙 _ ≫ b'.hom ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]

end CategoryTheory.Pseudofunctor.StrongTrans
