/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
public import Mathlib.CategoryTheory.Limits.Fubini
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Colimits and uniform presentability for accessible categories

For a regular cardinal `κ`, a pointwise colimit of `κ`-accessible functors is `κ`-accessible when
the required colimits exist. A small family of objects in a locally presentable category admits one
regular cardinal at which the category is accessible and every object in the family is presentable.
-/

public section

universe w v u

namespace CategoryTheory

open Limits Opposite

namespace SmallObject

section AccessibleColimits

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E]
  {K : Type u₃} [Category.{v₃} K] (F : K ⥤ D ⥤ E)

/-- The isomorphism induced by preservation of a colimit at each vertex of a diagram of
functors. -/
noncomputable def Functor.colimitPreservePointIso {J : Type w} [Category.{w} J]
    (G : J ⥤ D) [HasColimit G] [HasColimitsOfShape.{w, w} J E] [HasColimitsOfShape K E]
    [∀ k, PreservesColimit G (F.obj k)] :
    colimit (F ⋙ (evaluation D E).obj (colimit G)) ≅
      colimit ((F ⋙ (Functor.whiskeringLeft J D E).obj G) ⋙ colim) := by
  let e : F ⋙ (evaluation D E).obj (colimit G) ≅
      (F ⋙ (Functor.whiskeringLeft J D E).obj G) ⋙ colim :=
    NatIso.ofComponents (fun k ↦ preservesColimitIso (F.obj k) G) (by
      intro k k' φ
      rw [← cancel_epi (preservesColimitIso (F.obj k) G).inv]
      apply colimit.hom_ext
      intro j
      simp [ι_preservesColimitIso_hom])
  exact HasColimit.isoOfNatIso e

/-- The last interchange step, from the pointwise colimit of the precomposed diagram to
the colimit of the composite diagram. -/
noncomputable def Functor.colimitPointwiseIso {J : Type w} [Category.{w} J]
    [HasColimitsOfShape.{w, w} J E] [HasColimitsOfShape K E] (G : J ⥤ D) :
    colimit ((F ⋙ (Functor.whiskeringLeft J D E).obj G).flip ⋙ colim) ≅
      colimit (G ⋙ colimit F) :=
  HasColimit.isoOfNatIso
    ((colimitFlipIsoCompColim (F ⋙ (Functor.whiskeringLeft J D E).obj G).flip).symm ≪≫
      colimitCompWhiskeringLeftIsoCompColimit F G)

/-- Interchange of a pointwise colimit of functors with a colimit in their common source. -/
noncomputable def Functor.colimitPostIso {J : Type w} [Category.{w} J]
    (G : J ⥤ D) [HasColimit G] [HasColimitsOfShape.{w, w} J E] [HasColimitsOfShape K E]
    [∀ k, PreservesColimit G (F.obj k)] :
    (colimit F).obj (colimit G) ≅ colimit (G ⋙ colimit F) :=
  colimitObjIsoColimitCompEvaluation F (colimit G) ≪≫
    Functor.colimitPreservePointIso F G ≪≫
    (colimitFlipCompColimIsoColimitCompColim
      ((F ⋙ (Functor.whiskeringLeft J D E).obj G))).symm ≪≫
    Functor.colimitPointwiseIso F G

/-- The interchange isomorphism is the canonical comparison morphism. -/
lemma Functor.colimitPostIso_hom {J : Type w} [Category.{w} J]
    (G : J ⥤ D) [HasColimit G] [HasColimitsOfShape.{w, w} J E] [HasColimitsOfShape K E]
    [∀ k, PreservesColimit G (F.obj k)] :
    colimit.post G (colimit F) = (Functor.colimitPostIso F G).inv := by
  rw [← cancel_mono (Functor.colimitPostIso F G).hom]
  simp only [Iso.inv_hom_id]
  apply colimit.hom_ext
  intro j
  simp only [Functor.comp_obj, colimitPostIso, colimitPreservePointIso, Iso.trans_hom,
    Iso.symm_hom, colimit.ι_post_assoc, colimit_map_colimitObjIsoColimitCompEvaluation_hom_assoc,
    Category.comp_id]
  rw [← colimit_map_colimitObjIsoColimitCompEvaluation_hom_assoc]
  rw [← cancel_mono (Functor.colimitPointwiseIso F G).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [colimit_map_colimitObjIsoColimitCompEvaluation_hom_assoc, colimitPointwiseIso,
    colimitCompWhiskeringLeftIsoCompColimit, Functor.comp_obj, whiskeringLeft_comp_evaluation,
    HasColimit.ι_isoOfNatIso_inv, colim_obj, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    NatIso.ofComponents_inv_app, Category.assoc, colimitFlipIsoCompColim_hom_app,
    Iso.cancel_iso_hom_left]
  rw [← cancel_mono (colimitFlipCompColimIsoColimitCompColim
    (F ⋙ (Functor.whiskeringLeft J D E).obj G)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_mono (Functor.colimitPreservePointIso F G).inv]
  apply colimit.hom_ext
  intro k
  simp only [Functor.comp_obj, evaluation_obj_obj, Category.assoc, ι_colimMap_assoc,
    Functor.whiskerLeft_app, evaluation_map_app, HasColimit.ι_isoOfNatIso_hom_assoc,
    Functor.whiskeringLeft_obj_obj, colim_obj, NatIso.ofComponents_hom_app,
    ι_preservesColimitIso_hom_assoc, Functor.flip_flip, Iso.inv_hom_id_assoc,
    HasColimit.ι_isoOfNatIso_inv_assoc, Functor.isoWhiskerLeft_inv,
    whiskeringLeftCompEvaluation_inv_app, Functor.flip_obj_obj, flipCompEvaluation_hom_app,
    Category.id_comp]
  rw [colimitFlipCompColimIsoColimitCompColim_ι_ι_hom_assoc]
  simp only [Functor.flip_obj_obj, Functor.comp_obj, Functor.whiskeringLeft_obj_obj]

/-- A pointwise colimit of `κ`-accessible functors is `κ`-accessible. -/
lemma Functor.isCardinalAccessible_colimit (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasColimitsOfShape K E] [HasColimitsOfSize.{w, w} E]
    [∀ k, (F.obj k).IsCardinalAccessible κ] :
    (colimit F).IsCardinalAccessible κ := by
  refine ⟨fun J _ _ ↦ ⟨fun {G} ↦ ?_⟩⟩
  have (k : K) := Functor.preservesColimitsOfShape_of_isCardinalAccessible (F.obj k) κ J
  apply PreservesColimit.mk'
  intro hG
  have : IsIso (colimit.post G (colimit F)) := by
    rw [Functor.colimitPostIso_hom]
    infer_instance
  exact preservesColimit_of_isIso_post (G := colimit F) (F := G)

/-- Any colimit cocone of `κ`-accessible functors has a `κ`-accessible point. -/
lemma Functor.isCardinalAccessible_of_isColimit {c : Cocone F} (hc : IsColimit c)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [HasColimitsOfShape K E] [HasColimitsOfSize.{w, w} E]
    [∀ k, (F.obj k).IsCardinalAccessible κ] : c.pt.IsCardinalAccessible κ := by
  have : (colimit F).IsCardinalAccessible κ := Functor.isCardinalAccessible_colimit F κ
  exact Functor.isCardinalAccessible_of_natIso (F := colimit F) (G := c.pt)
    (hc.coconePointUniqueUpToIso (colimit.isColimit F)).symm κ

end AccessibleColimits

end SmallObject

section UniformPresentability

/-- In a locally presentable category, there is one regular cardinal at which the category is
accessible and every object in a given small family is presentable. -/
lemma exists_isCardinalAccessibleCategory_and_isCardinalPresentable
    {C : Type u} [Category.{v} C] [IsLocallyPresentable.{w} C]
    {ι : Type*} [Small.{w} ι] (X : ι → C) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      IsCardinalAccessibleCategory C κ ∧ ∀ i, IsCardinalPresentable (X i) κ := by
  obtain ⟨κ₀, hκ₀, hC⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  choose κ hκ hX using fun i ↦ Functor.IsAccessible.exists_cardinal (coyoneda.obj (op (X i)))
  obtain ⟨κ₁, hκ₁, hκκ₁⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w}
    (fun i ↦ (κ i).ord.ToType)
  let _ : Fact κ₁.IsRegular := ⟨hκ₁⟩
  obtain ⟨κ₂, hκ₂, hκ₀κ₂, hκ₁κ₂⟩ :=
    Cardinal.SharplyLT.exists_of_pair κ₀ κ₁
  let _ : Fact κ₂.IsRegular := hκ₂
  refine ⟨κ₂, hκ₂, hκ₀κ₂.isCardinalAccessibleCategory C, fun i ↦ ?_⟩
  let _ : Fact (κ i).IsRegular := hκ i
  let _ : IsCardinalPresentable (X i) (κ i) := hX i
  have hlt := hκκ₁ i
  simp only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType,
    Cardinal.card_ord] at hlt
  let _ : IsCardinalPresentable (X i) κ₁ := isCardinalPresentable_of_le (X i) hlt.le
  exact isCardinalPresentable_of_le (X i) (hlt.le.trans hκ₁κ₂.le)

end UniformPresentability

end CategoryTheory
