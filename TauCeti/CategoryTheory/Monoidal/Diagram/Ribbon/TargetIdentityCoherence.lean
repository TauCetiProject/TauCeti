/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Diagram.Ribbon.TargetFunctoriality

/-! Identity transport on actual ordered-word comparisons and coupon interpretation morphisms. -/

public section

open CategoryTheory MonoidalCategory

universe u v

namespace TauCeti.RibbonSignature.TargetFunctoriality

variable {S : RibbonSignature} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RigidCategory C] [BraidedCategory C] [BalancedCategory C] [PivotalCategory C]

noncomputable section

omit [BraidedCategory C] [BalancedCategory C] [PivotalCategory C] in
/-- Native word comparison is unchanged by the actual right unitor. -/
private theorem mapWordIso_identity (F : S.toDualitySignature.FreeRigid ⥤ C) [F.Monoidal]
    (X : RigidObject S.Color) :
    DualitySignature.FreeRigid.mapWordIso (F ⋙ 𝟭 C) X =
      DualitySignature.FreeRigid.mapWordIso F X := by
  have he : (fun c : S.Color => F.rightUnitor.app (DualitySignature.FreeRigid.of c)) =
      (fun c => Iso.refl (F.obj (DualitySignature.FreeRigid.of c))) := by
    funext c
    apply Iso.ext
    simp only [Iso.app_hom, Functor.rightUnitor_hom_app, Iso.refl_hom]
  have hx : F.rightUnitor.app (⟨X⟩ : S.toDualitySignature.FreeRigid) =
      Iso.refl (F.obj (⟨X⟩ : S.toDualitySignature.FreeRigid)) := by
    apply Iso.ext
    simp only [Iso.app_hom, Functor.rightUnitor_hom_app, Iso.refl_hom]
  have h := DualitySignature.FreeRigid.evalIso_app (S := S.toDualitySignature)
    F.rightUnitor X
  rw [he, hx] at h
  have h0 : Iso.refl (RigidObject.eval
      (fun c : S.Color => F.obj (DualitySignature.FreeRigid.of c)) X) =
      (DualitySignature.FreeRigid.mapWordIso (F ⋙ 𝟭 C) X).symm ≪≫
        Iso.refl (F.obj (⟨X⟩ : S.toDualitySignature.FreeRigid)) ≪≫
          DualitySignature.FreeRigid.mapWordIso F X := by
    simpa only [Functor.comp_obj, Functor.id_obj, RigidObject.evalIso_refl] using h
  have h' := congrArg (fun δ =>
    DualitySignature.FreeRigid.mapWordIso (F ⋙ 𝟭 C) X ≪≫ δ) h0
  have h'' : DualitySignature.FreeRigid.mapWordIso (F ⋙ 𝟭 C) X ≪≫ Iso.refl _ =
      Iso.refl _ ≪≫ DualitySignature.FreeRigid.mapWordIso F X := by
    simpa only [← Iso.trans_assoc, Iso.self_symm_id, Functor.comp_obj,
      Functor.id_obj, Iso.refl_trans] using h'
  exact (Iso.trans_refl (DualitySignature.FreeRigid.mapWordIso (F ⋙ 𝟭 C) X)).symm.trans
    (h''.trans (Iso.refl_trans (DualitySignature.FreeRigid.mapWordIso F X)))

/-- The actual interpreted-word comparison for identity transport is the identity. -/
theorem interpretedWordComparison_identity (I : S.couponSignature.Interpretation C)
    (a : List (RibbonPort S.Color)) :
    interpretedWordComparison I (𝟭 C) a =
      Iso.refl (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c)
        (S.wordObject a)) := by
  have hi : colorComparison I (𝟭 C) = I.evaluationColor := by
    funext c
    apply Iso.ext
    rw [colorComparison_hom, Functor.id_map]
  have hm : (𝟭 C).mapIso (eqToIso (I.ribbonEvaluation_obj_mk (S.wordObject a))) =
      eqToIso (I.ribbonEvaluation_obj_mk (S.wordObject a)) := by
    apply Iso.ext
    rw [Functor.mapIso_hom, Functor.id_map]
  have hf : (formalComparison I (𝟭 C) (S.wordObject a)).hom =
      (eqToIso (I.ribbonEvaluation_obj_mk (S.wordObject a))).hom := by
    rw [formalComparison_hom, mapWordIso_identity, hi]
    have h := congrArg Iso.hom
      (I.ribbonEvaluation_mapWordIso_trans_evalIso_evaluationColor (S.wordObject a))
    simpa only [Iso.trans_hom] using h
  apply Iso.ext
  rw [interpretedWordComparison_hom, hf, hm, Iso.refl_hom]
  exact (eqToIso (I.ribbonEvaluation_obj_mk (S.wordObject a))).inv_hom_id

/-- The actual identity interpretation morphism, with the original specified colour iso. -/
def identityCouponCoherence (I : S.couponSignature.Interpretation C) :
    transportedInterpretation I (𝟭 C) ⟶ I := by
  let hC : ∀ c : S.Color, (transportedInterpretation I (𝟭 C)).obj c = I.obj c := by
    intro c
    simp only [transportedInterpretation_obj, Functor.id_obj]
  refine ⟨fun c => eqToIso (hC c), ?_⟩
  intro g
  rw [RigidObject.evalIso_eqToIso, RigidObject.evalIso_eqToIso,
    transportedInterpretation_coupon]
  simp only [interpretedWordComparison_identity, Functor.id_map, Functor.id_obj,
    Iso.refl_inv, Iso.refl_hom, eqToIso.hom, Category.id_comp, Category.comp_id,
    Category.assoc]
  let eS : RigidObject.eval (transportedInterpretation I (𝟭 C)).obj
      (S.couponSignature.src g) = RigidObject.eval I.obj (S.couponSignature.src g) :=
    congrArg (fun f => RigidObject.eval f (S.couponSignature.src g))
      (funext hC)
  let eT : RigidObject.eval (transportedInterpretation I (𝟭 C)).obj
      (S.couponSignature.tgt g) = RigidObject.eval I.obj (S.couponSignature.tgt g) :=
    congrArg (fun f => RigidObject.eval f (S.couponSignature.tgt g))
      (funext hC)
  change eqToHom eS ≫ I.coupon g ≫ (eqToIso eT).inv ≫ (eqToIso eT).hom =
    eqToHom eS ≫ I.coupon g
  rw [Iso.inv_hom_id, Category.comp_id]

end

end TauCeti.RibbonSignature.TargetFunctoriality
