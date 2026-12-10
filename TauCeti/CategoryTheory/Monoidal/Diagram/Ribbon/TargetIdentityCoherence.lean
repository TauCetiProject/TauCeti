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

/-- Identity transport has the canonical equality comparison on every formal rigid object. -/
@[simp]
theorem formalComparison_id_hom (I : S.couponSignature.Interpretation C)
    (X : RigidObject S.Color) :
    (formalComparison I (𝟭 C) X).hom =
      (eqToIso (I.ribbonEvaluation_obj_mk X)).hom := by
  have hi : colorComparison I (𝟭 C) = I.evaluationColor := by
    funext c
    apply Iso.ext
    rw [colorComparison_hom, Functor.id_map]
  rw [formalComparison_hom, DualitySignature.FreeRigid.mapWordIso_comp_id, hi]
  simpa only [Iso.trans_hom] using congrArg Iso.hom
    (I.ribbonEvaluation_mapWordIso_trans_evalIso_evaluationColor X)

/-- The actual interpreted-word comparison for identity transport is the identity. -/
@[simp]
theorem interpretedWordComparison_identity (I : S.couponSignature.Interpretation C)
    (a : List (RibbonPort S.Color)) :
    interpretedWordComparison I (𝟭 C) a =
      Iso.refl (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c)
        (S.wordObject a)) := by
  have hm : (𝟭 C).mapIso (eqToIso (I.ribbonEvaluation_obj_mk (S.wordObject a))) =
      eqToIso (I.ribbonEvaluation_obj_mk (S.wordObject a)) := by
    apply Iso.ext
    rw [Functor.mapIso_hom, Functor.id_map]
  apply Iso.ext
  rw [interpretedWordComparison_hom, formalComparison_id_hom, hm, Iso.refl_hom]
  exact (eqToIso (I.ribbonEvaluation_obj_mk (S.wordObject a))).inv_hom_id

/-- The actual identity interpretation morphism, with the original specified colour iso. -/
def transportedInterpretationIdHom (I : S.couponSignature.Interpretation C) :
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
  -- The signature source/target unfold to the same word objects used by these local casts.
  change eqToHom eS ≫ I.coupon g ≫ (eqToIso eT).inv ≫ (eqToIso eT).hom =
    eqToHom eS ≫ I.coupon g
  rw [Iso.inv_hom_id, Category.comp_id]

end

end TauCeti.RibbonSignature.TargetFunctoriality
