/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Diagram.Ribbon.TargetFunctoriality

/-! Tensor compatibility for interpreted ribbon words under monoidal target transport. -/

public section

open CategoryTheory MonoidalCategory

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace TauCeti.RibbonSignature.TargetFunctoriality

variable {S : RibbonSignature}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [BalancedCategory C] [PivotalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RigidCategory D]
  [BraidedCategory D] [BalancedCategory D] [PivotalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [RigidCategory E]
  [BraidedCategory E] [BalancedCategory E] [PivotalCategory E]

noncomputable section

omit [BraidedCategory D] [BalancedCategory D] [PivotalCategory D] in
/-- The tensor step keeps H's native inverse tensorator and actual evaluator casts. -/
theorem interpretedWordComparison_tensor_hom
    (I : S.couponSignature.Interpretation C) (H : C ⥤ D) [H.Monoidal]
    (p q : RibbonPort S.Color) (a : List (RibbonPort S.Color)) :
    (interpretedWordComparison I H (p :: q :: a)).hom =
      Functor.OplaxMonoidal.δ H
        (RigidObject.eval I.obj p.object) (RigidObject.eval I.obj (S.wordObject (q :: a))) ≫
      ((interpretedWordComparison I H [p]).hom ⊗ₘ
        (interpretedWordComparison I H (q :: a)).hom) := by
  let X := p.object
  let Y := S.wordObject (q :: a)
  let hX := I.ribbonEvaluation_obj_mk X
  let hY := I.ribbonEvaluation_obj_mk Y
  let hXY := I.ribbonEvaluation_obj_mk (X.tensor Y)
  let hT := I.ribbonEvaluation_obj_tensor
    (⟨X⟩ : S.toDualitySignature.FreeRigid) (⟨Y⟩ : S.toDualitySignature.FreeRigid)
  have hc : eqToHom hXY.symm ≫ eqToHom hT =
      (eqToHom hX.symm ⊗ₘ eqToHom hY.symm) :=
    TauCeti.eqToHom_tensor_conjugate hT hX hY hXY
  simp only [interpretedWordComparison_hom, RibbonSignature.wordObject_cons_cons,
    RibbonSignature.wordObject_singleton, Functor.mapIso_inv, eqToIso.inv]
  -- Expose the named endpoint equalities after unfolding the ordered-word comparisons.
  change H.map (eqToHom hXY.symm) ≫ (formalComparison I H (X.tensor Y)).hom =
    Functor.OplaxMonoidal.δ H (RigidObject.eval I.obj X) (RigidObject.eval I.obj Y) ≫
      ((H.map (eqToHom hX.symm) ≫ (formalComparison I H X).hom) ⊗ₘ
        (H.map (eqToHom hY.symm) ≫ (formalComparison I H Y).hom))
  rw [formalComparison_tensor_hom, Functor.OplaxMonoidal.comp_δ,
    DualitySignature.Interpretation.ribbonEvaluation_δ]
  simp only [Category.assoc]
  -- Use the same local cast proofs as hc; their proofs agree by proof irrelevance.
  change H.map (eqToHom hXY.symm) ≫ H.map (eqToHom hT) ≫
      Functor.OplaxMonoidal.δ H (I.ribbonEvaluation.obj ⟨X⟩)
        (I.ribbonEvaluation.obj ⟨Y⟩) ≫
      ((formalComparison I H X).hom ⊗ₘ (formalComparison I H Y).hom) =
    Functor.OplaxMonoidal.δ H (RigidObject.eval I.obj X) (RigidObject.eval I.obj Y) ≫
      ((H.map (eqToHom hX.symm) ≫ (formalComparison I H X).hom) ⊗ₘ
        (H.map (eqToHom hY.symm) ≫ (formalComparison I H Y).hom))
  have hm := congrArg (fun f => H.map f) hc
  rw [Functor.map_comp] at hm
  rw [← Category.assoc (H.map (eqToHom hXY.symm)) (H.map (eqToHom hT)) _, hm]
  have hn := Functor.OplaxMonoidal.δ_natural H (eqToHom hX.symm) (eqToHom hY.symm)
  have hn' := congrArg
    (fun f => f ≫ ((formalComparison I H X).hom ⊗ₘ (formalComparison I H Y).hom))
    hn.symm
  simpa only [RigidObject.eval_tensor, Category.assoc, tensorHom_comp_tensorHom] using hn'

end

end TauCeti.RibbonSignature.TargetFunctoriality
