/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Diagram.RigidObject.Naturality

/-!
# Normalization under rigid substitution

A substitution `F : α → RigidObject β` replaces each generator of a formal rigid object by a formal
rigid object. On winding words it is `WindingWord.subst`, and `RigidObject.normalize_subst`
identifies the normalization of `X.subst F` with the substitution of the normalizations of the
replacing objects into the normalization of `X`. This file lifts that word-level identity to the
normalization comparison isomorphisms of `RigidObject.normalizeIso`.

The substitution comparison `WindingWord.evalSubstIso` evaluates each replacing word at the integer
dual level of its occurrence. Its compatibility with duality is the main step: with respect to the
nested pairings of `WindingWord.rightDualExactPairing`, the mate of its inverse at a word `L` is the
comparison at `L.rightDual`, and dually for left duals. Its inputs are the analogous mate
identities for the level comparisons `WindingWord.evalDualPowIso`
(`TauCeti.WindingWord.rightMate_evalDualPowIso_inv`, in the file on nested pairings).

## Main results

* `TauCeti.WindingWord.rightMate_evalSubstIso_inv` and
  `TauCeti.WindingWord.leftMate_evalSubstIso_inv`: substitution is compatible with the nested
  right and left pairings.
* `TauCeti.WindingWord.evalRightDualIso_hom_comp_evalSubstIso_hom` and
  `TauCeti.WindingWord.evalLeftDualIso_hom_comp_evalSubstIso_hom`: the substitution comparison
  commutes with the comparisons between chosen duals and dual words.
* `TauCeti.RigidObject.normalizeIso_subst`: normalization commutes with substitution, with the
  component forms `TauCeti.RigidObject.normalizeIso_subst_hom` and
  `TauCeti.RigidObject.normalizeIso_subst_inv`.

The winding convention follows Joyal and Street, *Planar diagrams and tensor algebra*, §2.
-/

public section

open CategoryTheory MonoidalCategory

universe v u w w'

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

namespace WindingWord

variable {α : Type w} {β : Type w'}

open ExactPairing

/-- Substitution is compatible with the nested pairings: with respect to them, the mate of the
inverse substitution comparison of `L` is the substitution comparison of `L.rightDual`. -/
theorem rightMate_evalSubstIso_inv (g : β → C) (F : α → WindingWord β) (L : WindingWord α) :
    rightMate (rightDualExactPairing (fun a ↦ eval g (F a)) L)
        (rightDualExactPairing g (subst F L)) (evalSubstIso g F L).inv =
      eqToHom (congrArg (eval g) (subst_rightDual F L).symm) ≫
        (evalSubstIso g F (rightDual L)).hom := by
  induction L with
  | nil =>
    rw [rightMate_rightDualExactPairing_congr _ g (subst_nil F), rightDualExactPairing_nil,
      rightDualExactPairing_nil, dcongr_arg (fun L ↦ (evalSubstIso g F L).hom) rightDual_nil]
    -- The unfolded pairings of the empty word pair `𝟙_ C`, which is `eval _ []` only by unfolding
    -- `eval`, so the mate lemmas and `eqToHom_refl` are rewritten with `erw`.
    erw [rightMate_exactPairingCongrRight_left, rightMate_exactPairingCongrRight_right]
    simp only [evalSubstIso_nil, eqToIso.inv, eqToIso.hom, eqToHom_trans, Category.assoc]
    erw [eqToHom_refl, rightMate_id]
    simp
  | cons p L ih =>
    have hs : (evalSubstIso g F (p :: L)).inv ≫ eqToHom (congrArg (eval g) (subst_cons F p L)) =
        ((evalDualPowIso g p.2 (F p.1)).inv ⊗ₘ (evalSubstIso g F L).inv) ≫
          (evalAppendIso g (dualPow p.2 (F p.1)) (subst F L)).inv := by
      simp
    rw [rightMate_rightDualExactPairing_congr _ g (subst_cons F p L), hs,
      rightDualExactPairing_cons]
    -- The unfolded pairing of `p :: L` has left member `iteratedDual _ _ ⊗ eval _ L`, which is
    -- `eval _ (p :: L)` only by unfolding `eval`; the mate lemmas, and below the components of
    -- `whiskerLeftIso` and the singleton comparison, are therefore rewritten with `erw`.
    erw [rightMate_exactPairingCongrRight_left]
    erw [comp_rightMate (pY := @ExactPairing.tensor C _ _ _ _ _ _
      (rightDualExactPairing g (dualPow p.2 (F p.1))) (rightDualExactPairing g (subst F L))),
      rightMate_evalAppendIso_inv, rightMate_tensorHom, ih, rightMate_evalDualPowIso_inv]
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine (Iso.comp_inv_eq _).mpr ?_
    simp only [Iso.trans_hom, eqToIso.hom]
    rw [Category.assoc, evalAppendIso_hom_comp_eqToHom_comp_tensorHom_eqToHom_comp
      (hA := (subst_rightDual F L).symm) (hB := (dualPow_add_one _ _).symm),
      dcongr_arg (fun L ↦ (evalSubstIso g F L).hom) (rightDual_cons p L)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [evalSubstIso_hom_evalAppendIso_hom_assoc]
    erw [whiskerLeftIso_hom, tensorHom_comp_whiskerLeft,
      evalSubstIso_singleton_hom_comp_rightUnitor_hom]
    rw [evalAppendIso_hom_comp_tensorHom_eqToHom_comp (hB := by simp)]
    simp only [eqToHom_trans_assoc]

/-- The substitution comparison commutes with the comparisons between chosen right duals and right
dual words: on chosen right duals it acts by the adjoint mate of its inverse. -/
@[reassoc]
theorem evalRightDualIso_hom_comp_evalSubstIso_hom (g : β → C) (F : α → WindingWord β)
    (L : WindingWord α) :
    (evalRightDualIso g (subst F L)).hom ≫
        eqToHom (congrArg (eval g) (subst_rightDual F L).symm) ≫
        (evalSubstIso g F L.rightDual).hom =
      (evalSubstIso g F L).invᘁ ≫ (evalRightDualIso (fun a ↦ eval g (F a)) L).hom := by
  rw [← rightMate_evalSubstIso_inv, evalRightDualIso_eq_rightDualIso,
    evalRightDualIso_eq_rightDualIso, rightDualIso_hom, rightDualIso_hom,
    rightAdjointMate_eq_rightMate, ← comp_rightMate, ← comp_rightMate, Category.comp_id,
    Category.id_comp]

/-- The mate of the substitution comparison, with the nested pairings exchanged, is the inverse
substitution comparison of the right dual word. -/
theorem rightMate_evalSubstIso_hom (g : β → C) (F : α → WindingWord β) (L : WindingWord α) :
    rightMate (rightDualExactPairing g (subst F L))
        (rightDualExactPairing (fun a ↦ eval g (F a)) L) (evalSubstIso g F L).hom =
      (evalSubstIso g F (rightDual L)).inv ≫
        eqToHom (congrArg (eval g) (subst_rightDual F L)) := by
  have key := comp_rightMate (rightDualExactPairing (fun a ↦ eval g (F a)) L)
    (rightDualExactPairing g (subst F L)) (rightDualExactPairing (fun a ↦ eval g (F a)) L)
    (evalSubstIso g F L).inv (evalSubstIso g F L).hom
  rw [Iso.inv_hom_id, rightMate_id, rightMate_evalSubstIso_inv, ← Category.assoc,
    ← Iso.comp_inv_eq, Category.id_comp] at key
  exact (comp_eqToHom_iff _ _ _).mp key.symm

/-- Substitution is compatible with the nested left pairings: with respect to them, the left mate
of the inverse substitution comparison of `L` is the substitution comparison of `L.leftDual`. -/
theorem leftMate_evalSubstIso_inv (g : β → C) (F : α → WindingWord β) (L : WindingWord α) :
    leftMate (leftDualExactPairing (fun a ↦ eval g (F a)) L)
        (leftDualExactPairing g (subst F L)) (evalSubstIso g F L).inv =
      eqToHom (congrArg (eval g) (subst_leftDual F L).symm) ≫
        (evalSubstIso g F (leftDual L)).hom := by
  refine (congrArg (leftMate _ _) ?_).trans (leftMate_rightMate _ _ _)
  symm
  have h₁ := comp_rightMate (leftDualExactPairing g (subst F L))
    (rightDualExactPairing g (leftDual (subst F L))) (leftDualExactPairing (fun a ↦ eval g (F a)) L)
    (𝟙 _) (eqToHom (congrArg (eval g) (subst_leftDual F L).symm) ≫
      (evalSubstIso g F (leftDual L)).hom)
  have h₂ := comp_rightMate (rightDualExactPairing g (leftDual (subst F L)))
    (rightDualExactPairing (fun a ↦ eval g (F a)) (leftDual L))
    (leftDualExactPairing (fun a ↦ eval g (F a)) L)
    (eqToHom (congrArg (eval g) (subst_leftDual F L).symm) ≫
      (evalSubstIso g F (leftDual L)).hom) (𝟙 _)
  rw [Category.id_comp] at h₁
  rw [Category.comp_id] at h₂
  rw [h₁, h₂, rightMate_leftDualExactPairing_id, rightMate_rightDualExactPairing_leftDual_id,
    rightMate_rightDualExactPairing_eqToHom_comp (hA := (subst_leftDual F L).symm),
    rightMate_evalSubstIso_hom,
    dcongr_arg (fun L ↦ (evalSubstIso g F L).inv) (rightDual_leftDual L)]
  simp

/-- The substitution comparison commutes with the comparisons between chosen left duals and left
dual words: on chosen left duals it acts by the left adjoint mate of its inverse. -/
@[reassoc]
theorem evalLeftDualIso_hom_comp_evalSubstIso_hom (g : β → C) (F : α → WindingWord β)
    (L : WindingWord α) :
    (evalLeftDualIso g (subst F L)).hom ≫
        eqToHom (congrArg (eval g) (subst_leftDual F L).symm) ≫
        (evalSubstIso g F L.leftDual).hom =
      (ᘁ(evalSubstIso g F L).inv) ≫ (evalLeftDualIso (fun a ↦ eval g (F a)) L).hom := by
  rw [← leftMate_evalSubstIso_inv, evalLeftDualIso_eq_leftDualIso,
    evalLeftDualIso_eq_leftDualIso, ExactPairing.leftDualIso_hom, ExactPairing.leftDualIso_hom,
    leftAdjointMate_eq_leftMate, ← ExactPairing.comp_leftMate, ← ExactPairing.comp_leftMate,
    Category.comp_id, Category.id_comp]

end WindingWord

namespace RigidObject

variable {α : Type w} {β : Type w'}

/-- The `of` case of `normalizeIso_subst_hom`. -/
private theorem normalizeIso_subst_hom_of (g : β → C) (F : α → RigidObject β) (a : α) :
    (normalizeIso g ((of a).subst F)).hom ≫
        eqToHom (congrArg (WindingWord.eval g) (normalize_subst F (of a))) ≫
        (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) (of a).normalize).hom =
      eqToHom (eval_subst g F (of a)) ≫ (normalizeIso (fun a ↦ eval g (F a)) (of a)).hom ≫
        (WindingWord.evalIso (fun a ↦ normalizeIso g (F a)) (of a).normalize).hom := by
  rw [WindingWord.evalIso_hom_congr _ (normalize_of a),
    dcongr_arg (fun L ↦ (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) L).hom)
      (normalize_of a)]
  -- `(of a).subst F` is `F a` by `subst_of`, but rewriting it with `rw` would break the types of
  -- the transports that follow, whose endpoints mention `(of a).subst F`; `change` restates the
  -- first factor at the unfolded spelling instead.
  change (normalizeIso g (F a)).hom ≫ _ = _
  rw [WindingWord.evalSubstIso_singleton_hom, WindingWord.evalDualPowIso_zero]
  simp only [normalizeIso_of, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    WindingWord.evalIso_cons, WindingWord.evalIso_nil, Category.assoc, eqToHom_trans_assoc,
    iteratedDualMapIso_zero]
  dsimp only [eval_of, WindingWord.eval_cons, WindingWord.eval_nil, iteratedDual_zero]
  -- The evaluation of the singleton word `[(a, 0)]` is a tensor product with `𝟙_ C` only up to
  -- unfolding `eval` and `iteratedDual`, so these rewrites need default transparency.
  erw [tensorIso_hom, Iso.refl_hom, tensorHom_id]
  rw [Category.assoc]
  erw [eqToHom_trans_assoc]
  erw [eqToHom_refl, Category.id_comp]
  erw [eqToHom_refl, Category.id_comp]
  erw [eqToHom_refl, Category.id_comp]
  erw [eqToHom_refl, Category.id_comp]
  rw [← rightUnitor_inv_naturality_assoc]

/-- The `unit` case of `normalizeIso_subst_hom`. -/
private theorem normalizeIso_subst_hom_unit (g : β → C) (F : α → RigidObject β) :
    (normalizeIso g ((unit : RigidObject α).subst F)).hom ≫
        eqToHom (congrArg (WindingWord.eval g) (normalize_subst F (unit : RigidObject α))) ≫
        (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize)
          (unit : RigidObject α).normalize).hom =
      eqToHom (eval_subst g F (unit : RigidObject α)) ≫
        (normalizeIso (fun a ↦ eval g (F a)) (unit : RigidObject α)).hom ≫
        (WindingWord.evalIso (fun a ↦ normalizeIso g (F a))
          (unit : RigidObject α).normalize).hom := by
  rw [WindingWord.evalIso_hom_congr _ normalize_unit,
    dcongr_arg (fun L ↦ (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) L).hom)
      normalize_unit]
  simp only [normalizeIso_unit, eqToIso.hom, WindingWord.evalSubstIso_nil,
    WindingWord.evalIso_nil, Iso.refl_hom]
  -- `unit.subst F` is `unit` by `subst_unit`, but rewriting it with `rw` would break the types of
  -- the transports that follow, whose endpoints mention `unit.subst F`; `change` restates the
  -- first factor at the unfolded spelling instead.
  change (normalizeIso g .unit).hom ≫ _ = _
  rw [normalizeIso_unit, eqToIso.hom]
  simp only [eqToHom_trans_assoc, eqToHom_trans]
  -- The identity on the right is typed at `eval (fun a ↦ eval g (F a)) []`, while its neighbours
  -- see it at the definitionally equal `eval (fun a ↦ eval g (F a).normalize) []`, so `simp`
  -- cannot remove it; the transports are merged and the identity dropped as a term.
  exact (eqToHom_trans _ _).trans ((eqToHom_trans _ _).symm.trans
    (congrArg (eqToHom _ ≫ ·) (Category.id_comp _).symm))

/-- The `tensor` case of `normalizeIso_subst_hom`. -/
private theorem normalizeIso_subst_hom_tensor (g : β → C) (F : α → RigidObject β)
    (X Y : RigidObject α)
    (ihX : (normalizeIso g (X.subst F)).hom ≫
        eqToHom (congrArg (WindingWord.eval g) (normalize_subst F X)) ≫
        (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) X.normalize).hom =
      eqToHom (eval_subst g F X) ≫ (normalizeIso (fun a ↦ eval g (F a)) X).hom ≫
        (WindingWord.evalIso (fun a ↦ normalizeIso g (F a)) X.normalize).hom)
    (ihY : (normalizeIso g (Y.subst F)).hom ≫
        eqToHom (congrArg (WindingWord.eval g) (normalize_subst F Y)) ≫
        (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) Y.normalize).hom =
      eqToHom (eval_subst g F Y) ≫ (normalizeIso (fun a ↦ eval g (F a)) Y).hom ≫
        (WindingWord.evalIso (fun a ↦ normalizeIso g (F a)) Y.normalize).hom) :
    (normalizeIso g ((X.tensor Y).subst F)).hom ≫
        eqToHom (congrArg (WindingWord.eval g) (normalize_subst F (X.tensor Y))) ≫
        (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) (X.tensor Y).normalize).hom =
      eqToHom (eval_subst g F (X.tensor Y)) ≫
        (normalizeIso (fun a ↦ eval g (F a)) (X.tensor Y)).hom ≫
        (WindingWord.evalIso (fun a ↦ normalizeIso g (F a)) (X.tensor Y).normalize).hom := by
  -- `(X.tensor Y).subst F` and its evaluation unfold to tensor products only definitionally;
  -- restating the goal (and the types of the transports) at the unfolded spelling lets
  -- `normalizeIso_tensor` and the induction hypotheses be rewritten.
  change (normalizeIso g ((subst F X).tensor (subst F Y))).hom ≫
      eqToHom (congrArg (WindingWord.eval g) (id (normalize_subst F (X.tensor Y)) :
        ((subst F X).tensor (subst F Y)).normalize = _)) ≫ _ =
    eqToHom (id (eval_subst g F (X.tensor Y)) :
      eval g (subst F X) ⊗ eval g (subst F Y) = _ ⊗ _) ≫ _
  rw [normalizeIso_tensor, normalizeIso_tensor,
    WindingWord.evalIso_hom_congr _ (normalize_tensor X Y),
    dcongr_arg (fun L ↦ (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) L).hom)
      (normalize_tensor X Y)]
  have hs := WindingWord.evalSubstIso_hom_evalAppendIso_hom g (fun a ↦ (F a).normalize) X.normalize
    Y.normalize
  rw [← Iso.eq_comp_inv] at hs
  dsimp only [eval_tensor]
  simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom, eqToIso.hom, Category.assoc,
    eqToHom_trans_assoc, hs, eqToHom_refl, Category.id_comp]
  rw [WindingWord.evalAppendIso_inv_comp_eqToHom_comp_hom_assoc
      (hA := normalize_subst F X) (hB := normalize_subst F Y), tensorHom_comp_tensorHom_assoc,
    ← WindingWord.evalAppendIso_inv_naturality_assoc,
    tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, ihX, ihY]
  simp only [← tensorHom_comp_tensorHom_assoc, eqToHom_tensorHom_eqToHom]

/-- An instance of `normalizeIso_subst_hom` gives the corresponding equation of inverses; the
dual cases use it for their induction hypothesis. -/
private theorem normalizeIso_subst_inv_of_hom (g : β → C) (F : α → RigidObject β)
    (X : RigidObject α)
    (ih : (normalizeIso g (X.subst F)).hom ≫
        eqToHom (congrArg (WindingWord.eval g) (normalize_subst F X)) ≫
        (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) X.normalize).hom =
      eqToHom (eval_subst g F X) ≫ (normalizeIso (fun a ↦ eval g (F a)) X).hom ≫
        (WindingWord.evalIso (fun a ↦ normalizeIso g (F a)) X.normalize).hom) :
    (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) X.normalize).inv ≫
        eqToHom (congrArg (WindingWord.eval g) (normalize_subst F X)).symm ≫
        (normalizeIso g (X.subst F)).inv =
      (WindingWord.evalIso (fun a ↦ normalizeIso g (F a)) X.normalize).inv ≫
        (normalizeIso (fun a ↦ eval g (F a)) X).inv ≫ eqToHom (eval_subst g F X).symm := by
  simpa only [Iso.trans_inv, eqToIso.inv, Category.assoc] using
    congrArg Iso.inv (Iso.ext ih : normalizeIso g (X.subst F) ≪≫
      eqToIso (congrArg (WindingWord.eval g) (normalize_subst F X)) ≪≫
      WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) X.normalize =
    eqToIso (eval_subst g F X) ≪≫ normalizeIso (fun a ↦ eval g (F a)) X ≪≫
      WindingWord.evalIso (fun a ↦ normalizeIso g (F a)) X.normalize)

/-- The `rightDual` case of `normalizeIso_subst_hom`. -/
private theorem normalizeIso_subst_hom_rightDual (g : β → C) (F : α → RigidObject β)
    (X : RigidObject α)
    (ih : (normalizeIso g (X.subst F)).hom ≫
        eqToHom (congrArg (WindingWord.eval g) (normalize_subst F X)) ≫
        (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) X.normalize).hom =
      eqToHom (eval_subst g F X) ≫ (normalizeIso (fun a ↦ eval g (F a)) X).hom ≫
        (WindingWord.evalIso (fun a ↦ normalizeIso g (F a)) X.normalize).hom) :
    (normalizeIso g (X.rightDual.subst F)).hom ≫
        eqToHom (congrArg (WindingWord.eval g) (normalize_subst F X.rightDual)) ≫
        (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) X.rightDual.normalize).hom =
      eqToHom (eval_subst g F X.rightDual) ≫ (normalizeIso (fun a ↦ eval g (F a)) X.rightDual).hom ≫
        (WindingWord.evalIso (fun a ↦ normalizeIso g (F a)) X.rightDual.normalize).hom := by
  have h := normalizeIso_subst_inv_of_hom g F X ih
  -- As in the tensor case, `X.rightDual.subst F` unfolds to `(X.subst F).rightDual` only
  -- definitionally, so the goal is restated at that spelling before rewriting.
  change (normalizeIso g (subst F X).rightDual).hom ≫
      eqToHom (congrArg (WindingWord.eval g) (id (normalize_subst F X.rightDual) :
        (subst F X).rightDual.normalize = _)) ≫ _ =
    eqToHom (id (eval_subst g F X.rightDual) : (eval g (subst F X))ᘁ = _) ≫ _
  rw [normalizeIso_rightDual, normalizeIso_rightDual,
    WindingWord.evalIso_hom_congr _ (normalize_rightDual X),
    dcongr_arg (fun L ↦ (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) L).hom)
      (normalize_rightDual X)]
  dsimp only [eval_rightDual]
  simp only [Iso.trans_hom, Iso.rightAdjointMate_hom, Iso.symm_hom, eqToIso.hom,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]
  rw [dcongr_arg (fun L ↦ (WindingWord.evalRightDualIso g L).hom) (normalize_subst F X)]
  simp only [eqToHom_trans_assoc, Category.assoc]
  rw [WindingWord.evalRightDualIso_hom_comp_evalSubstIso_hom_assoc,
    WindingWord.evalRightDualIso_hom_naturality_assoc,
    ← eqToHom_rightAdjointMate (congrArg (WindingWord.eval g) (normalize_subst F X)).symm,
    ← comp_rightAdjointMate_assoc, ← comp_rightAdjointMate_assoc, h,
    comp_rightAdjointMate_assoc, comp_rightAdjointMate_assoc, eqToHom_rightAdjointMate]

/-- The `leftDual` case of `normalizeIso_subst_hom`. -/
private theorem normalizeIso_subst_hom_leftDual (g : β → C) (F : α → RigidObject β)
    (X : RigidObject α)
    (ih : (normalizeIso g (X.subst F)).hom ≫
        eqToHom (congrArg (WindingWord.eval g) (normalize_subst F X)) ≫
        (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) X.normalize).hom =
      eqToHom (eval_subst g F X) ≫ (normalizeIso (fun a ↦ eval g (F a)) X).hom ≫
        (WindingWord.evalIso (fun a ↦ normalizeIso g (F a)) X.normalize).hom) :
    (normalizeIso g (X.leftDual.subst F)).hom ≫
        eqToHom (congrArg (WindingWord.eval g) (normalize_subst F X.leftDual)) ≫
        (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) X.leftDual.normalize).hom =
      eqToHom (eval_subst g F X.leftDual) ≫ (normalizeIso (fun a ↦ eval g (F a)) X.leftDual).hom ≫
        (WindingWord.evalIso (fun a ↦ normalizeIso g (F a)) X.leftDual.normalize).hom := by
  have h := normalizeIso_subst_inv_of_hom g F X ih
  -- As in the right dual case, restate the goal at the unfolded spelling of the substitution.
  change (normalizeIso g (subst F X).leftDual).hom ≫
      eqToHom (congrArg (WindingWord.eval g) (id (normalize_subst F X.leftDual) :
        (subst F X).leftDual.normalize = _)) ≫ _ =
    eqToHom (id (eval_subst g F X.leftDual) : (ᘁ(eval g (subst F X)) : C) = _) ≫ _
  rw [normalizeIso_leftDual, normalizeIso_leftDual,
    WindingWord.evalIso_hom_congr _ (normalize_leftDual X),
    dcongr_arg (fun L ↦ (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) L).hom)
      (normalize_leftDual X)]
  dsimp only [eval_leftDual]
  simp only [Iso.trans_hom, Iso.leftAdjointMate_hom, Iso.symm_hom, eqToIso.hom,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]
  rw [dcongr_arg (fun L ↦ (WindingWord.evalLeftDualIso g L).hom) (normalize_subst F X)]
  simp only [eqToHom_trans_assoc, Category.assoc]
  rw [WindingWord.evalLeftDualIso_hom_comp_evalSubstIso_hom_assoc,
    WindingWord.evalLeftDualIso_hom_naturality_assoc,
    ← eqToHom_leftAdjointMate (congrArg (WindingWord.eval g) (normalize_subst F X)).symm,
    ← comp_leftAdjointMate_assoc, ← comp_leftAdjointMate_assoc, h,
    comp_leftAdjointMate_assoc, comp_leftAdjointMate_assoc, eqToHom_leftAdjointMate]

/-- Normalization commutes with substitution. For `F : α → RigidObject β`, the normalization of
`X.subst F`, followed by `normalize_subst` and the word-level substitution comparison
`WindingWord.evalSubstIso`, is the identification `eval_subst`, followed by the normalization of
`X` at the evaluated replacing objects and the normalizations of the replacing objects. -/
@[reassoc]
theorem normalizeIso_subst_hom (g : β → C) (F : α → RigidObject β) (X : RigidObject α) :
    (normalizeIso g (X.subst F)).hom ≫
        eqToHom (congrArg (WindingWord.eval g) (normalize_subst F X)) ≫
        (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) X.normalize).hom =
      eqToHom (eval_subst g F X) ≫ (normalizeIso (fun a ↦ eval g (F a)) X).hom ≫
        (WindingWord.evalIso (fun a ↦ normalizeIso g (F a)) X.normalize).hom := by
  induction X with
  | of a => exact normalizeIso_subst_hom_of g F a
  | unit => exact normalizeIso_subst_hom_unit g F
  | tensor X Y ihX ihY => exact normalizeIso_subst_hom_tensor g F X Y ihX ihY
  | rightDual X ih => exact normalizeIso_subst_hom_rightDual g F X ih
  | leftDual X ih => exact normalizeIso_subst_hom_leftDual g F X ih

/-- Normalization commutes with substitution, as an equation of isomorphisms: the normalization of
`X.subst F`, followed by `normalize_subst` and the word-level substitution comparison
`WindingWord.evalSubstIso`, is the identification `eval_subst`, followed by the normalization of
`X` at the evaluated replacing objects and the normalizations of the replacing objects. -/
theorem normalizeIso_subst (g : β → C) (F : α → RigidObject β) (X : RigidObject α) :
    normalizeIso g (X.subst F) ≪≫
        eqToIso (congrArg (WindingWord.eval g) (normalize_subst F X)) ≪≫
        WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) X.normalize =
      eqToIso (eval_subst g F X) ≪≫ normalizeIso (fun a ↦ eval g (F a)) X ≪≫
        WindingWord.evalIso (fun a ↦ normalizeIso g (F a)) X.normalize :=
  Iso.ext (normalizeIso_subst_hom g F X)

/-- Normalization commutes with substitution, for the inverse normalization comparisons. -/
@[reassoc]
theorem normalizeIso_subst_inv (g : β → C) (F : α → RigidObject β) (X : RigidObject α) :
    (WindingWord.evalSubstIso g (fun a ↦ (F a).normalize) X.normalize).inv ≫
        eqToHom (congrArg (WindingWord.eval g) (normalize_subst F X)).symm ≫
        (normalizeIso g (X.subst F)).inv =
      (WindingWord.evalIso (fun a ↦ normalizeIso g (F a)) X.normalize).inv ≫
        (normalizeIso (fun a ↦ eval g (F a)) X).inv ≫ eqToHom (eval_subst g F X).symm :=
  normalizeIso_subst_inv_of_hom g F X (normalizeIso_subst_hom g F X)

end RigidObject

end TauCeti
