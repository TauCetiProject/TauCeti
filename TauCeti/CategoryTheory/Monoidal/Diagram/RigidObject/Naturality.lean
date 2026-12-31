/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Diagram.RigidObject.Pairing

/-!
# Naturality of the normalization comparison in the generators

Let `C` be a rigid monoidal category and `f g : α → C` two assignments of objects to generators,
related by isomorphisms `e a : f a ≅ g a`. These extend letterwise to isomorphisms
`TauCeti.WindingWord.evalIso e L : eval f L ≅ eval g L` between the evaluations of every winding
word, the word-level counterpart of the extension `TauCeti.RigidObject.evalIso` to formal rigid
objects; the splitting of the evaluation of a concatenation is natural for them
(`TauCeti.WindingWord.evalAppendIso_hom_naturality`). This file shows that the comparisons
involving duals are natural as well:

* `TauCeti.WindingWord.rightMate_evalIso_inv` and `TauCeti.WindingWord.leftMate_evalIso_inv`:
  on a dual word, the extension is the mate of the inverse extension with respect to the nested
  pairings, so the nested cups and caps are respected;
* `TauCeti.WindingWord.evalRightDualIso_hom_naturality` and
  `TauCeti.WindingWord.evalLeftDualIso_hom_naturality`: the comparison of the chosen dual of an
  evaluated word with the evaluated dual word.

Consequently (`TauCeti.RigidObject.normalizeIso_hom_naturality`) the normalization comparison
`TauCeti.RigidObject.normalizeIso f X : eval f X ≅ eval f X.normalize` is natural in `f`: it
intertwines the extensions of `e` to the formal rigid object `X` and to its winding word.

## References

* A. Joyal and R. Street, *Planar diagrams and tensor algebra*, unpublished manuscript (1988), §2.
-/

public section

open CategoryTheory MonoidalCategory

universe v u w

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

namespace WindingWord

variable {α : Type w} {f g : α → C}

/-- The extension of isomorphisms to a right dual word is the mate of the inverse of the
extension to the word, with respect to the nested pairings. -/
theorem rightMate_evalIso_inv (e : ∀ a, f a ≅ g a) (L : WindingWord α) :
    ExactPairing.rightMate (rightDualExactPairing g L) (rightDualExactPairing f L)
      (evalIso e L).inv = (evalIso e L.rightDual).hom := by
  induction L with
  | nil =>
    rw [rightDualExactPairing_nil, rightDualExactPairing_nil]
    refine (ExactPairing.rightMate_exactPairingCongrRight _ _ _ _ _).trans ?_
    rw [evalIso_hom_congr e rightDual_nil]
    simp only [evalIso_nil, Iso.refl_inv, eqToIso.hom, eqToIso.inv, Iso.refl_hom]
    dsimp only [eval_nil]
    rw [ExactPairing.rightMate_id]
  | cons p L ih =>
    rw [rightDualExactPairing_cons, rightDualExactPairing_cons]
    -- The pairing's member `eval g (p :: L)` is a tensor product only by definition, so the
    -- objects of the transport lemma are given explicitly.
    refine (ExactPairing.rightMate_exactPairingCongrRight
      (X := iteratedDual p.2 (g p.1) ⊗ eval g L) (Y := iteratedDual p.2 (f p.1) ⊗ eval f L)
      _ _ _ _ _).trans ?_
    rw [evalIso_cons, tensorIso_inv, ExactPairing.rightMate_tensorHom, ih,
      rightMate_iteratedDualMapIso_inv, evalIso_hom_congr e (rightDual_cons p L), Iso.trans_hom,
      Iso.trans_inv, Category.assoc, reassoc_of% (evalAppendIso_singleton_hom_naturality e
        (rightDual L) (p.1, p.2 + 1)), Iso.hom_inv_id_assoc, eqToIso.hom, eqToIso.inv]

/-- The extension of isomorphisms to a left dual word is the left mate of the inverse of the
extension to the word, with respect to the nested pairings. -/
theorem leftMate_evalIso_inv (e : ∀ a, f a ≅ g a) (L : WindingWord α) :
    ExactPairing.leftMate (leftDualExactPairing g L) (leftDualExactPairing f L)
      (evalIso e L).inv = (evalIso e L.leftDual).hom := by
  induction L with
  | nil =>
    rw [leftDualExactPairing_nil, leftDualExactPairing_nil]
    refine (ExactPairing.leftMate_exactPairingCongrLeft _ _ _ _ _).trans ?_
    rw [evalIso_hom_congr e leftDual_nil]
    simp only [evalIso_nil, Iso.refl_inv, eqToIso.hom, eqToIso.inv, Iso.refl_hom]
    dsimp only [eval_nil]
    rw [ExactPairing.leftMate_id]
  | cons p L ih =>
    rw [leftDualExactPairing_cons, leftDualExactPairing_cons]
    -- The pairing's member `eval g (p :: L)` is a tensor product only by definition, so the
    -- objects of the transport lemma are given explicitly.
    refine (ExactPairing.leftMate_exactPairingCongrLeft
      (X := iteratedDual p.2 (g p.1) ⊗ eval g L) (Y := iteratedDual p.2 (f p.1) ⊗ eval f L)
      _ _ _ _ _).trans ?_
    rw [evalIso_cons, tensorIso_inv, ExactPairing.leftMate_tensorHom, ih,
      leftMate_iteratedDualMapIso_inv, evalIso_hom_congr e (leftDual_cons p L), Iso.trans_hom,
      Iso.trans_inv, Category.assoc, reassoc_of% (evalAppendIso_singleton_hom_naturality e
        (leftDual L) (p.1, p.2 - 1)), Iso.hom_inv_id_assoc, eqToIso.hom, eqToIso.inv]

/-- The comparison between the chosen right dual of an evaluated word and the evaluated right
dual word is natural in the generators: on the chosen duals, isomorphisms act by the adjoint mate
of the inverse. -/
@[reassoc]
theorem evalRightDualIso_hom_naturality (e : ∀ a, f a ≅ g a) (L : WindingWord α) :
    (evalRightDualIso f L).hom ≫ (evalIso e L.rightDual).hom =
      (evalIso e L).invᘁ ≫ (evalRightDualIso g L).hom := by
  rw [evalRightDualIso_eq_rightDualIso, evalRightDualIso_eq_rightDualIso, ← rightMate_evalIso_inv,
    rightAdjointMate_eq_rightMate]
  exact ExactPairing.rightDualIso_hom_comp_rightMate _ _ _ _ _

open ExactPairing in
/-- Splitting the reversed boundary after taking a right dual agrees with taking the mate
of the inverse splitting and reversing the two tensor factors. -/
@[reassoc]
theorem evalRightDualIso_hom_evalAppendIso_hom (f : α → C) (L M : WindingWord α) :
    (evalRightDualIso f (L ++ M)).hom ≫
        eqToHom (congrArg (eval f) (rightDual_append L M)) ≫
        (evalAppendIso f M.rightDual L.rightDual).hom =
      (evalAppendIso f L M).invᘁ ≫ (rightDualTensorIso _ _).hom ≫
        ((evalRightDualIso f M).hom ⊗ₘ (evalRightDualIso f L).hom) := by
  rw [← rightMate_evalAppendIso_inv, evalRightDualIso_eq_rightDualIso,
    evalRightDualIso_eq_rightDualIso, evalRightDualIso_eq_rightDualIso,
    rightAdjointMate_eq_rightMate, rightDualIso_hom_comp_rightMate HasRightDual.exact,
    ← tensorIso_hom, ← rightDualIso_tensor, rightDualTensorIso, ← Iso.trans_hom,
    rightDualIso_trans]

/-- The comparison between the chosen left dual of an evaluated word and the evaluated left dual
word is natural in the generators: on the chosen duals, isomorphisms act by the left adjoint mate
of the inverse. -/
@[reassoc]
theorem evalLeftDualIso_hom_naturality (e : ∀ a, f a ≅ g a) (L : WindingWord α) :
    (evalLeftDualIso f L).hom ≫ (evalIso e L.leftDual).hom =
      (ᘁ(evalIso e L).inv) ≫ (evalLeftDualIso g L).hom := by
  rw [evalLeftDualIso_eq_leftDualIso, evalLeftDualIso_eq_leftDualIso, ← leftMate_evalIso_inv,
    leftAdjointMate_eq_leftMate]
  exact ExactPairing.leftDualIso_hom_comp_leftMate _ _ _ _ _

open ExactPairing in
/-- Splitting the reversed boundary after taking a left dual agrees with taking the mate
of the inverse splitting and reversing the two tensor factors. -/
@[reassoc]
theorem evalLeftDualIso_hom_evalAppendIso_hom (f : α → C) (L M : WindingWord α) :
    (evalLeftDualIso f (L ++ M)).hom ≫
        eqToHom (congrArg (eval f) (leftDual_append L M)) ≫
        (evalAppendIso f M.leftDual L.leftDual).hom =
      (ᘁ(evalAppendIso f L M).inv) ≫ (leftDualTensorIso _ _).hom ≫
        ((evalLeftDualIso f M).hom ⊗ₘ (evalLeftDualIso f L).hom) := by
  rw [← leftMate_evalAppendIso_inv, evalLeftDualIso_eq_leftDualIso,
    evalLeftDualIso_eq_leftDualIso, evalLeftDualIso_eq_leftDualIso,
    leftAdjointMate_eq_leftMate, leftDualIso_hom_comp_leftMate HasLeftDual.exact,
    ← tensorIso_hom, ← leftDualIso_tensor, leftDualTensorIso, ← Iso.trans_hom,
    leftDualIso_trans]

end WindingWord

namespace RigidObject

variable {α : Type w} {f g : α → C}

/-- The normalization comparison is natural in the generators: isomorphisms `e a : f a ≅ g a`
act on a formal rigid object by `RigidObject.evalIso` and on its winding word by
`WindingWord.evalIso`, and the normalization comparisons intertwine the two actions. -/
@[reassoc]
theorem normalizeIso_hom_naturality (e : ∀ a, f a ≅ g a) (X : RigidObject α) :
    (normalizeIso f X).hom ≫ (WindingWord.evalIso e X.normalize).hom =
      (evalIso e X).hom ≫ (normalizeIso g X).hom := by
  induction X with
  | of a =>
    rw [normalizeIso_of, normalizeIso_of, evalIso_of,
      WindingWord.evalIso_hom_congr e (normalize_of a)]
    dsimp only [eval_of]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc]
    dsimp only [eval_of, WindingWord.eval_cons, WindingWord.eval_nil, iteratedDual_zero]
    simp
  | unit =>
    rw [normalizeIso_unit, normalizeIso_unit, evalIso_unit,
      WindingWord.evalIso_hom_congr e normalize_unit]
    simp only [eqToIso.hom, WindingWord.evalIso_nil, Iso.refl_hom]
    simp only [eval_unit, WindingWord.eval_nil, Category.id_comp]
    -- The remaining composite of transports passes through `WindingWord.eval f []` and `𝟙_ C`,
    -- which agree only by definition, so the transports are merged by a term rather than `rw`.
    exact (eqToHom_trans_assoc _ _ _).trans (eqToHom_trans _ _)
  | tensor X Y ihX ihY =>
    rw [normalizeIso_tensor, normalizeIso_tensor, evalIso_tensor,
      WindingWord.evalIso_hom_congr e (normalize_tensor X Y)]
    dsimp only [eval_tensor]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, tensorIso_hom, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, Category.assoc]
    rw [← WindingWord.evalAppendIso_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc, ihX, ihY,
      ← tensorHom_comp_tensorHom_assoc]
  | rightDual X ih =>
    have h := congrArg Iso.inv (Iso.ext ih : normalizeIso f X ≪≫ WindingWord.evalIso e X.normalize =
      evalIso e X ≪≫ normalizeIso g X)
    simp only [Iso.trans_inv] at h
    rw [normalizeIso_rightDual, normalizeIso_rightDual, evalIso_rightDual,
      WindingWord.evalIso_hom_congr e (normalize_rightDual X)]
    dsimp only [eval_rightDual]
    simp only [Iso.trans_hom, Iso.rightAdjointMate_hom, Iso.symm_hom, eqToIso.hom,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]
    rw [WindingWord.evalRightDualIso_hom_naturality_assoc, ← comp_rightAdjointMate_assoc, h,
      comp_rightAdjointMate_assoc]
  | leftDual X ih =>
    have h := congrArg Iso.inv (Iso.ext ih : normalizeIso f X ≪≫ WindingWord.evalIso e X.normalize =
      evalIso e X ≪≫ normalizeIso g X)
    simp only [Iso.trans_inv] at h
    rw [normalizeIso_leftDual, normalizeIso_leftDual, evalIso_leftDual,
      WindingWord.evalIso_hom_congr e (normalize_leftDual X)]
    dsimp only [eval_leftDual]
    simp only [Iso.trans_hom, Iso.leftAdjointMate_hom, Iso.symm_hom, eqToIso.hom,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]
    rw [WindingWord.evalLeftDualIso_hom_naturality_assoc, ← comp_leftAdjointMate_assoc, h,
      comp_leftAdjointMate_assoc]
end RigidObject

end TauCeti
