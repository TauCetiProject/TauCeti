/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Diagram.RigidObject.Evaluation

/-!
# Pairings of winding words and the normalization comparison

Let `C` be a rigid monoidal category and `f : α → C` an assignment of objects to generators.
The evaluation of a winding word `L` is exactly paired with the evaluation of its right dual word
(`TauCeti.WindingWord.rightDualExactPairing`) and of its left dual word
(`TauCeti.WindingWord.leftDualExactPairing`) by nested cups and caps, one for each letter: the
cup of the letter `(a, n)` has endpoints at levels `n` and `n + 1`
(`TauCeti.iteratedDualExactPairing`), and the cups of the outer letters enclose those of the
inner ones. These are the planar pictures of the coevaluation and evaluation on a boundary word;
no pivotal structure is used.

The comparison of the chosen dual of an evaluated word with the evaluated dual word is the
comparison between the chosen pairing and the nested pairing
(`TauCeti.WindingWord.evalRightDualIso_eq_rightDualIso` and
`TauCeti.WindingWord.evalLeftDualIso_eq_leftDualIso`). Consequently the normalization comparison
`TauCeti.RigidObject.normalizeIso` from a formal rigid object to its winding word respects
evaluations, coevaluations and mates:

* `TauCeti.RigidObject.normalizeIso_rightDual_hom`: the normalization of a formal right dual is
  the adjoint mate of the inverse normalization followed by the comparison with the nested pairing;
  equivalently (`TauCeti.RigidObject.rightMate_normalizeIso_inv`) it is the mate of the inverse
  normalization from the nested pairing to the chosen one;
* `TauCeti.RigidObject.coevaluation_comp_normalizeIso_tensorHom_rightDual` and
  `TauCeti.RigidObject.normalizeIso_rightDual_tensorHom_comp_evaluation`: the normalizations of
  `X` and of its formal right dual carry the chosen coevaluation and evaluation of
  `(eval f X, (eval f X)ᘁ)` to those of the nested pairing on the normalized words;
* `TauCeti.RigidObject.normalizeIso_rightDual_hom_comp_rightMate`: normalization intertwines the
  adjoint mate of a morphism `eval f X ⟶ eval f Y` with its mate with respect to the nested
  pairings of the normalized words;
* the same for left duals: `TauCeti.RigidObject.normalizeIso_leftDual_hom`,
  `TauCeti.RigidObject.leftMate_normalizeIso_inv`,
  `TauCeti.RigidObject.coevaluation_comp_normalizeIso_leftDual_tensorHom`,
  `TauCeti.RigidObject.normalizeIso_tensorHom_leftDual_comp_evaluation` and
  `TauCeti.RigidObject.normalizeIso_leftDual_hom_comp_leftMate`.

The statements identify `X.rightDual.normalize` with `X.normalize.rightDual` (and likewise for
left duals) by `eqToHom` along `RigidObject.normalize_rightDual` and
`RigidObject.normalize_leftDual`.

## References

* A. Joyal and R. Street, *Planar diagrams and tensor algebra*, unpublished manuscript (1988), §2
* P. Selinger, *A survey of graphical languages for monoidal categories*, §4.1
-/

public section

open CategoryTheory MonoidalCategory

universe v u w

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

namespace WindingWord

variable {α : Type w}

/-- The evaluation of a winding word is exactly paired with the evaluation of its right dual
word, by nested cups and caps: the letter `(a, n)` is paired with the letter `(a, n + 1)` by
`iteratedDualExactPairing`, around the pairing of the rest of the word, and the empty word by the
self-pairing of the unit. -/
noncomputable instance rightDualExactPairing (f : α → C) :
    (L : WindingWord α) → ExactPairing (eval f L) (eval f (rightDual L))
  | [] =>
    @exactPairingCongrRight C _ _ _ _ _ exactPairingUnit
      (eqToIso ((congrArg (eval f) rightDual_nil).trans (eval_nil f)))
  | p :: L =>
    @exactPairingCongrRight C _ _ _ _ _
      (@ExactPairing.tensor C _ _ _ _ _ _ (iteratedDualExactPairing p.2 (f p.1))
        (rightDualExactPairing f L))
      (eqToIso (congrArg (eval f) (rightDual_cons p L)) ≪≫
        evalAppendIso f (rightDual L) [(p.1, p.2 + 1)] ≪≫
          whiskerLeftIso (Y := eval f [(p.1, p.2 + 1)]) _ (ρ_ _))

/-- The evaluation of a winding word is exactly paired with the evaluation of its left dual
word, by nested cups and caps: the letter `(a, n)` is paired with the letter `(a, n - 1)` by
`iteratedDualLeftExactPairing`, around the pairing of the rest of the word, and the empty word by
the self-pairing of the unit. -/
noncomputable instance leftDualExactPairing (f : α → C) :
    (L : WindingWord α) → ExactPairing (eval f (leftDual L)) (eval f L)
  | [] =>
    @exactPairingCongrLeft C _ _ _ _ _ exactPairingUnit
      (eqToIso ((congrArg (eval f) leftDual_nil).trans (eval_nil f)))
  | p :: L =>
    @exactPairingCongrLeft C _ _ _ _ _
      (@ExactPairing.tensor C _ _ _ _ _ _ (leftDualExactPairing f L)
        (iteratedDualLeftExactPairing p.2 (f p.1)))
      (eqToIso (congrArg (eval f) (leftDual_cons p L)) ≪≫
        evalAppendIso f (leftDual L) [(p.1, p.2 - 1)] ≪≫
          whiskerLeftIso (Y := eval f [(p.1, p.2 - 1)]) _ (ρ_ _))

/-- The nested pairing of the empty word is the self-pairing of the unit. -/
theorem rightDualExactPairing_nil (f : α → C) :
    rightDualExactPairing f [] =
      @exactPairingCongrRight C _ _ _ _ _ exactPairingUnit
        (eqToIso ((congrArg (eval f) rightDual_nil).trans (eval_nil f))) := (rfl)

/-- The nested pairing of `p :: L` is the tensor product of the pairing of the letter `p` with
the nested pairing of `L`, transported along the splitting of the right dual word of `p :: L`. -/
theorem rightDualExactPairing_cons (f : α → C) (p : α × ℤ) (L : WindingWord α) :
    rightDualExactPairing f (p :: L) =
      @exactPairingCongrRight C _ _ _ _ _
        (@ExactPairing.tensor C _ _ _ _ _ _ (iteratedDualExactPairing p.2 (f p.1))
          (rightDualExactPairing f L))
        (eqToIso (congrArg (eval f) (rightDual_cons p L)) ≪≫
          evalAppendIso f (rightDual L) [(p.1, p.2 + 1)] ≪≫
          whiskerLeftIso (Y := eval f [(p.1, p.2 + 1)]) _ (ρ_ _)) := (rfl)

/-- The nested pairing of the empty word is the self-pairing of the unit. -/
theorem leftDualExactPairing_nil (f : α → C) :
    leftDualExactPairing f [] =
      @exactPairingCongrLeft C _ _ _ _ _ exactPairingUnit
        (eqToIso ((congrArg (eval f) leftDual_nil).trans (eval_nil f))) := (rfl)

/-- The nested pairing of `p :: L` is the tensor product of the nested pairing of `L` with the
pairing of the letter `p`, transported along the splitting of the left dual word of `p :: L`. -/
theorem leftDualExactPairing_cons (f : α → C) (p : α × ℤ) (L : WindingWord α) :
    leftDualExactPairing f (p :: L) =
      @exactPairingCongrLeft C _ _ _ _ _
        (@ExactPairing.tensor C _ _ _ _ _ _ (leftDualExactPairing f L)
          (iteratedDualLeftExactPairing p.2 (f p.1)))
        (eqToIso (congrArg (eval f) (leftDual_cons p L)) ≪≫
          evalAppendIso f (leftDual L) [(p.1, p.2 - 1)] ≪≫
          whiskerLeftIso (Y := eval f [(p.1, p.2 - 1)]) _ (ρ_ _)) := (rfl)

/-- Comparing the chosen right dual of `X₁ ⊗ X₂` with a transported tensor product pairing goes
through the reversal of the chosen dual of the tensor product. This is the inductive step of
`evalRightDualIso_eq_rightDualIso`, stated at a tensor product of objects so that it applies to
`eval f (p :: L)`, which is such a tensor product only by definition. -/
private theorem rightDualIso_exactPairingCongrRight_tensor {X₁ X₂ Y₁ Y₂ Y : C}
    (q₁ : ExactPairing X₁ Y₁) (q₂ : ExactPairing X₂ Y₂) (i : Y ≅ Y₂ ⊗ Y₁) :
    rightDualIso HasRightDual.exact
        (@exactPairingCongrRight C _ _ (X₁ ⊗ X₂) Y (Y₂ ⊗ Y₁)
          (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ q₁ q₂) i) =
      rightDualTensorIso X₁ X₂ ≪≫
        (rightDualIso HasRightDual.exact q₂ ⊗ᵢ rightDualIso HasRightDual.exact q₁) ≪≫ i.symm := by
  rw [ExactPairing.rightDualIso_exactPairingCongrRight,
    ← ExactPairing.rightDualIso_trans _
      (@ExactPairing.tensor C _ _ X₁ X₂ X₁ᘁ X₂ᘁ HasRightDual.exact HasRightDual.exact),
    ExactPairing.rightDualIso_tensor, Iso.trans_assoc, rightDualTensorIso]

/-- Comparing the chosen left dual of `Y₁ ⊗ Y₂` with a transported tensor product pairing goes
through the reversal of the chosen dual of the tensor product. This is the inductive step of
`evalLeftDualIso_eq_leftDualIso`, stated at a tensor product of objects so that it applies to
`eval f (p :: L)`, which is such a tensor product only by definition. -/
private theorem leftDualIso_exactPairingCongrLeft_tensor {X₁ X₂ Y₁ Y₂ X : C}
    (q₁ : ExactPairing X₁ Y₁) (q₂ : ExactPairing X₂ Y₂) (i : X ≅ X₂ ⊗ X₁) :
    leftDualIso HasLeftDual.exact
        (@exactPairingCongrLeft C _ _ X (X₂ ⊗ X₁) (Y₁ ⊗ Y₂)
          (@ExactPairing.tensor C _ _ X₂ X₁ Y₂ Y₁ q₂ q₁) i) =
      leftDualTensorIso Y₁ Y₂ ≪≫
        (leftDualIso HasLeftDual.exact q₂ ⊗ᵢ leftDualIso HasLeftDual.exact q₁) ≪≫ i.symm := by
  rw [ExactPairing.leftDualIso_exactPairingCongrLeft,
    ← ExactPairing.leftDualIso_trans _
      (@ExactPairing.tensor C _ _ (ᘁY₂) (ᘁY₁) Y₂ Y₁ HasLeftDual.exact HasLeftDual.exact),
    ExactPairing.leftDualIso_tensor, Iso.trans_assoc, leftDualTensorIso]

/-- The comparison `evalRightDualIso f L` between the chosen right dual of an evaluated word and
the evaluated right dual word is the comparison between the chosen pairing and the nested
pairing `rightDualExactPairing f L`. -/
theorem evalRightDualIso_eq_rightDualIso (f : α → C) (L : WindingWord α) :
    evalRightDualIso f L = rightDualIso HasRightDual.exact (rightDualExactPairing f L) := by
  induction L with
  | nil =>
    -- The nested pairing of the empty word is the self-pairing of the unit, whose member
    -- `𝟙_ C` is `eval f []` by definition, so the comparison lemma is applied as a term.
    rw [rightDualExactPairing_nil, evalRightDualIso_nil]
    refine Eq.trans ?_ (ExactPairing.rightDualIso_exactPairingCongrRight _ _ _).symm
    ext
    simp only [Iso.trans_hom, rightDualUnitIso_hom, eqToIso.hom, Iso.symm_hom, eqToIso.inv]
    -- The two `eqToHom`s are casts between the same objects, so they agree by proof irrelevance.
    rfl
  | cons p L ih =>
    -- The nested pairing of `p :: L` is the tensor product of the pairing of the letter `p` with
    -- that of `L`; its left member `eval f (p :: L)` is `iteratedDual p.2 (f p.1) ⊗ eval f L` by
    -- definition, so the comparison lemma is applied as a term rather than by `rw`.
    rw [rightDualExactPairing_cons]
    refine Eq.trans ?_ (rightDualIso_exactPairingCongrRight_tensor _ _ _).symm
    rw [← ih, ← iteratedDualRightDualIso_eq_rightDualIso, evalRightDualIso_cons]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.trans_inv]
    rw [← tensorHom_comp_whiskerLeft, Category.assoc, Category.assoc]
    -- Both sides now agree term by term: the components of `Iso.trans`, `Iso.symm` and
    -- `whiskerLeftIso` are the displayed composites by definition, and the casts agree by proof
    -- irrelevance.
    rfl

/-- The comparison `evalLeftDualIso f L` between the chosen left dual of an evaluated word and
the evaluated left dual word is the comparison between the chosen pairing and the nested
pairing `leftDualExactPairing f L`. -/
theorem evalLeftDualIso_eq_leftDualIso (f : α → C) (L : WindingWord α) :
    evalLeftDualIso f L = leftDualIso HasLeftDual.exact (leftDualExactPairing f L) := by
  induction L with
  | nil =>
    -- The nested pairing of the empty word is the self-pairing of the unit, whose member
    -- `𝟙_ C` is `eval f []` by definition, so the comparison lemma is applied as a term.
    rw [leftDualExactPairing_nil, evalLeftDualIso_nil]
    refine Eq.trans ?_ (ExactPairing.leftDualIso_exactPairingCongrLeft _ _ _).symm
    ext
    simp only [Iso.trans_hom, leftDualUnitIso_hom, eqToIso.hom, Iso.symm_hom, eqToIso.inv]
    -- The two `eqToHom`s are casts between the same objects, so they agree by proof irrelevance.
    rfl
  | cons p L ih =>
    -- As for `evalRightDualIso_eq_rightDualIso`, the right member `eval f (p :: L)` of the nested
    -- pairing is a tensor product by definition, so the comparison lemma is applied as a term.
    rw [leftDualExactPairing_cons]
    refine Eq.trans ?_ (leftDualIso_exactPairingCongrLeft_tensor _ _ _).symm
    rw [← ih, ← iteratedDualLeftDualIso_eq_leftDualIso, evalLeftDualIso_cons]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.trans_inv]
    rw [← tensorHom_comp_whiskerLeft, Category.assoc, Category.assoc]
    -- Both sides now agree term by term: the components of `Iso.trans`, `Iso.symm` and
    -- `whiskerLeftIso` are the displayed composites by definition, and the casts agree by proof
    -- irrelevance.
    rfl

end WindingWord

namespace RigidObject

variable {α : Type w}

/-- The normalization of a formal right dual is the adjoint mate of the inverse normalization,
followed by the comparison between the chosen right dual of the normalized winding word and its
right dual word with the nested pairing. -/
theorem normalizeIso_rightDual_hom (f : α → C) (X : RigidObject α) :
    (normalizeIso f X.rightDual).hom =
      (normalizeIso f X).invᘁ ≫
        (rightDualIso HasRightDual.exact (WindingWord.rightDualExactPairing f X.normalize)).hom ≫
          eqToHom (congrArg (WindingWord.eval f) (normalize_rightDual X).symm) := by
  rw [normalizeIso_rightDual, WindingWord.evalRightDualIso_eq_rightDualIso]
  simp only [Iso.trans_hom, Iso.rightAdjointMate_hom, Iso.symm_hom, eqToIso.hom]
  -- The two sides differ only in implicit objects that agree by definition of `eval`.
  rfl

/-- The normalizations of `X` and of its formal right dual carry the chosen coevaluation of
`(eval f X, (eval f X)ᘁ)` to the nested coevaluation of the normalized winding word and its right
dual word. The final `eqToHom` is the identity `X.normalize.rightDual = X.rightDual.normalize`. -/
@[reassoc]
theorem coevaluation_comp_normalizeIso_tensorHom_rightDual (f : α → C) (X : RigidObject α) :
    η_ (eval f X) (eval f X)ᘁ ≫ ((normalizeIso f X).hom ⊗ₘ (normalizeIso f X.rightDual).hom) =
      η_ (WindingWord.eval f X.normalize) (WindingWord.eval f X.normalize.rightDual) ≫
        WindingWord.eval f X.normalize ◁
          eqToHom (congrArg (WindingWord.eval f) (normalize_rightDual X).symm) := by
  rw [normalizeIso_rightDual_hom, ← tensorHom_comp_whiskerLeft,
    Iso.coevaluation_comp_hom_tensorHom_rightAdjointMate_inv_assoc, whiskerLeft_comp,
    ExactPairing.coevaluation_comp_whiskerLeft_rightDualIso_hom_assoc]

/-- The normalizations of the formal right dual of `X` and of `X` carry the nested evaluation of
the normalized right dual word and winding word to the chosen evaluation of
`((eval f X)ᘁ, eval f X)`. The `eqToHom` is the identity
`X.rightDual.normalize = X.normalize.rightDual`. -/
@[reassoc]
theorem normalizeIso_rightDual_tensorHom_comp_evaluation (f : α → C) (X : RigidObject α) :
    ((normalizeIso f X.rightDual).hom ⊗ₘ (normalizeIso f X).hom) ≫
        eqToHom (congrArg (WindingWord.eval f) (normalize_rightDual X)) ▷
          WindingWord.eval f X.normalize ≫
        ε_ (WindingWord.eval f X.normalize) (WindingWord.eval f X.normalize.rightDual) =
      ε_ (eval f X) (eval f X)ᘁ := by
  rw [normalizeIso_rightDual_hom]
  -- The rewritten normalization starts at `(eval f X)ᘁ`, which is `eval f X.rightDual` only by
  -- definition; restating the surrounding tensor product at `(eval f X)ᘁ` lets `rw` match it.
  dsimp only [eval_rightDual]
  rw [← tensorHom_comp_whiskerRight]
  simp only [comp_whiskerRight, Category.assoc, eqToHom_whiskerRight, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, ExactPairing.rightDualIso_hom_whiskerRight_evaluation,
    Iso.rightAdjointMate_inv_tensorHom_hom_comp_evaluation]

/-- The adjoint mate of the inverse normalization of `X`, taken from the nested pairing of the
normalized winding word to the chosen pairing of `eval f X`, is the normalization of the formal
right dual of `X`. -/
theorem rightMate_normalizeIso_inv (f : α → C) (X : RigidObject α) :
    ExactPairing.rightMate (WindingWord.rightDualExactPairing f X.normalize) HasRightDual.exact
        (normalizeIso f X).inv =
      (normalizeIso f X.rightDual).hom ≫
        eqToHom (congrArg (WindingWord.eval f) (normalize_rightDual X)) := by
  rw [normalizeIso_rightDual_hom]
  -- As in `normalizeIso_rightDual_tensorHom_comp_evaluation`, restate the composite at
  -- `(eval f X)ᘁ` so that `rw` matches it.
  dsimp only [eval_rightDual]
  rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, rightAdjointMate_eq_rightMate, ExactPairing.rightDualIso_hom,
    ← ExactPairing.comp_rightMate, Category.id_comp]

/-- Normalization intertwines right adjoint mates: for `φ : eval f X ⟶ eval f Y`, the
normalization of the formal right dual of `Y` followed by the mate of `φ` with respect to the
nested pairings of the normalized winding words is the adjoint mate `φᘁ` followed by the
normalization of the formal right dual of `X`. The `eqToHom`s are the identities
`Y.rightDual.normalize = Y.normalize.rightDual` and its analogue for `X`. -/
theorem normalizeIso_rightDual_hom_comp_rightMate (f : α → C) {X Y : RigidObject α}
    (φ : eval f X ⟶ eval f Y) :
    (normalizeIso f Y.rightDual).hom ≫
        eqToHom (congrArg (WindingWord.eval f) (normalize_rightDual Y)) ≫
        ExactPairing.rightMate (WindingWord.rightDualExactPairing f X.normalize)
          (WindingWord.rightDualExactPairing f Y.normalize)
          ((normalizeIso f X).inv ≫ φ ≫ (normalizeIso f Y).hom) =
      φᘁ ≫ (normalizeIso f X.rightDual).hom ≫
        eqToHom (congrArg (WindingWord.eval f) (normalize_rightDual X)) := by
  -- Replace both normalizations of formal right duals by mates of inverse normalizations
  -- (`rightMate_normalizeIso_inv`); what remains is the functoriality of mates.
  calc _ = ExactPairing.rightMate (WindingWord.rightDualExactPairing f Y.normalize)
          HasRightDual.exact (normalizeIso f Y).inv ≫
        ExactPairing.rightMate (WindingWord.rightDualExactPairing f X.normalize)
          (WindingWord.rightDualExactPairing f Y.normalize)
          ((normalizeIso f X).inv ≫ φ ≫ (normalizeIso f Y).hom) := by
        rw [rightMate_normalizeIso_inv]
        exact (Category.assoc _ _ _).symm
    _ = φᘁ ≫ ExactPairing.rightMate (WindingWord.rightDualExactPairing f X.normalize)
          HasRightDual.exact (normalizeIso f X).inv := by
        rw [← ExactPairing.comp_rightMate, Category.assoc, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, ExactPairing.comp_rightMate _ HasRightDual.exact,
          rightAdjointMate_eq_rightMate]
    _ = _ := congrArg (φᘁ ≫ ·) (rightMate_normalizeIso_inv f X)

/-- The normalization of a formal left dual is the left adjoint mate of the inverse
normalization, followed by the comparison between the chosen left dual of the normalized winding
word and its left dual word with the nested pairing. -/
theorem normalizeIso_leftDual_hom (f : α → C) (X : RigidObject α) :
    (normalizeIso f X.leftDual).hom =
      (ᘁ(normalizeIso f X).inv) ≫
        (leftDualIso HasLeftDual.exact (WindingWord.leftDualExactPairing f X.normalize)).hom ≫
          eqToHom (congrArg (WindingWord.eval f) (normalize_leftDual X).symm) := by
  rw [normalizeIso_leftDual, WindingWord.evalLeftDualIso_eq_leftDualIso]
  simp only [Iso.trans_hom, Iso.leftAdjointMate_hom, Iso.symm_hom, eqToIso.hom]
  -- The two sides differ only in implicit objects that agree by definition of `eval`.
  rfl

/-- The normalizations of the formal left dual of `X` and of `X` carry the chosen coevaluation of
`(ᘁ(eval f X), eval f X)` to the nested coevaluation of the normalized left dual word and winding
word. The `eqToHom` is the identity `X.normalize.leftDual = X.leftDual.normalize`. -/
@[reassoc]
theorem coevaluation_comp_normalizeIso_leftDual_tensorHom (f : α → C) (X : RigidObject α) :
    η_ (ᘁ(eval f X)) (eval f X) ≫ ((normalizeIso f X.leftDual).hom ⊗ₘ (normalizeIso f X).hom) =
      η_ (WindingWord.eval f X.normalize.leftDual) (WindingWord.eval f X.normalize) ≫
        eqToHom (congrArg (WindingWord.eval f) (normalize_leftDual X).symm) ▷
          WindingWord.eval f X.normalize := by
  rw [normalizeIso_leftDual_hom, ← tensorHom_comp_whiskerRight,
    Iso.coevaluation_comp_leftAdjointMate_inv_tensorHom_hom_assoc, comp_whiskerRight,
    ExactPairing.coevaluation_comp_leftDualIso_hom_whiskerRight_assoc]

/-- The normalizations of `X` and of its formal left dual carry the nested evaluation of the
normalized winding word and left dual word to the chosen evaluation of `(eval f X, ᘁ(eval f X))`.
The `eqToHom` is the identity `X.leftDual.normalize = X.normalize.leftDual`. -/
@[reassoc]
theorem normalizeIso_tensorHom_leftDual_comp_evaluation (f : α → C) (X : RigidObject α) :
    ((normalizeIso f X).hom ⊗ₘ (normalizeIso f X.leftDual).hom) ≫
        WindingWord.eval f X.normalize ◁
          eqToHom (congrArg (WindingWord.eval f) (normalize_leftDual X)) ≫
        ε_ (WindingWord.eval f X.normalize.leftDual) (WindingWord.eval f X.normalize) =
      ε_ (ᘁ(eval f X)) (eval f X) := by
  rw [normalizeIso_leftDual_hom]
  -- The rewritten normalization starts at `ᘁ(eval f X)`, which is `eval f X.leftDual` only by
  -- definition; restating the surrounding tensor product at `ᘁ(eval f X)` lets `rw` match it.
  dsimp only [eval_leftDual]
  rw [← tensorHom_comp_whiskerLeft]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_eqToHom,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ExactPairing.whiskerLeft_leftDualIso_hom_evaluation,
    Iso.hom_tensorHom_leftAdjointMate_inv_comp_evaluation]

/-- The left adjoint mate of the inverse normalization of `X`, taken from the nested pairing of
the normalized winding word to the chosen pairing of `eval f X`, is the normalization of the formal
left dual of `X`. -/
theorem leftMate_normalizeIso_inv (f : α → C) (X : RigidObject α) :
    ExactPairing.leftMate (WindingWord.leftDualExactPairing f X.normalize) HasLeftDual.exact
        (normalizeIso f X).inv =
      (normalizeIso f X.leftDual).hom ≫
        eqToHom (congrArg (WindingWord.eval f) (normalize_leftDual X)) := by
  rw [normalizeIso_leftDual_hom]
  -- As in `normalizeIso_tensorHom_leftDual_comp_evaluation`, restate the composite at
  -- `ᘁ(eval f X)` so that `rw` matches it.
  dsimp only [eval_leftDual]
  rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    leftAdjointMate_eq_leftMate, ExactPairing.leftDualIso_hom, ← ExactPairing.comp_leftMate,
    Category.id_comp]

/-- Normalization intertwines left adjoint mates: for `φ : eval f X ⟶ eval f Y`, the
normalization of the formal left dual of `Y` followed by the left mate of `φ` with respect to the
nested pairings of the normalized winding words is the left adjoint mate `ᘁφ` followed by the
normalization of the formal left dual of `X`. The `eqToHom`s are the identities
`Y.leftDual.normalize = Y.normalize.leftDual` and its analogue for `X`. -/
theorem normalizeIso_leftDual_hom_comp_leftMate (f : α → C) {X Y : RigidObject α}
    (φ : eval f X ⟶ eval f Y) :
    (normalizeIso f Y.leftDual).hom ≫
        eqToHom (congrArg (WindingWord.eval f) (normalize_leftDual Y)) ≫
        ExactPairing.leftMate (WindingWord.leftDualExactPairing f X.normalize)
          (WindingWord.leftDualExactPairing f Y.normalize)
          ((normalizeIso f X).inv ≫ φ ≫ (normalizeIso f Y).hom) =
      (ᘁφ) ≫ (normalizeIso f X.leftDual).hom ≫
        eqToHom (congrArg (WindingWord.eval f) (normalize_leftDual X)) := by
  -- Replace both normalizations of formal left duals by left mates of inverse normalizations
  -- (`leftMate_normalizeIso_inv`); what remains is the functoriality of left mates.
  calc _ = ExactPairing.leftMate (WindingWord.leftDualExactPairing f Y.normalize)
          HasLeftDual.exact (normalizeIso f Y).inv ≫
        ExactPairing.leftMate (WindingWord.leftDualExactPairing f X.normalize)
          (WindingWord.leftDualExactPairing f Y.normalize)
          ((normalizeIso f X).inv ≫ φ ≫ (normalizeIso f Y).hom) := by
        rw [leftMate_normalizeIso_inv]
        exact (Category.assoc _ _ _).symm
    _ = (ᘁφ) ≫ ExactPairing.leftMate (WindingWord.leftDualExactPairing f X.normalize)
          HasLeftDual.exact (normalizeIso f X).inv := by
        rw [← ExactPairing.comp_leftMate, Category.assoc, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, ExactPairing.comp_leftMate _ HasLeftDual.exact,
          leftAdjointMate_eq_leftMate]
    _ = _ := congrArg ((ᘁφ) ≫ ·) (leftMate_normalizeIso_inv f X)

end RigidObject

end TauCeti
