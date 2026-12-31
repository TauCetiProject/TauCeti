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

With respect to the nested pairings, the mate of the inverse splitting of a concatenation is the
splitting of the reversed concatenation of the corresponding dual words
(`TauCeti.WindingWord.rightMate_evalAppendIso_inv` and
`TauCeti.WindingWord.leftMate_evalAppendIso_inv`). The comparisons with the chosen duals
respect these splittings (`TauCeti.WindingWord.evalRightDualIso_hom_evalAppendIso_hom` and
`TauCeti.WindingWord.evalLeftDualIso_hom_evalAppendIso_hom`).
The nested pairings of a word with its
left dual word and of its left dual word with the right dual of that agree up to the identity
`rightDual_leftDual` (`TauCeti.WindingWord.rightMate_leftDualExactPairing_id`).

The level comparisons of dual powers are compatible with the nested pairings: with respect to the
pairing of the iterated duals at levels `n` and `n + 1`, the mate of the inverse comparison at
level `n` is the comparison at level `n + 1` (`TauCeti.WindingWord.rightMate_evalDualPowIso_inv`,
with the cases `TauCeti.WindingWord.rightMate_evalRightDualPowIso_inv`,
`TauCeti.WindingWord.rightMate_evalLeftDualPowIso_succ_inv` and
`TauCeti.WindingWord.rightMate_evalDualPowIso_negSucc_inv`).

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
    refine Eq.trans ?_ (ExactPairing.rightDualIso_exactPairingCongrRight_tensor
      (X₁ := iteratedDual p.2 (f p.1)) (X₂ := eval f L) _ _ _).symm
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
    refine Eq.trans ?_ (ExactPairing.leftDualIso_exactPairingCongrLeft_tensor
      (Y₁ := iteratedDual p.2 (f p.1)) (Y₂ := eval f L) _ _ _).symm
    rw [← ih, ← iteratedDualLeftDualIso_eq_leftDualIso, evalLeftDualIso_cons]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.trans_inv]
    rw [← tensorHom_comp_whiskerLeft, Category.assoc, Category.assoc]
    -- Both sides now agree term by term: the components of `Iso.trans`, `Iso.symm` and
    -- `whiskerLeftIso` are the displayed composites by definition, and the casts agree by proof
    -- irrelevance.
    rfl

open ExactPairing in
/-- With respect to the nested pairings, the mate of the inverse splitting of `A ++ B` is the
splitting of the right dual word `B.rightDual ++ A.rightDual`. -/
theorem rightMate_evalAppendIso_inv (f : α → C) (A B : WindingWord α) :
    rightMate (@ExactPairing.tensor C _ _ _ _ _ _ (rightDualExactPairing f A)
        (rightDualExactPairing f B)) (rightDualExactPairing f (A ++ B))
        (evalAppendIso f A B).inv =
      eqToHom (congrArg (eval f) (rightDual_append A B)) ≫
        (evalAppendIso f B.rightDual A.rightDual).hom := by
  -- The nested pairings unfold (`rightDualExactPairing_nil`, `rightDualExactPairing_cons`) to
  -- pairings between `𝟙_ C` or `iteratedDual _ _ ⊗ eval f _`, which are `eval f []` and
  -- `eval f (p :: _)` only by unfolding `eval`. The general mate and transport lemmas are stated
  -- for these unfolded objects, so they are rewritten with `erw` throughout.
  induction A with
  | nil =>
    rw [rightDualExactPairing_nil]
    erw [tensor_exactPairingCongrRight_left, rightMate_exactPairingCongrRight_left]
    dsimp only [List.nil_append]
    rw [evalAppendIso_nil, Iso.symm_inv]
    erw [rightMate_leftUnitor_hom]
    rw [dcongr_arg (fun M ↦ (evalAppendIso f B.rightDual M).hom) rightDual_nil,
      evalAppendIso_nil_right_hom]
    simp only [eqToIso.inv, whiskerLeftIso_inv, whiskerLeft_eqToHom, eqToHom_trans_assoc,
      Category.assoc, eqToHom_trans]
    erw [eqToHom_refl]
    rw [Category.id_comp]
  | cons p A ih =>
    dsimp only [List.cons_append]
    rw [rightDualExactPairing_cons, rightDualExactPairing_cons]
    erw [tensor_exactPairingCongrRight_left, rightMate_exactPairingCongrRight_left,
      rightMate_exactPairingCongrRight_right]
    rw [evalAppendIso_cons, Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv]
    erw [comp_rightMate (pY := @ExactPairing.tensor C _ _ _ _ _ _
        (iteratedDualExactPairing p.2 (f p.1))
        (@ExactPairing.tensor C _ _ _ _ _ _ (rightDualExactPairing f A)
          (rightDualExactPairing f B)))]
    erw [rightMate_associator_hom, rightMate_whiskerLeft _ _ (iteratedDualExactPairing p.2 (f p.1))]
    rw [ih, Iso.comp_inv_eq]
    simp only [Iso.trans_hom, eqToIso.hom, whiskerLeftIso_hom, Category.assoc,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    rw [dcongr_arg (fun M ↦ (evalAppendIso f B.rightDual M).hom) (rightDual_cons p A)]
    erw [whiskerLeftIso_hom, whiskerLeftIso_hom]
    simp only [Category.assoc, whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, evalAppendIso_hom_whiskerLeft_evalAppendIso_hom_assoc]
    rw [dcongr_arg (fun L ↦ (evalAppendIso f L [(p.1, p.2 + 1)]).hom) (rightDual_append A B),
      ← eqToHom_whiskerRight (congrArg (eval f) (rightDual_append A B)).symm]
    simp only [Category.assoc, eqToHom_trans_assoc]
    erw [← whisker_exchange_assoc]
    simp

open ExactPairing in
/-- With respect to the nested pairing of a single letter, the mate of the inverse right unitor
is the right unitor of the letter one level up. -/
theorem rightMate_rightDualExactPairing_singleton_rightUnitor_inv (f : α → C) (a : α) (n : ℤ) :
    rightMate (iteratedDualExactPairing n (f a)) (rightDualExactPairing f [(a, n)])
        (ρ_ (iteratedDual n (f a))).inv =
      eqToHom (congrArg (eval f) (rightDual_singleton a n)) ≫
        (ρ_ (iteratedDual (n + 1) (f a))).hom := by
  -- As in `rightMate_evalAppendIso_inv`, the unfolded nested pairings pair `𝟙_ C` and
  -- `iteratedDual _ _ ⊗ eval f _`, which are `eval f []` and `eval f [(a, n)]` only by unfolding
  -- `eval`, so the mate lemmas and the unitor naturality are rewritten with `erw`.
  rw [rightDualExactPairing_cons]
  erw [rightMate_exactPairingCongrRight_right]
  rw [rightDualExactPairing_nil]
  erw [tensor_exactPairingCongrRight_right, rightMate_exactPairingCongrRight_right,
    rightMate_rightUnitor_inv]
  rw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom,
    dcongr_arg (fun L ↦ (evalAppendIso f L [((a, n).1, (a, n).2 + 1)]).hom) rightDual_nil,
    evalAppendIso_nil_hom]
  erw [whiskerLeftIso_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, whiskerRightIso_hom, eqToIso.hom,
    eqToHom_whiskerRight]
  rw [eqToHom_comp_whiskerLeft_assoc
    (h := (eval_nil f).symm.trans (congrArg (eval f) rightDual_nil.symm))]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  erw [← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

open ExactPairing in
/-- The mate into the nested pairing of a word only depends on the word up to transport. -/
theorem rightMate_rightDualExactPairing_congr {X X' : C} (p : ExactPairing X X') (f : α → C)
    {L M : WindingWord α} (h : L = M) (φ : X ⟶ eval f L) :
    rightMate p (rightDualExactPairing f L) φ =
      eqToHom (congrArg (fun L ↦ eval f (rightDual L)) h) ≫
        rightMate p (rightDualExactPairing f M) (φ ≫ eqToHom (congrArg (eval f) h)) := by
  subst h
  simp

open ExactPairing in
/-- The mate out of the nested pairing of a word only depends on the word up to transport. -/
theorem rightMate_rightDualExactPairing_eqToHom_comp {Y Y' : C} (f : α → C)
    {A A' : WindingWord α} (hA : A = A') (q : ExactPairing Y Y') (φ : eval f A' ⟶ Y) :
    rightMate (rightDualExactPairing f A) q (eqToHom (congrArg (eval f) hA) ≫ φ) =
      rightMate (rightDualExactPairing f A') q φ ≫
        eqToHom (congrArg (fun A ↦ eval f (rightDual A)) hA.symm) := by
  subst hA
  simp

open ExactPairing in
/-- The nested pairing `leftDualExactPairing f L` and the nested pairing of `L.leftDual`
with its right dual word pair the same objects up to `rightDual_leftDual`: the mate of the
identity between them is a transport. -/
theorem rightMate_leftDualExactPairing_id (f : α → C) (L : WindingWord α) :
    rightMate (leftDualExactPairing f L) (rightDualExactPairing f L.leftDual) (𝟙 _) =
      eqToHom (congrArg (eval f) (rightDual_leftDual L)) := by
  induction L with
  | nil =>
    rw [rightMate_rightDualExactPairing_congr _ f leftDual_nil, leftDualExactPairing_nil,
      rightDualExactPairing_nil]
    -- The members of the unfolded pairings are `𝟙_ C`, which is `eval f []` only by unfolding
    -- `eval`, so the mate lemmas and the cancellation of transports need `erw`.
    erw [rightMate_exactPairingCongrLeft_left, rightMate_exactPairingCongrRight_right]
    simp only [eqToIso.inv, eqToIso.hom, Category.id_comp, eqToHom_trans]
    erw [eqToHom_refl, rightMate_id, Category.comp_id, eqToHom_trans]
  | cons p L ih =>
    -- Strategy: unfold the left pairing of `p :: L` into the tensor product of the left pairing of
    -- `L` with the letter pairing, factor the mate through the nested pairing of
    -- `leftDual L ++ [(p.1, p.2 - 1)]` (`comp_rightMate`), and split it with
    -- `rightMate_evalAppendIso_inv` and `rightMate_tensorHom`. The factor for `L` is `ih`; the
    -- factor for the letter is `rightMate_iteratedDualLeftExactPairing_id` followed by
    -- `rightMate_rightDualExactPairing_singleton_rightUnitor_inv`; what remains is a triangle
    -- identity. The pairings unfold to tensor products of `iteratedDual` objects that agree with
    -- the `eval f _` spelling of the mate lemmas only up to unfolding `eval`, so these lemmas are
    -- rewritten with `erw`.
    rw [rightMate_rightDualExactPairing_congr _ f (leftDual_cons p L), leftDualExactPairing_cons]
    erw [rightMate_exactPairingCongrLeft_left]
    simp only [Iso.trans_inv, eqToIso.inv, Category.assoc, Category.id_comp,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
    erw [comp_rightMate (pY := @ExactPairing.tensor C _ _ _ _ _ _
      (rightDualExactPairing f (leftDual L)) (rightDualExactPairing f [(p.1, p.2 - 1)])),
      rightMate_evalAppendIso_inv, whiskerLeftIso_inv, ← id_tensorHom, rightMate_tensorHom]
    have hL := comp_rightMate (iteratedDualLeftExactPairing p.2 (f p.1))
      (iteratedDualExactPairing (p.2 - 1) (f p.1)) (rightDualExactPairing f [(p.1, p.2 - 1)])
      (𝟙 _) (ρ_ _).inv
    erw [Category.id_comp] at hL
    rw [rightMate_iteratedDualLeftExactPairing_id] at hL
    rw [ih, hL]
    rw [rightMate_rightDualExactPairing_singleton_rightUnitor_inv,
      dcongr_arg (fun K ↦ (evalAppendIso f K (rightDual (leftDual L))).hom)
        (rightDual_singleton p.1 (p.2 - 1)), evalAppendIso_cons]
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [evalAppendIso_nil_hom]
    simp only [Category.assoc,
      eqToHom_trans_assoc, tensorHom_def, comp_whiskerRight, eqToHom_whiskerRight,
      whiskerLeft_eqToHom, MonoidalCategory.whiskerLeft_comp]
    erw [eqToHom_refl, Category.id_comp]
    dsimp only [eval_nil, eval_cons, List.cons_append, List.nil_append]
    simp only [Category.assoc, comp_whiskerRight]
    erw [eqToHom_whiskerRight]
    simp only [eqToHom_trans]
    -- The two leading transports are mutually inverse, but one of them has its target spelled as
    -- `eval f ([_] ++ _)` and the other its source as the definitionally equal tensor product, so
    -- `simp` sees no composable pair; `cancel` states the cancellation up to that unfolding.
    have cancel : ∀ {X Y Z : C} (h₁ : X = Y) (h₂ : Y = X) (g : X ⟶ Z),
        eqToHom h₁ ≫ eqToHom h₂ ≫ g = g := by
      intros; simp
    erw [cancel]
    have tri : ∀ X N : C, X ◁ (λ_ N).inv ≫ (α_ X (𝟙_ C) N).inv ≫ (ρ_ X).hom ▷ N = 𝟙 _ := by
      intro X N
      monoidal
    erw [reassoc_of% tri]
    exact (eqToHom_trans_assoc (C := C) _ _ _).trans (eqToHom_trans _ _)

open ExactPairing in
/-- The mate of the identity from the nested pairing of `L.leftDual` to the nested left pairing of
`L` is a transport, inverse to `rightMate_leftDualExactPairing_id`. -/
theorem rightMate_rightDualExactPairing_leftDual_id (f : α → C) (L : WindingWord α) :
    rightMate (rightDualExactPairing f (leftDual L)) (leftDualExactPairing f L) (𝟙 _) =
      eqToHom (congrArg (eval f) (rightDual_leftDual L).symm) := by
  have hc := comp_rightMate (rightDualExactPairing f (leftDual L)) (leftDualExactPairing f L)
    (rightDualExactPairing f (leftDual L)) (𝟙 _) (𝟙 _)
  rw [Category.comp_id, rightMate_id, rightMate_leftDualExactPairing_id] at hc
  exact ((eqToHom_comp_iff _ _ _).mp hc.symm).trans (Category.comp_id _)

open ExactPairing in
/-- For the nested left pairings, the left mate of the inverse splitting splits the
left dual word in reverse order. -/
theorem leftMate_evalAppendIso_inv (f : α → C) (A B : WindingWord α) :
    leftMate (@ExactPairing.tensor C _ _ _ _ _ _ (leftDualExactPairing f B)
        (leftDualExactPairing f A)) (leftDualExactPairing f (A ++ B))
        (evalAppendIso f A B).inv =
      eqToHom (congrArg (eval f) (leftDual_append A B)) ≫
        (evalAppendIso f B.leftDual A.leftDual).hom := by
  refine (congrArg (leftMate _ _) ?_).trans (leftMate_rightMate _ _ _)
  symm
  -- Undo the splitting of the left dual word and take right mates of the composite.
  have h := comp_rightMate (leftDualExactPairing f (A ++ B))
    (@ExactPairing.tensor C _ _ _ _ _ _ (leftDualExactPairing f B) (leftDualExactPairing f A))
    (rightDualExactPairing f (B.leftDual ++ A.leftDual))
    (eqToHom (congrArg (eval f) (leftDual_append A B)) ≫
      (evalAppendIso f B.leftDual A.leftDual).hom) (evalAppendIso f B.leftDual A.leftDual).inv
  have k := comp_rightMate
    (@ExactPairing.tensor C _ _ _ _ _ _ (leftDualExactPairing f B) (leftDualExactPairing f A))
    (@ExactPairing.tensor C _ _ _ _ _ _ (rightDualExactPairing f B.leftDual)
      (rightDualExactPairing f A.leftDual))
    (rightDualExactPairing f (B.leftDual ++ A.leftDual)) (𝟙 _)
    (evalAppendIso f B.leftDual A.leftDual).inv
  rw [Category.id_comp, rightMate_evalAppendIso_inv, ← id_tensorHom_id, rightMate_tensorHom,
    rightMate_leftDualExactPairing_id, rightMate_leftDualExactPairing_id,
    ← evalAppendIso_inv_comp_eqToHom_comp_hom f (rightDual_leftDual A) (rightDual_leftDual B),
    Category.assoc, Iso.hom_inv_id_assoc] at k
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, k,
    rightMate_rightDualExactPairing_congr _ f (leftDual_append A B).symm,
    eqToHom_trans, eqToHom_refl, rightMate_leftDualExactPairing_id] at h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h
  rw [← cancel_epi (evalAppendIso f A B).hom, Iso.hom_inv_id]
  exact (eqToHom_comp_iff _ _ _).mp h.symm |>.trans (by simp)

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

section DualPow

open ExactPairing

/-- For `k ≥ 0`, the mate of the inverse comparison of the `k`-th dual power is the comparison of
the `(k + 1)`-th dual power. -/
theorem rightMate_evalRightDualPowIso_inv (f : α → C) (k : ℕ) (W : WindingWord α) :
    rightMate (HasRightDual.exact (X := iteratedRightDual k (eval f W)))
        (rightDualExactPairing f (dualPow k W)) (evalRightDualPowIso f k W).inv =
      eqToHom (congrArg (eval f) (dualPow_add_one (k : ℤ) W).symm) ≫
        (evalRightDualPowIso f (k + 1) W).hom := by
  rw [evalRightDualPowIso_succ]
  simp only [Iso.trans_hom, eqToIso.hom, Iso.symm_hom, Iso.rightAdjointMate_hom,
    evalRightDualIso_eq_rightDualIso, rightDualIso_inv, rightAdjointMate_eq_rightMate]
  rw [← comp_rightMate, Category.comp_id]
  -- The two transports compose to an identity, but the mate in between has the type of the
  -- `(k + 1)`-th iterated right dual only after unfolding `iteratedRightDual`, so the goal is not
  -- type-correct for `simp`; the cancellation is applied as a term instead.
  exact ((eqToHom_trans_assoc _ _ _).trans
    ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _))).symm

/-- The mate of the inverse `(m + 1)`-fold left dual comparison, with respect to the chosen left
dual pairing and the nested left pairing, is the `m`-fold left dual comparison. -/
theorem rightMate_evalLeftDualPowIso_succ_inv (f : α → C) (m : ℕ) (W : WindingWord α) :
    rightMate (HasLeftDual.exact (Y := iteratedLeftDual m (eval f W)))
        (leftDualExactPairing f (dualPow (-(m : ℤ)) W))
        ((evalLeftDualPowIso f (m + 1) W).inv ≫
          eqToHom (congrArg (eval f) (by
            rw [show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by omega, dualPow_sub_one]))) =
      (evalLeftDualPowIso f m W).hom := by
  rw [evalLeftDualPowIso_succ]
  simp only [Iso.trans_inv, eqToIso.inv, Iso.symm_inv, Iso.leftAdjointMate_inv,
    evalLeftDualIso_eq_leftDualIso, leftDualIso_hom, leftAdjointMate_eq_leftMate,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [← comp_leftMate, Category.id_comp, rightMate_leftMate]

/-- The previous statement, with the chosen left dual pairing replaced by the pairing of the
iterated duals at levels `-(m + 1)` and `-m`. -/
private theorem rightMate_iteratedDualExactPairing_negSucc_evalLeftDualPowIso_inv (f : α → C)
    (m : ℕ) (W : WindingWord α) :
    rightMate (iteratedDualExactPairing (.negSucc m) (eval f W))
      (leftDualExactPairing f (dualPow (-(m : ℤ)) W))
      ((evalLeftDualPowIso f (m + 1) W).inv ≫ eqToHom (congrArg (eval f) (by
        rw [show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by omega, dualPow_sub_one]))) =
      (evalLeftDualPowIso f m W).hom ≫ eqToHom (by cases m <;> rfl) := by
  have hN := rightMate_evalLeftDualPowIso_succ_inv f m W
  -- After unfolding `iteratedDualExactPairing`, the source objects of the pairings agree with
  -- those in `hN` only up to unfolding `iteratedDual`, so `hN` is rewritten with `erw`.
  cases m with
  | zero =>
    rw [iteratedDualExactPairing_negSucc_zero]
    erw [hN]
    -- The trailing transport is between `iteratedLeftDual _ _` and the definitionally equal
    -- `iteratedDual (.negSucc _ + 1) _`, which `rw [eqToHom_refl]` cannot match syntactically.
    exact (Category.comp_id _).symm.trans (congrArg _ (eqToHom_refl _ _).symm)
  | succ j =>
    rw [iteratedDualExactPairing_negSucc_succ]
    erw [hN]
    -- The trailing transport is between `iteratedLeftDual _ _` and the definitionally equal
    -- `iteratedDual (.negSucc _ + 1) _`, which `rw [eqToHom_refl]` cannot match syntactically.
    exact (Category.comp_id _).symm.trans (congrArg _ (eqToHom_refl _ _).symm)

/-- For negative levels, the mate of the inverse comparison of a dual power at level `n` is the
comparison at level `n + 1`. -/
theorem rightMate_evalDualPowIso_negSucc_inv (f : α → C) (m : ℕ) (W : WindingWord α) :
    rightMate (iteratedDualExactPairing (.negSucc m) (eval f W))
        (rightDualExactPairing f (dualPow (.negSucc m) W)) (evalDualPowIso f (.negSucc m) W).inv =
      eqToHom (congrArg (eval f) (dualPow_add_one (.negSucc m) W).symm) ≫
        (evalDualPowIso f (.negSucc m + 1) W).hom := by
  have hD : dualPow (.negSucc m) W = leftDual (dualPow (-(m : ℤ)) W) := by
    rw [← dualPow_sub_one]; congr 1; omega
  rw [rightMate_rightDualExactPairing_congr _ f hD]
  have key := comp_rightMate (iteratedDualExactPairing (.negSucc m) (eval f W))
    (leftDualExactPairing f (dualPow (-(m : ℤ)) W))
    (rightDualExactPairing f (leftDual (dualPow (-(m : ℤ)) W)))
    ((evalDualPowIso f (.negSucc m) W).inv ≫ eqToHom (congrArg (eval f) hD)) (𝟙 _)
  rw [Category.comp_id] at key
  rw [key, rightMate_leftDualExactPairing_id]
  have hinv : (evalDualPowIso f (.negSucc m) W).inv ≫ eqToHom (congrArg (eval f) hD) =
      (evalLeftDualPowIso f (m + 1) W).inv ≫ eqToHom (congrArg (eval f) (by
        rw [show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by omega, dualPow_sub_one])) := by
    simp
  rw [hinv]
  have hN' := rightMate_iteratedDualExactPairing_negSucc_evalLeftDualPowIso_inv f m W
  -- In the goal, the morphism whose mate is taken has source `iteratedLeftDual (m + 1) _`, the
  -- definitionally equal unfolding of `iteratedDual (.negSucc m) _` in `hN'`, so `hN'` is
  -- rewritten with `erw`.
  erw [hN']
  rw [evalDualPowIso_negSucc_add_one_hom]
  -- Both sides are the same composite up to merging the leading transports; the intermediate
  -- objects agree only up to unfolding `iteratedDual`, so the merge is applied as a term.
  exact (eqToHom_trans_assoc _ _ _).trans (eqToHom_trans_assoc _ _ _).symm

/-- With respect to the pairing of the iterated duals at levels `n` and `n + 1` and the nested
pairing of the dual power word, the mate of the inverse comparison at level `n` is the
comparison at level `n + 1`. -/
theorem rightMate_evalDualPowIso_inv (f : α → C) (n : ℤ) (W : WindingWord α) :
    rightMate (iteratedDualExactPairing n (eval f W)) (rightDualExactPairing f (dualPow n W))
        (evalDualPowIso f n W).inv =
      eqToHom (congrArg (eval f) (dualPow_add_one n W).symm) ≫
        (evalDualPowIso f (n + 1) W).hom := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast]
    rw [dcongr_arg (fun n ↦ (evalDualPowIso f n W).hom) (Int.natCast_succ k).symm,
      evalDualPowIso_natCast,
      evalDualPowIso_natCast, iteratedDualExactPairing_natCast]
    -- The pairing at a natural level is the chosen right dual pairing of an `iteratedRightDual`,
    -- which matches `rightMate_evalRightDualPowIso_inv` only up to unfolding `iteratedDual`.
    erw [rightMate_evalRightDualPowIso_inv]
    rw [eqToHom_trans_assoc]
    congr 1
    -- `k.succ` and `k + 1` agree only up to unfolding, so the trailing transport is cancelled as
    -- a term rather than by `rw [eqToHom_refl]`.
    exact (Category.comp_id _).symm.trans (congrArg _ (eqToHom_refl _ _).symm)
  | negSucc m => exact rightMate_evalDualPowIso_negSucc_inv f m W

end DualPow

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
