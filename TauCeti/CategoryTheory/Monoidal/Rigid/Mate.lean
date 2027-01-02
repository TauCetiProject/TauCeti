/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Adjoint mates for explicit exact pairings

Mathlib's `CategoryTheory.rightAdjointMate` sends `f : X ⟶ Y` to `fᘁ : Yᘁ ⟶ Xᘁ`, where the duals
are the ambient `HasRightDual` choices. Several right duals are not of that form: the tensor
product pairing `ExactPairing (X ⊗ Y) (Yᘁ ⊗ Xᘁ)`, the self-pairing of the unit, or a pairing
transported along an isomorphism. This file takes the exact pairings as explicit arguments
instead: for `pX : ExactPairing X X'` and `pY : ExactPairing Y Y'`, the mate of `f : X ⟶ Y` is
`ExactPairing.rightMate pX pY f : Y' ⟶ X'`. This is Mathlib's `rightAdjointMate` with the given
pairings made ambient, and its basic properties are Mathlib's; what the definition adds is the
type `Y' ⟶ X'`, so that rewriting sees `X'` and `Y'` rather than projections out of `HasRightDual`
records.

A morphism into a right dual is determined by its composite with the evaluation
(`CategoryTheory.ExactPairing.rightHom_ext`), and the mate is characterized by
`CategoryTheory.ExactPairing.rightMate_comp_evaluation`. From these we compute the mates of the
monoidal structure morphisms with respect to the tensor product pairings: the mate of a
tensor product of morphisms is the reversed tensor product of their mates, and the mates of the
associator and the unitors are again an associator and unitors. These are the identities that
make the right dual functor `C ⥤ (Cᵒᵖ)ᴹᵒᵖ` monoidal.

The same is done for left duals: for `pX : ExactPairing X' X` and `pY : ExactPairing Y' Y`, the
left mate of `f : X ⟶ Y` is `ExactPairing.leftMate pX pY f : Y' ⟶ X'`, Mathlib's
`leftAdjointMate` with the given pairings made ambient. A morphism into a left dual is
determined by its composite with the evaluation (`CategoryTheory.ExactPairing.leftDualHom_ext`),
and the left mates of tensor products and of the structure morphisms are computed in the same
way. These are the identities that make the left dual functor `C ⥤ (Cᵒᵖ)ᴹᵒᵖ` monoidal.

Taking a left adjoint mate and then a right adjoint mate, or conversely, recovers the original
morphism.

## Main declarations

* `CategoryTheory.ExactPairing.rightHom_ext`: morphisms into a right dual agree once they agree
  after evaluation, and `CategoryTheory.ExactPairing.leftHom_ext` and
  `CategoryTheory.ExactPairing.rightDualHom_ext`: morphisms out of the left or the right member
  of an exact pairing agree once they agree after coevaluation;
* `CategoryTheory.ExactPairing.tensor_evaluation_eq_comp` and
  `CategoryTheory.ExactPairing.tensor_coevaluation_eq_comp`: the evaluation and coevaluation of a
  tensor product pairing, written out as composites;
* `CategoryTheory.leftAdjointMate_rightAdjointMate` and
  `CategoryTheory.rightAdjointMate_leftAdjointMate`: taking the opposite-handed mate recovers the
  original morphism, so `CategoryTheory.rightAdjointMate_injective`;
* `CategoryTheory.Iso.rightAdjointMate`: the isomorphism `Yᘁ ≅ Xᘁ` induced by `X ≅ Y`, with
  `CategoryTheory.Iso.rightAdjointMate_inv_tensorHom_hom_comp_evaluation` and
  `CategoryTheory.Iso.coevaluation_comp_hom_tensorHom_rightAdjointMate_inv` transporting the
  evaluation and coevaluation along `X ≅ Y`;
* `CategoryTheory.Iso.leftAdjointMate`: the isomorphism `ᘁY ≅ ᘁX` induced by `X ≅ Y`;
* `CategoryTheory.ExactPairing.rightMate`: the right adjoint mate with respect to explicit exact
  pairings, characterized by `CategoryTheory.ExactPairing.rightMate_comp_evaluation` (and its
  whiskered form `CategoryTheory.ExactPairing.whiskerRight_rightMate_evaluation`) and
  `CategoryTheory.ExactPairing.coevaluation_comp_rightMate`, with `rightMate_id` and
  `comp_rightMate`;
* `CategoryTheory.ExactPairing.rightMate_whiskerLeft`,
  `CategoryTheory.ExactPairing.rightMate_whiskerRight` and
  `CategoryTheory.ExactPairing.rightMate_tensorHom`: mates with respect to tensor product
  pairings;
* `CategoryTheory.ExactPairing.rightMate_associator_hom`,
  `CategoryTheory.ExactPairing.rightMate_leftUnitor_hom`,
  `CategoryTheory.ExactPairing.rightMate_rightUnitor_hom`,
  `CategoryTheory.ExactPairing.rightMate_leftUnitor_inv` and
  `CategoryTheory.ExactPairing.rightMate_rightUnitor_inv`: mates of the structure morphisms;
* `CategoryTheory.ExactPairing.rightMate_evaluation` and
  `CategoryTheory.ExactPairing.rightMate_coevaluation`: the mate of an evaluation is a
  coevaluation, and conversely;
* `TauCeti.rightAdjointMate_eq_rightMate`, `CategoryTheory.ExactPairing.rightDualIso_hom` and
  `CategoryTheory.ExactPairing.rightDualIso_inv`: Mathlib's `rightAdjointMate` and `rightDualIso`
  as mates, with the evaluation identities `rightDualIso_hom_whiskerRight_evaluation` and
  `rightDualIso_inv_whiskerRight_evaluation`;
* `CategoryTheory.ExactPairing.coevaluation_eq_of_evaluation_eq`,
  `CategoryTheory.ExactPairing.evaluation_eq_of_coevaluation_eq`: an exact pairing is determined
  by its evaluation, and by its coevaluation (`CategoryTheory.ExactPairing.ext_of_evaluation_eq`,
  `CategoryTheory.ExactPairing.ext_of_coevaluation_eq`);
* `CategoryTheory.ExactPairing.leftDualHom_ext`: morphisms into a left dual agree once they agree
  after evaluation;
* `CategoryTheory.ExactPairing.leftMate`: the left adjoint mate with respect to explicit exact
  pairings, characterized by `CategoryTheory.ExactPairing.leftMate_comp_evaluation` and
  `CategoryTheory.ExactPairing.coevaluation_comp_leftMate`, with `leftMate_id`, `comp_leftMate`,
  the tensor product formulas `leftMate_whiskerLeft`, `leftMate_whiskerRight` and
  `leftMate_tensorHom`, and the structure-morphism formulas `leftMate_associator_hom`,
  `leftMate_leftUnitor_hom`, `leftMate_rightUnitor_hom`, `leftMate_leftUnitor_inv` and
  `leftMate_rightUnitor_inv`;
* `TauCeti.leftAdjointMate_eq_leftMate`, `CategoryTheory.ExactPairing.leftDualIso_hom` and
  `CategoryTheory.ExactPairing.leftDualIso_inv`: Mathlib's `leftAdjointMate` and `leftDualIso`
  as left mates;
* `CategoryTheory.ExactPairing.rightDualIso_hom_comp_rightMate` and
  `CategoryTheory.ExactPairing.leftDualIso_hom_comp_leftMate`: mates commute with the comparisons
  between duals;
* `CategoryTheory.ExactPairing.leftMate_rightDualIso_hom` and
  `CategoryTheory.ExactPairing.rightMate_leftDualIso_hom`: the opposite-handed mate of the
  comparison between two duals is an identity;
* `CategoryTheory.ExactPairing.leftMate_rightDualIso_inv` and
  `CategoryTheory.ExactPairing.rightMate_leftDualIso_inv`: the opposite-handed mate of the
  inverse comparison between two duals is the comparison between the two opposite-handed duals;
* `CategoryTheory.ExactPairing.rightMate_leftMate` and
  `CategoryTheory.ExactPairing.leftMate_rightMate`: for explicit pairings, taking the
  opposite-handed mate recovers the original morphism;
* `CategoryTheory.ExactPairing.rightMate_exactPairingCongrRight` and
  `CategoryTheory.ExactPairing.leftMate_exactPairingCongrLeft`: mates with respect to pairings
  transported along isomorphisms are conjugates of the untransported mates, with the one-sided
  versions `CategoryTheory.ExactPairing.rightMate_exactPairingCongrRight_left`,
  `CategoryTheory.ExactPairing.rightMate_exactPairingCongrLeft_left`,
  `CategoryTheory.ExactPairing.leftMate_exactPairingCongrLeft_left`,
  `CategoryTheory.ExactPairing.leftMate_exactPairingCongrRight_left` and their `_right`
  analogues, and `CategoryTheory.ExactPairing.tensor_exactPairingCongrRight_left` and
  `CategoryTheory.ExactPairing.tensor_exactPairingCongrRight_right` for tensor products of
  transported pairings;
* `CategoryTheory.ExactPairing.rightDualIso_trans`,
  `CategoryTheory.ExactPairing.rightDualIso_tensor` and
  `CategoryTheory.ExactPairing.rightDualIso_exactPairingCongrRight` and
  `CategoryTheory.ExactPairing.rightDualIso_exactPairingCongrLeft`: comparisons between right
  duals compose, are reversed tensor products on tensor product pairings, and absorb the transport
  of a pairing along an isomorphism, with the left dual analogues
  `CategoryTheory.ExactPairing.leftDualIso_trans`, `CategoryTheory.ExactPairing.leftDualIso_tensor`
  and `CategoryTheory.ExactPairing.leftDualIso_exactPairingCongrLeft`;
* `CategoryTheory.ExactPairing.rightDualIso_exactPairingCongrRight_tensor` and
  `CategoryTheory.ExactPairing.leftDualIso_exactPairingCongrLeft_tensor`: the comparison of the
  chosen dual of a tensor product with a transported tensor product pairing, through
  `CategoryTheory.rightDualTensorIso` and `CategoryTheory.leftDualTensorIso`;
* `CategoryTheory.Iso.hom_tensorHom_leftAdjointMate_inv_comp_evaluation` and
  `CategoryTheory.Iso.coevaluation_comp_leftAdjointMate_inv_tensorHom_hom`: transport of the
  evaluation and coevaluation of left duals along `X ≅ Y`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.10
* [leanprover-community/mathlib4#42145](https://github.com/leanprover-community/mathlib4/pull/42145),
  for the explicit-pairing form of `CategoryTheory.ExactPairing.leftHom_ext` and the two
  mate-inverse lemmas
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two morphisms into a right dual `Y` of `X` agree as soon as they agree after evaluation
against `X`. -/
theorem rightHom_ext {X Y A : C} [ExactPairing X Y] {f g : A ⟶ Y}
    (h : f ▷ X ≫ ε_ X Y = g ▷ X ≫ ε_ X Y) : f = g := by
  -- Mathlib states the transposition formula for an ambient right dual; `⟨Y⟩` makes the given
  -- pairing the ambient one, and its right dual is `Y` by definition.
  have := @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X A ⟨Y⟩
  rw [← cancel_mono (λ_ Y).inv]
  exact (this f).symm.trans ((congrArg _ h).trans (this g))

/-- Two morphisms out of the left member `X` of an exact pairing agree as soon as they agree
after the coevaluation of the pairing. -/
theorem leftHom_ext {X Y A : C} [ExactPairing X Y] {f g : X ⟶ A}
    (h : η_ X Y ≫ f ▷ Y = η_ X Y ≫ g ▷ Y) : f = g := by
  simpa using congrArg (tensorRightHomEquiv (𝟙_ C) X Y A).symm h

/-- Two morphisms out of the right member `Y` of an exact pairing `(X, Y)` agree as soon as they
agree after the coevaluation of the pairing. -/
theorem rightDualHom_ext {X Y A : C} [ExactPairing X Y] {f g : Y ⟶ A}
    (h : η_ X Y ≫ X ◁ f = η_ X Y ≫ X ◁ g) : f = g := by
  simpa using congrArg (tensorLeftHomEquiv (𝟙_ C) X Y A).symm h

/-- The evaluation of the tensor product pairing of `(X₁, Y₁)` and `(X₂, Y₂)`, written out as a
composite: associators, the evaluation of `(X₁, Y₁)` whiskered on both sides, a left unitor, and
the evaluation of `(X₂, Y₂)`. -/
theorem tensor_evaluation_eq_comp {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = (α_ _ _ _).hom ≫ Y₂ ◁ (α_ _ _ _).inv ≫
      Y₂ ◁ ε_ X₁ Y₁ ▷ X₂ ≫ Y₂ ◁ (λ_ X₂).hom ≫ ε_ X₂ Y₂ := by
  simp [tensor_evaluation, monoidalComp]

/-- The coevaluation of the tensor product pairing of `(X₁, Y₁)` and `(X₂, Y₂)`, written out as a
composite: the coevaluation of `(X₁, Y₁)`, a right unitor, the coevaluation of `(X₂, Y₂)`
whiskered on both sides, and associators. -/
theorem tensor_coevaluation_eq_comp {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] :
    η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = η_ X₁ Y₁ ≫ (ρ_ X₁).inv ▷ Y₁ ≫ (X₁ ◁ η_ X₂ Y₂) ▷ Y₁ ≫
      (α_ _ _ _).inv ▷ Y₁ ≫ (α_ _ _ _).hom := by
  simp [tensor_coevaluation, monoidalComp]

/-- The right adjoint mate `Y' ⟶ X'` of `f : X ⟶ Y`, with respect to explicitly given exact
pairings `(X, X')` and `(Y, Y')`: Mathlib's `CategoryTheory.rightAdjointMate` with the given
pairings made ambient. Stating it with the type `Y' ⟶ X'` keeps the duals `X'` and `Y'` visible
to rewriting: as a term `@rightAdjointMate C _ _ X Y ⟨X'⟩ ⟨Y'⟩ f`, its source and target are the
projections `HasRightDual.rightDual ⟨Y'⟩` and `HasRightDual.rightDual ⟨X'⟩`, and Mathlib's lemmas
about it do not rewrite against the evaluation `ε_ X X'` of the given pairing. -/
def rightMate {X X' Y Y' : C} (_ : ExactPairing X X') (_ : ExactPairing Y Y') (f : X ⟶ Y) :
    Y' ⟶ X' :=
  @rightAdjointMate C _ _ X Y ⟨X'⟩ ⟨Y'⟩ f

/-- The characteristic property of the right adjoint mate: evaluating it against `X` is the
same as evaluating against `Y` after applying `f`. -/
@[reassoc]
theorem rightMate_comp_evaluation {X X' Y Y' : C} (pX : ExactPairing X X')
    (pY : ExactPairing Y Y') (f : X ⟶ Y) :
    rightMate pX pY f ▷ X ≫ ε_ X X' = Y' ◁ f ≫ ε_ Y Y' :=
  @rightAdjointMate_comp_evaluation C _ _ X Y ⟨X'⟩ ⟨Y'⟩ f

/-- The characteristic property of the right adjoint mate, after a morphism `a : W ⟶ Y'` into the
dual of the target: evaluating `a` followed by the mate of `f : X ⟶ Y` against `X` is evaluating
`a` against `Y` after applying `f` to `X`. Morphisms into a right dual are compared in this form
via `CategoryTheory.ExactPairing.rightHom_ext`. -/
theorem whiskerRight_rightMate_evaluation {W X X' Y Y' : C} (pX : ExactPairing X X')
    (pY : ExactPairing Y Y') (a : W ⟶ Y') (f : X ⟶ Y) :
    a ▷ X ≫ rightMate pX pY f ▷ X ≫ ε_ X X' = W ◁ f ≫ a ▷ Y ≫ ε_ Y Y' := by
  rw [rightMate_comp_evaluation, whisker_exchange_assoc]

/-- The dual characterization of the right adjoint mate: applying it after the coevaluation of
`(Y, Y')` is the same as applying `f` after the coevaluation of `(X, X')`. -/
@[reassoc]
theorem coevaluation_comp_rightMate {X X' Y Y' : C} (pX : ExactPairing X X')
    (pY : ExactPairing Y Y') (f : X ⟶ Y) :
    η_ Y Y' ≫ Y ◁ rightMate pX pY f = η_ X X' ≫ f ▷ X' :=
  @coevaluation_comp_rightAdjointMate C _ _ X Y ⟨X'⟩ ⟨Y'⟩ f

/-- The mate of an identity is an identity. -/
@[simp]
theorem rightMate_id {X X' : C} (p : ExactPairing X X') : rightMate p p (𝟙 X) = 𝟙 X' :=
  @rightAdjointMate_id C _ _ X ⟨X'⟩

/-- Taking mates reverses composition. -/
theorem comp_rightMate {X X' Y Y' Z Z' : C} (pX : ExactPairing X X') (pY : ExactPairing Y Y')
    (pZ : ExactPairing Z Z') (f : X ⟶ Y) (g : Y ⟶ Z) :
    rightMate pX pZ (f ≫ g) = rightMate pY pZ g ≫ rightMate pX pY f :=
  @comp_rightAdjointMate C _ _ X Y Z ⟨X'⟩ ⟨Y'⟩ ⟨Z'⟩ f g

/-- The mate of `f ▷ Z` with respect to the tensor product pairings is `Z' ◁ fᘁ`. -/
@[simp]
theorem rightMate_whiskerRight {X X' Y Y' Z Z' : C} (pX : ExactPairing X X')
    (pY : ExactPairing Y Y') (pZ : ExactPairing Z Z') (f : X ⟶ Y) :
    rightMate (tensor : ExactPairing (X ⊗ Z) (Z' ⊗ X')) (tensor : ExactPairing (Y ⊗ Z) (Z' ⊗ Y'))
      (f ▷ Z) = Z' ◁ rightMate pX pY f := by
  refine rightHom_ext (X := X ⊗ Z) ?_
  rw [rightMate_comp_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ Z' ◁ ((Y' ◁ f ≫ ε_ Y Y') ▷ Z) ⊗≫ ε_ Z Z' := by
      rw [tensor_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ Z' ◁ ((rightMate pX pY f ▷ X ≫ ε_ X X') ▷ Z) ⊗≫ ε_ Z Z' := by
      rw [rightMate_comp_evaluation]
    _ = _ := by
      rw [tensor_evaluation]; monoidal

/-- The mate of `Z ◁ f` with respect to the tensor product pairings is `fᘁ ▷ Z'`. -/
@[simp]
theorem rightMate_whiskerLeft {X X' Y Y' Z Z' : C} (pX : ExactPairing X X')
    (pY : ExactPairing Y Y') (pZ : ExactPairing Z Z') (f : X ⟶ Y) :
    rightMate (tensor : ExactPairing (Z ⊗ X) (X' ⊗ Z')) (tensor : ExactPairing (Z ⊗ Y) (Y' ⊗ Z'))
      (Z ◁ f) = rightMate pX pY f ▷ Z' := by
  refine rightHom_ext (X := Z ⊗ X) ?_
  rw [rightMate_comp_evaluation]
  -- Slide `f` past the evaluation of `(Z, Z')`, take its mate, and slide the mate back.
  calc
    _ = (α_ (Y' ⊗ Z') Z X).inv ≫ ((Y' ⊗ Z') ⊗ Z) ◁ f ≫
          ((α_ Y' Z' Z).hom ≫ Y' ◁ ε_ Z Z' ≫ (ρ_ Y').hom) ▷ Y ≫ ε_ Y Y' := by
      rw [tensor_evaluation]; monoidal
    _ = (α_ (Y' ⊗ Z') Z X).inv ≫ ((α_ Y' Z' Z).hom ≫ Y' ◁ ε_ Z Z' ≫ (ρ_ Y').hom) ▷ X ≫
          rightMate pX pY f ▷ X ≫ ε_ X X' := by
      rw [whisker_exchange_assoc, rightMate_comp_evaluation]
    _ = (α_ (Y' ⊗ Z') Z X).inv ≫
          ((α_ Y' Z' Z).hom ≫ (rightMate pX pY f ▷ (Z' ⊗ Z) ≫ X' ◁ ε_ Z Z') ≫ (ρ_ X').hom) ▷ X ≫
          ε_ X X' := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [tensor_evaluation]; monoidal

/-- The mate of a tensor product of morphisms with respect to the tensor product pairings is the
tensor product of their mates, in the reverse order. -/
@[simp]
theorem rightMate_tensorHom {X₁ X₁' X₂ X₂' Y₁ Y₁' Y₂ Y₂' : C} (pX₁ : ExactPairing X₁ X₁')
    (pX₂ : ExactPairing X₂ X₂') (pY₁ : ExactPairing Y₁ Y₁') (pY₂ : ExactPairing Y₂ Y₂')
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    rightMate (tensor : ExactPairing (X₁ ⊗ X₂) (X₂' ⊗ X₁'))
      (tensor : ExactPairing (Y₁ ⊗ Y₂) (Y₂' ⊗ Y₁')) (f ⊗ₘ g) =
        rightMate pX₂ pY₂ g ⊗ₘ rightMate pX₁ pY₁ f := by
  rw [tensorHom_def, comp_rightMate (pY := (tensor : ExactPairing (Y₁ ⊗ X₂) (X₂' ⊗ Y₁'))),
    rightMate_whiskerLeft pX₂ pY₂ pY₁, rightMate_whiskerRight pX₁ pY₁ pX₂, ← tensorHom_def]

/-- The mate of the associator of `X`, `Y`, `Z` with respect to the tensor product pairings is the
associator of their duals. -/
@[simp]
theorem rightMate_associator_hom {X X' Y Y' Z Z' : C} (pX : ExactPairing X X')
    (pY : ExactPairing Y Y') (pZ : ExactPairing Z Z') :
    rightMate (tensor : ExactPairing ((X ⊗ Y) ⊗ Z) (Z' ⊗ Y' ⊗ X'))
      (tensor : ExactPairing (X ⊗ Y ⊗ Z) ((Z' ⊗ Y') ⊗ X')) (α_ X Y Z).hom =
        (α_ Z' Y' X').hom := by
  refine rightHom_ext (X := (X ⊗ Y) ⊗ Z) ?_
  rw [rightMate_comp_evaluation]
  simp only [tensor_evaluation]
  monoidal

/-- The mate of the left unitor of `X` with respect to the tensor product of the self-pairing
of the unit with `(X, X')` is the inverse right unitor of `X'`. -/
@[simp]
theorem rightMate_leftUnitor_hom {X X' : C} (pX : ExactPairing X X') :
    rightMate (tensor : ExactPairing (𝟙_ C ⊗ X) (X' ⊗ 𝟙_ C)) pX (λ_ X).hom = (ρ_ X').inv := by
  refine rightHom_ext (X := 𝟙_ C ⊗ X) ?_
  rw [rightMate_comp_evaluation]
  simp only [tensor_evaluation, TauCeti.ExactPairing.unit_evaluation]
  monoidal

/-- The mate of the right unitor of `X` with respect to the tensor product of `(X, X')` with the
self-pairing of the unit is the inverse left unitor of `X'`. -/
@[simp]
theorem rightMate_rightUnitor_hom {X X' : C} (pX : ExactPairing X X') :
    rightMate (tensor : ExactPairing (X ⊗ 𝟙_ C) (𝟙_ C ⊗ X')) pX (ρ_ X).hom = (λ_ X').inv := by
  refine rightHom_ext (X := X ⊗ 𝟙_ C) ?_
  rw [rightMate_comp_evaluation]
  simp only [tensor_evaluation, TauCeti.ExactPairing.unit_evaluation]
  monoidal

/-- The mate of the inverse left unitor of `X` with respect to `(X, X')` and the tensor product of
the self-pairing of the unit with `(X, X')` is the right unitor of `X'`. -/
@[simp]
theorem rightMate_leftUnitor_inv {X X' : C} (pX : ExactPairing X X') :
    rightMate pX (tensor : ExactPairing (𝟙_ C ⊗ X) (X' ⊗ 𝟙_ C)) (λ_ X).inv = (ρ_ X').hom := by
  have h := comp_rightMate pX (tensor : ExactPairing (𝟙_ C ⊗ X) (X' ⊗ 𝟙_ C)) pX (λ_ X).inv
    (λ_ X).hom
  rw [Iso.inv_hom_id, rightMate_id, rightMate_leftUnitor_hom] at h
  rw [← cancel_epi (ρ_ X').inv, ← h, Iso.inv_hom_id]

/-- The mate of the inverse right unitor of `X` with respect to `(X, X')` and the tensor product of
`(X, X')` with the self-pairing of the unit is the left unitor of `X'`. -/
@[simp]
theorem rightMate_rightUnitor_inv {X X' : C} (pX : ExactPairing X X') :
    rightMate pX (tensor : ExactPairing (X ⊗ 𝟙_ C) (𝟙_ C ⊗ X')) (ρ_ X).inv = (λ_ X').hom := by
  have h := comp_rightMate pX (tensor : ExactPairing (X ⊗ 𝟙_ C) (𝟙_ C ⊗ X')) pX (ρ_ X).inv
    (ρ_ X).hom
  rw [Iso.inv_hom_id, rightMate_id, rightMate_rightUnitor_hom] at h
  rw [← cancel_epi (λ_ X').inv, ← h, Iso.inv_hom_id]

/-- The comparison `rightDualIso p₁ p₂ : Y₁ ≅ Y₂` between two right duals of `X` is the mate of
the identity of `X`. -/
theorem rightDualIso_hom {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) :
    (rightDualIso p₁ p₂).hom = rightMate p₂ p₁ (𝟙 X) :=
  rightHom_ext (X := X) (by
    rw [rightMate_comp_evaluation]
    -- `rightDualIso` is defined as the mate of `𝟙 X` with `p₂` and `p₁` made ambient.
    exact @rightAdjointMate_comp_evaluation C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X))

/-- The inverse of the comparison `rightDualIso p₁ p₂ : Y₁ ≅ Y₂` is the mate of the identity of
`X` taken in the other direction. -/
theorem rightDualIso_inv {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) :
    (rightDualIso p₁ p₂).inv = rightMate p₁ p₂ (𝟙 X) :=
  -- `(rightDualIso p₁ p₂).inv` and `(rightDualIso p₂ p₁).hom` are the same mate of `𝟙 X`.
  rightDualIso_hom p₂ p₁

/-- Through the comparison `rightDualIso p₁ p₂ : Y₁ ≅ Y₂`, the evaluation of `p₂` is the
evaluation of `p₁`. -/
@[reassoc]
theorem rightDualIso_hom_whiskerRight_evaluation {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) : (rightDualIso p₁ p₂).hom ▷ X ≫ ε_ X Y₂ = ε_ X Y₁ := by
  rw [rightDualIso_hom, rightMate_comp_evaluation, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- Through the inverse comparison `(rightDualIso p₁ p₂).inv : Y₂ ⟶ Y₁`, the evaluation of `p₁` is
the evaluation of `p₂`. -/
@[reassoc]
theorem rightDualIso_inv_whiskerRight_evaluation {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) : (rightDualIso p₁ p₂).inv ▷ X ≫ ε_ X Y₁ = ε_ X Y₂ := by
  rw [rightDualIso_inv, ← rightDualIso_hom, rightDualIso_hom_whiskerRight_evaluation]

/-- Through the comparison `rightDualIso p₁ p₂ : Y₁ ≅ Y₂`, the coevaluation of `p₁` is the
coevaluation of `p₂`. -/
@[reassoc]
theorem coevaluation_comp_whiskerLeft_rightDualIso_hom {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) : η_ X Y₁ ≫ X ◁ (rightDualIso p₁ p₂).hom = η_ X Y₂ := by
  rw [rightDualIso_hom, coevaluation_comp_rightMate, id_whiskerRight, Category.comp_id]

/-- An exact pairing is determined by its evaluation: two exact pairings of `X` with `Y` that
have the same evaluation also have the same coevaluation. -/
theorem coevaluation_eq_of_evaluation_eq {X Y : C} (p₁ p₂ : ExactPairing X Y)
    (h : @evaluation C _ _ X Y p₁ = @evaluation C _ _ X Y p₂) :
    @coevaluation C _ _ X Y p₁ = @coevaluation C _ _ X Y p₂ := by
  -- The mate of `𝟙 X` from `p₁` to `p₂` pairs against `X` through the common evaluation, so it
  -- is `𝟙 Y`; it carries the coevaluation of `p₂` to that of `p₁`.
  let := p₁
  have hmate : rightMate p₁ p₂ (𝟙 X) = 𝟙 Y := rightHom_ext (X := X) (by
    rw [rightMate_comp_evaluation, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      id_whiskerRight, Category.id_comp, h])
  have hcoev := coevaluation_comp_rightMate p₁ p₂ (𝟙 X)
  rw [hmate, MonoidalCategory.whiskerLeft_id, Category.comp_id, id_whiskerRight,
    Category.comp_id] at hcoev
  exact hcoev.symm

/-- An exact pairing is determined by its coevaluation: two exact pairings of `X` with `Y` that
have the same coevaluation also have the same evaluation. -/
theorem evaluation_eq_of_coevaluation_eq {X Y : C} (p₁ p₂ : ExactPairing X Y)
    (h : @coevaluation C _ _ X Y p₁ = @coevaluation C _ _ X Y p₂) :
    @evaluation C _ _ X Y p₁ = @evaluation C _ _ X Y p₂ := by
  -- The mate of `𝟙 X` from `p₁` to `p₂` follows the common coevaluation, so it is `𝟙 Y`; it
  -- carries the evaluation of `p₂` to that of `p₁`.
  let := p₂
  have hmate : rightMate p₁ p₂ (𝟙 X) = 𝟙 Y := rightDualHom_ext (X := X) (by
    rw [coevaluation_comp_rightMate, id_whiskerRight, Category.comp_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id, h])
  have heval := rightMate_comp_evaluation p₁ p₂ (𝟙 X)
  rw [hmate, id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id,
    Category.id_comp] at heval
  exact heval

/-- Two exact pairings of `X` with `Y` with the same evaluation are equal. -/
theorem ext_of_evaluation_eq {X Y : C} (p₁ p₂ : ExactPairing X Y)
    (h : @evaluation C _ _ X Y p₁ = @evaluation C _ _ X Y p₂) : p₁ = p₂ := by
  have hc := coevaluation_eq_of_evaluation_eq p₁ p₂ h
  cases p₁
  cases p₂
  congr

/-- Two exact pairings of `X` with `Y` with the same coevaluation are equal. -/
theorem ext_of_coevaluation_eq {X Y : C} (p₁ p₂ : ExactPairing X Y)
    (h : @coevaluation C _ _ X Y p₁ = @coevaluation C _ _ X Y p₂) : p₁ = p₂ :=
  ext_of_evaluation_eq p₁ p₂ (evaluation_eq_of_coevaluation_eq p₁ p₂ h)

/-- Mates commute with the comparisons between right duals: replacing the right duals of the
source and the target of `f` changes its mate by the two comparisons. -/
@[reassoc]
theorem rightDualIso_hom_comp_rightMate {X X₁ X₂ Y Y₁ Y₂ : C} (pX₁ : ExactPairing X X₁)
    (pX₂ : ExactPairing X X₂) (pY₁ : ExactPairing Y Y₁) (pY₂ : ExactPairing Y Y₂) (f : X ⟶ Y) :
    (rightDualIso pY₁ pY₂).hom ≫ rightMate pX₂ pY₂ f =
      rightMate pX₁ pY₁ f ≫ (rightDualIso pX₁ pX₂).hom := by
  rw [rightDualIso_hom, rightDualIso_hom, ← comp_rightMate, ← comp_rightMate, Category.comp_id,
    Category.id_comp]

/-- The mate of the evaluation `ε_ X X' : X' ⊗ X ⟶ 𝟙_ C`, taken with respect to the tensor product
pairing of `(X', X'')` with `(X, X')` and the self-pairing of the unit, is the coevaluation
`η_ X' X'' : 𝟙_ C ⟶ X' ⊗ X''`. -/
theorem rightMate_evaluation {X X' X'' : C} (pX : ExactPairing X X') (pX' : ExactPairing X' X'') :
    rightMate (tensor : ExactPairing (X' ⊗ X) (X' ⊗ X'')) exactPairingUnit (ε_ X X') =
      η_ X' X'' := by
  refine rightHom_ext (X := X' ⊗ X) ?_
  rw [rightMate_comp_evaluation, tensor_evaluation, TauCeti.ExactPairing.unit_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (η_ X' X'' ▷ X' ⊗≫ X' ◁ ε_ X' X'') ▷ X ⊗≫ ε_ X X' := by
      rw [evaluation_coevaluation'']; monoidal
    _ = _ := by monoidal

/-- The mate of the coevaluation `η_ X X' : 𝟙_ C ⟶ X ⊗ X'`, taken with respect to the self-pairing
of the unit and the tensor product pairing of `(X, X')` with `(X', X'')`, is the evaluation
`ε_ X' X'' : X'' ⊗ X' ⟶ 𝟙_ C`. -/
theorem rightMate_coevaluation {X X' X'' : C} (pX : ExactPairing X X')
    (pX' : ExactPairing X' X'') :
    rightMate exactPairingUnit (tensor : ExactPairing (X ⊗ X') (X'' ⊗ X')) (η_ X X') =
      ε_ X' X'' := by
  refine rightHom_ext (X := 𝟙_ C) ?_
  rw [rightMate_comp_evaluation, tensor_evaluation, TauCeti.ExactPairing.unit_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ X'' ◁ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ⊗≫ ε_ X' X'' := by monoidal
    _ = _ := by
      rw [coevaluation_evaluation'']; monoidal

/-! ### Left adjoint mates -/

/-- Two morphisms into the left member `X` of an exact pairing `(X, Y)`, that is into a left dual
of `Y`, agree as soon as they agree after evaluation against `Y`. -/
theorem leftDualHom_ext {X Y A : C} [ExactPairing X Y] {f g : A ⟶ X}
    (h : Y ◁ f ≫ ε_ X Y = Y ◁ g ≫ ε_ X Y) : f = g := by
  -- Mathlib states the transposition formula for an ambient left dual; `⟨X⟩` makes the given
  -- pairing the ambient one, and its left dual is `X` by definition.
  have := @tensorLeftHomEquiv_whiskerLeft_comp_evaluation C _ _ A Y ⟨X⟩
  rw [← cancel_mono (ρ_ X).inv]
  exact (this f).symm.trans ((congrArg _ h).trans (this g))

/-- The left adjoint mate `Y' ⟶ X'` of `f : X ⟶ Y`, with respect to explicitly given exact
pairings `(X', X)` and `(Y', Y)`: Mathlib's `CategoryTheory.leftAdjointMate` with the given
pairings made ambient. As for `CategoryTheory.ExactPairing.rightMate`, the type `Y' ⟶ X'` keeps
the left duals `X'` and `Y'` visible to rewriting. -/
def leftMate {X X' Y Y' : C} (_ : ExactPairing X' X) (_ : ExactPairing Y' Y) (f : X ⟶ Y) :
    Y' ⟶ X' :=
  @leftAdjointMate C _ _ X Y ⟨X'⟩ ⟨Y'⟩ f

/-- The characteristic property of the left adjoint mate: evaluating it against `X` is the
same as evaluating against `Y` after applying `f`. -/
@[reassoc]
theorem leftMate_comp_evaluation {X X' Y Y' : C} (pX : ExactPairing X' X)
    (pY : ExactPairing Y' Y) (f : X ⟶ Y) :
    X ◁ leftMate pX pY f ≫ ε_ X' X = f ▷ Y' ≫ ε_ Y' Y :=
  @leftAdjointMate_comp_evaluation C _ _ X Y ⟨X'⟩ ⟨Y'⟩ f

/-- The dual characterization of the left adjoint mate: applying it after the coevaluation of
`(Y', Y)` is the same as applying `f` after the coevaluation of `(X', X)`. -/
@[reassoc]
theorem coevaluation_comp_leftMate {X X' Y Y' : C} (pX : ExactPairing X' X)
    (pY : ExactPairing Y' Y) (f : X ⟶ Y) :
    η_ Y' Y ≫ leftMate pX pY f ▷ Y = η_ X' X ≫ X' ◁ f :=
  @coevaluation_comp_leftAdjointMate C _ _ X Y ⟨X'⟩ ⟨Y'⟩ f

/-- The left mate of an identity is an identity. -/
@[simp]
theorem leftMate_id {X X' : C} (p : ExactPairing X' X) : leftMate p p (𝟙 X) = 𝟙 X' :=
  @leftAdjointMate_id C _ _ X ⟨X'⟩

/-- Taking left mates reverses composition. -/
theorem comp_leftMate {X X' Y Y' Z Z' : C} (pX : ExactPairing X' X) (pY : ExactPairing Y' Y)
    (pZ : ExactPairing Z' Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    leftMate pX pZ (f ≫ g) = leftMate pY pZ g ≫ leftMate pX pY f :=
  @comp_leftAdjointMate C _ _ X Y Z ⟨X'⟩ ⟨Y'⟩ ⟨Z'⟩ f g

/-- The left mate of `Z ◁ f` with respect to the tensor product pairings is `ᘁf ▷ Z'`. -/
@[simp]
theorem leftMate_whiskerLeft {X X' Y Y' Z Z' : C} (pX : ExactPairing X' X)
    (pY : ExactPairing Y' Y) (pZ : ExactPairing Z' Z) (f : X ⟶ Y) :
    leftMate (tensor : ExactPairing (X' ⊗ Z') (Z ⊗ X)) (tensor : ExactPairing (Y' ⊗ Z') (Z ⊗ Y))
      (Z ◁ f) = leftMate pX pY f ▷ Z' := by
  refine leftDualHom_ext (Y := Z ⊗ X) ?_
  rw [leftMate_comp_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ Z ◁ ((f ▷ Y' ≫ ε_ Y' Y) ▷ Z') ⊗≫ ε_ Z' Z := by
      rw [tensor_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ ((X ◁ leftMate pX pY f ≫ ε_ X' X) ▷ Z') ⊗≫ ε_ Z' Z := by
      rw [leftMate_comp_evaluation]
    _ = _ := by
      rw [tensor_evaluation]; monoidal

/-- The left mate of `f ▷ Z` with respect to the tensor product pairings is `Z' ◁ ᘁf`. -/
@[simp]
theorem leftMate_whiskerRight {X X' Y Y' Z Z' : C} (pX : ExactPairing X' X)
    (pY : ExactPairing Y' Y) (pZ : ExactPairing Z' Z) (f : X ⟶ Y) :
    leftMate (tensor : ExactPairing (Z' ⊗ X') (X ⊗ Z)) (tensor : ExactPairing (Z' ⊗ Y') (Y ⊗ Z))
      (f ▷ Z) = Z' ◁ leftMate pX pY f := by
  refine leftDualHom_ext (Y := X ⊗ Z) ?_
  rw [leftMate_comp_evaluation]
  -- Slide `f` past the evaluation of `(Z', Z)`, take its left mate, and slide the mate back.
  calc
    _ = (α_ X Z (Z' ⊗ Y')).hom ≫ f ▷ (Z ⊗ Z' ⊗ Y') ≫
          Y ◁ ((α_ Z Z' Y').inv ≫ ε_ Z' Z ▷ Y' ≫ (λ_ Y').hom) ≫ ε_ Y' Y := by
      rw [tensor_evaluation]; monoidal
    _ = (α_ X Z (Z' ⊗ Y')).hom ≫ X ◁ ((α_ Z Z' Y').inv ≫ ε_ Z' Z ▷ Y' ≫ (λ_ Y').hom) ≫
          X ◁ leftMate pX pY f ≫ ε_ X' X := by
      rw [← whisker_exchange_assoc, leftMate_comp_evaluation]
    _ = (α_ X Z (Z' ⊗ Y')).hom ≫
          X ◁ ((α_ Z Z' Y').inv ≫ ((Z ⊗ Z') ◁ leftMate pX pY f ≫ ε_ Z' Z ▷ X') ≫ (λ_ X').hom) ≫
          ε_ X' X := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [tensor_evaluation]; monoidal

/-- The left mate of a tensor product of morphisms with respect to the tensor product pairings
is the tensor product of their left mates, in the reverse order. -/
@[simp]
theorem leftMate_tensorHom {X₁ X₁' X₂ X₂' Y₁ Y₁' Y₂ Y₂' : C} (pX₁ : ExactPairing X₁' X₁)
    (pX₂ : ExactPairing X₂' X₂) (pY₁ : ExactPairing Y₁' Y₁) (pY₂ : ExactPairing Y₂' Y₂)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    leftMate (tensor : ExactPairing (X₂' ⊗ X₁') (X₁ ⊗ X₂))
      (tensor : ExactPairing (Y₂' ⊗ Y₁') (Y₁ ⊗ Y₂)) (f ⊗ₘ g) =
        leftMate pX₂ pY₂ g ⊗ₘ leftMate pX₁ pY₁ f := by
  rw [tensorHom_def, comp_leftMate (pY := (tensor : ExactPairing (X₂' ⊗ Y₁') (Y₁ ⊗ X₂))),
    leftMate_whiskerLeft pX₂ pY₂ pY₁, leftMate_whiskerRight pX₁ pY₁ pX₂, ← tensorHom_def]

/-- The left mate of the associator of `X`, `Y`, `Z` with respect to the tensor product pairings
is the associator of their left duals. -/
@[simp]
theorem leftMate_associator_hom {X X' Y Y' Z Z' : C} (pX : ExactPairing X' X)
    (pY : ExactPairing Y' Y) (pZ : ExactPairing Z' Z) :
    leftMate (tensor : ExactPairing (Z' ⊗ Y' ⊗ X') ((X ⊗ Y) ⊗ Z))
      (tensor : ExactPairing ((Z' ⊗ Y') ⊗ X') (X ⊗ Y ⊗ Z)) (α_ X Y Z).hom =
        (α_ Z' Y' X').hom := by
  refine leftDualHom_ext (Y := (X ⊗ Y) ⊗ Z) ?_
  rw [leftMate_comp_evaluation]
  simp only [tensor_evaluation]
  monoidal

/-- The left mate of the left unitor of `X` with respect to the tensor product of the
self-pairing of the unit with `(X', X)` is the inverse right unitor of `X'`. -/
@[simp]
theorem leftMate_leftUnitor_hom {X X' : C} (pX : ExactPairing X' X) :
    leftMate (tensor : ExactPairing (X' ⊗ 𝟙_ C) (𝟙_ C ⊗ X)) pX (λ_ X).hom = (ρ_ X').inv := by
  refine leftDualHom_ext (Y := 𝟙_ C ⊗ X) ?_
  rw [leftMate_comp_evaluation]
  simp only [tensor_evaluation, TauCeti.ExactPairing.unit_evaluation]
  monoidal

/-- The left mate of the right unitor of `X` with respect to the tensor product of `(X', X)`
with the self-pairing of the unit is the inverse left unitor of `X'`. -/
@[simp]
theorem leftMate_rightUnitor_hom {X X' : C} (pX : ExactPairing X' X) :
    leftMate (tensor : ExactPairing (𝟙_ C ⊗ X') (X ⊗ 𝟙_ C)) pX (ρ_ X).hom = (λ_ X').inv := by
  refine leftDualHom_ext (Y := X ⊗ 𝟙_ C) ?_
  rw [leftMate_comp_evaluation]
  simp only [tensor_evaluation, TauCeti.ExactPairing.unit_evaluation]
  monoidal

/-- The left mate of the inverse left unitor of `X` with respect to `(X', X)` and the tensor
product of the self-pairing of the unit with `(X', X)` is the right unitor of `X'`. -/
@[simp]
theorem leftMate_leftUnitor_inv {X X' : C} (pX : ExactPairing X' X) :
    leftMate pX (tensor : ExactPairing (X' ⊗ 𝟙_ C) (𝟙_ C ⊗ X)) (λ_ X).inv = (ρ_ X').hom := by
  have h := comp_leftMate pX (tensor : ExactPairing (X' ⊗ 𝟙_ C) (𝟙_ C ⊗ X)) pX (λ_ X).inv
    (λ_ X).hom
  rw [Iso.inv_hom_id, leftMate_id, leftMate_leftUnitor_hom] at h
  rw [← cancel_epi (ρ_ X').inv, ← h, Iso.inv_hom_id]

/-- The left mate of the inverse right unitor of `X` with respect to `(X', X)` and the tensor
product of `(X', X)` with the self-pairing of the unit is the left unitor of `X'`. -/
@[simp]
theorem leftMate_rightUnitor_inv {X X' : C} (pX : ExactPairing X' X) :
    leftMate pX (tensor : ExactPairing (𝟙_ C ⊗ X') (X ⊗ 𝟙_ C)) (ρ_ X).inv = (λ_ X').hom := by
  have h := comp_leftMate pX (tensor : ExactPairing (𝟙_ C ⊗ X') (X ⊗ 𝟙_ C)) pX (ρ_ X).inv
    (ρ_ X).hom
  rw [Iso.inv_hom_id, leftMate_id, leftMate_rightUnitor_hom] at h
  rw [← cancel_epi (λ_ X').inv, ← h, Iso.inv_hom_id]

/-- The comparison `leftDualIso p₁ p₂ : X₁ ≅ X₂` between two left duals of `Y` is the left mate
of the identity of `Y`. -/
theorem leftDualIso_hom {X₁ X₂ Y : C} (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y) :
    (leftDualIso p₁ p₂).hom = leftMate p₂ p₁ (𝟙 Y) :=
  leftDualHom_ext (Y := Y) (by
    rw [leftMate_comp_evaluation]
    -- `leftDualIso` is defined as the left mate of `𝟙 Y` with `p₂` and `p₁` made ambient.
    exact @leftAdjointMate_comp_evaluation C _ _ Y Y ⟨X₂⟩ ⟨X₁⟩ (𝟙 Y))

/-- The inverse of the comparison `leftDualIso p₁ p₂ : X₁ ≅ X₂` is the left mate of the identity
of `Y` taken in the other direction. -/
theorem leftDualIso_inv {X₁ X₂ Y : C} (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y) :
    (leftDualIso p₁ p₂).inv = leftMate p₁ p₂ (𝟙 Y) :=
  -- `(leftDualIso p₁ p₂).inv` and `(leftDualIso p₂ p₁).hom` are the same left mate of `𝟙 Y`.
  leftDualIso_hom p₂ p₁

/-- Through the comparison `leftDualIso p₁ p₂ : X₁ ≅ X₂`, the evaluation of `p₂` is the
evaluation of `p₁`. -/
@[reassoc]
theorem whiskerLeft_leftDualIso_hom_evaluation {X₁ X₂ Y : C} (p₁ : ExactPairing X₁ Y)
    (p₂ : ExactPairing X₂ Y) : Y ◁ (leftDualIso p₁ p₂).hom ≫ ε_ X₂ Y = ε_ X₁ Y := by
  rw [leftDualIso_hom, leftMate_comp_evaluation, id_whiskerRight, Category.id_comp]

/-- Through the comparison `leftDualIso p₁ p₂ : X₁ ≅ X₂`, the coevaluation of `p₁` is the
coevaluation of `p₂`. -/
@[reassoc]
theorem coevaluation_comp_leftDualIso_hom_whiskerRight {X₁ X₂ Y : C} (p₁ : ExactPairing X₁ Y)
    (p₂ : ExactPairing X₂ Y) : η_ X₁ Y ≫ (leftDualIso p₁ p₂).hom ▷ Y = η_ X₂ Y := by
  rw [leftDualIso_hom, coevaluation_comp_leftMate, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

/-- Left mates commute with the comparisons between left duals: replacing the left duals of the
source and the target of `f` changes its left mate by the two comparisons. -/
@[reassoc]
theorem leftDualIso_hom_comp_leftMate {X X₁ X₂ Y Y₁ Y₂ : C} (pX₁ : ExactPairing X₁ X)
    (pX₂ : ExactPairing X₂ X) (pY₁ : ExactPairing Y₁ Y) (pY₂ : ExactPairing Y₂ Y) (f : X ⟶ Y) :
    (leftDualIso pY₁ pY₂).hom ≫ leftMate pX₂ pY₂ f =
      leftMate pX₁ pY₁ f ≫ (leftDualIso pX₁ pX₂).hom := by
  rw [leftDualIso_hom, leftDualIso_hom, ← comp_leftMate, ← comp_leftMate, Category.comp_id,
    Category.id_comp]

/-- If `X` has two right duals `Y₁` and `Y₂`, then taking the left mate with respect to `(X, Y₁)`
turns the comparison `rightDualIso p₁ p₂ : Y₁ ≅ Y₂` into the identity, transported to the pairing
`(X, Y₂)`. With `q = p₂`, the left mate of the comparison is `𝟙 X`. -/
theorem leftMate_rightDualIso_hom {X Y₁ Y₂ Z : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) (q : ExactPairing Z Y₂) :
    leftMate p₁ q (rightDualIso p₁ p₂).hom = leftMate p₂ q (𝟙 Y₂) := by
  have h : leftMate p₁ p₂ (rightDualIso p₁ p₂).hom = 𝟙 X :=
    leftDualHom_ext (Y := Y₁) (by
      rw [leftMate_comp_evaluation, rightDualIso_hom_whiskerRight_evaluation,
        MonoidalCategory.whiskerLeft_id, Category.id_comp])
  rw [← Category.comp_id (rightDualIso p₁ p₂).hom, comp_leftMate p₁ p₂ q, h, Category.comp_id]

/-- If `Y` has two left duals `X₁` and `X₂`, then taking the right mate with respect to `(X₁, Y)`
turns the comparison `leftDualIso p₁ p₂ : X₁ ≅ X₂` into the identity, transported to the pairing
`(X₂, Y)`. With `q = p₂`, the right mate of the comparison is `𝟙 Y`. -/
theorem rightMate_leftDualIso_hom {X₁ X₂ Y Z : C} (p₁ : ExactPairing X₁ Y)
    (p₂ : ExactPairing X₂ Y) (q : ExactPairing X₂ Z) :
    rightMate p₁ q (leftDualIso p₁ p₂).hom = rightMate p₂ q (𝟙 X₂) := by
  have h : rightMate p₁ p₂ (leftDualIso p₁ p₂).hom = 𝟙 Y :=
    rightHom_ext (X := X₁) (by
      rw [rightMate_comp_evaluation, leftDualIso_hom, leftMate_comp_evaluation])
  rw [← Category.comp_id (leftDualIso p₁ p₂).hom, comp_rightMate p₁ p₂ q, h, Category.comp_id]

/-- If `X` has two right duals `Y₁` and `Y₂` and `Z` is a left dual of `Y₁`, then the left mate
of the inverse comparison `Y₂ ⟶ Y₁` is the comparison `leftDualIso q p₁ : Z ≅ X` of the two left
duals of `Y₁`. -/
theorem leftMate_rightDualIso_inv {X Y₁ Y₂ Z : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) (q : ExactPairing Z Y₁) :
    leftMate p₂ q (rightDualIso p₁ p₂).inv = (leftDualIso q p₁).hom := by
  rw [rightDualIso_inv, ← rightDualIso_hom, leftMate_rightDualIso_hom, ← leftDualIso_hom]

/-- If `Y` has two left duals `X₁` and `X₂` and `Z` is a right dual of `X₁`, then the right mate
of the inverse comparison `X₂ ⟶ X₁` is the comparison `rightDualIso q p₁ : Z ≅ Y` of the two
right duals of `X₁`. -/
theorem rightMate_leftDualIso_inv {X₁ X₂ Y Z : C} (p₁ : ExactPairing X₁ Y)
    (p₂ : ExactPairing X₂ Y) (q : ExactPairing X₁ Z) :
    rightMate p₂ q (leftDualIso p₁ p₂).inv = (rightDualIso q p₁).hom := by
  rw [leftDualIso_inv, ← leftDualIso_hom, rightMate_leftDualIso_hom, ← rightDualIso_hom]

/-- Taking the right mate undoes taking the left mate, for explicitly given pairings. -/
@[simp]
theorem rightMate_leftMate {X X' Y Y' : C} (pX : ExactPairing X' X) (pY : ExactPairing Y' Y)
    (f : X ⟶ Y) : rightMate pY pX (leftMate pX pY f) = f :=
  rightHom_ext (X := Y') (by rw [rightMate_comp_evaluation, leftMate_comp_evaluation])

/-- Taking the left mate undoes taking the right mate, for explicitly given pairings. -/
@[simp]
theorem leftMate_rightMate {X X' Y Y' : C} (pX : ExactPairing X X') (pY : ExactPairing Y Y')
    (f : X ⟶ Y) : leftMate pY pX (rightMate pX pY f) = f :=
  leftDualHom_ext (Y := Y') (by rw [leftMate_comp_evaluation, rightMate_comp_evaluation])

/-- Taking right mates is injective, for explicitly given pairings: the left mate is a left
inverse. -/
theorem rightMate_injective {X X' Y Y' : C} (pX : ExactPairing X X') (pY : ExactPairing Y Y') :
    Function.Injective (rightMate pX pY) :=
  Function.LeftInverse.injective (leftMate_rightMate pX pY)

/-- The left mate out of a pairing transported along an isomorphism `i` of its left member is
the untransported left mate followed by `i.inv`. -/
theorem leftMate_exactPairingCongrLeft_left {X Y X₁ X₂ Z : C} (p : ExactPairing X₂ X)
    (q : ExactPairing Z Y) (i : X₁ ≅ X₂) (f : X ⟶ Y) :
    leftMate (@exactPairingCongrLeft C _ _ X₁ X₂ X p i) q f = leftMate p q f ≫ i.inv := by
  refine @leftDualHom_ext C _ _ X₁ X Z (exactPairingCongrLeft i) _ _ ?_
  rw [leftMate_comp_evaluation, TauCeti.exactPairingCongrLeft_evaluation]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc]
  rw [leftMate_comp_evaluation]

/-- The left mate into a pairing transported along an isomorphism `j` of its left member is
the untransported left mate preceded by `j.hom`. -/
theorem leftMate_exactPairingCongrLeft_right {X X' Y Z₁ Z₂ : C} (p : ExactPairing X' X)
    (q : ExactPairing Z₂ Y) (j : Z₁ ≅ Z₂) (f : X ⟶ Y) :
    leftMate p (@exactPairingCongrLeft C _ _ Z₁ Z₂ Y q j) f = j.hom ≫ leftMate p q f := by
  refine leftDualHom_ext (Y := X) ?_
  rw [leftMate_comp_evaluation, TauCeti.exactPairingCongrLeft_evaluation,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, leftMate_comp_evaluation,
    ← whisker_exchange_assoc]

/-- The left mate with respect to pairings transported along isomorphisms of their left
members is the untransported left mate, conjugated by those isomorphisms. -/
theorem leftMate_exactPairingCongrLeft {X Y X₁ X₂ Z₁ Z₂ : C} (p : ExactPairing X₂ X)
    (q : ExactPairing Z₂ Y) (i : X₁ ≅ X₂) (j : Z₁ ≅ Z₂) (f : X ⟶ Y) :
    leftMate (@exactPairingCongrLeft C _ _ X₁ X₂ X p i)
        (@exactPairingCongrLeft C _ _ Z₁ Z₂ Y q j) f =
      j.hom ≫ leftMate p q f ≫ i.inv := by
  rw [leftMate_exactPairingCongrLeft_left, leftMate_exactPairingCongrLeft_right,
    Category.assoc]

/-- The left mate out of a pairing transported along an isomorphism `i` of its right member is
the untransported left mate of `i.inv ≫ f`. -/
theorem leftMate_exactPairingCongrRight_left {X₁ X₂ X' Y Y' : C} (p : ExactPairing X' X₂)
    (q : ExactPairing Y' Y) (i : X₁ ≅ X₂) (f : X₁ ⟶ Y) :
    leftMate (@exactPairingCongrRight C _ _ X' X₁ X₂ p i) q f = leftMate p q (i.inv ≫ f) := by
  refine @leftDualHom_ext C _ _ X' X₁ Y' (exactPairingCongrRight i) _ _ ?_
  rw [leftMate_comp_evaluation, TauCeti.exactPairingCongrRight_evaluation,
    whisker_exchange_assoc, leftMate_comp_evaluation, ← comp_whiskerRight_assoc,
    Iso.hom_inv_id_assoc]

/-- The left mate into a pairing transported along an isomorphism `j` of its right member is
the untransported left mate of `f ≫ j.hom`. -/
theorem leftMate_exactPairingCongrRight_right {X X' Y₁ Y₂ Y' : C} (p : ExactPairing X' X)
    (q : ExactPairing Y' Y₂) (j : Y₁ ≅ Y₂) (f : X ⟶ Y₁) :
    leftMate p (@exactPairingCongrRight C _ _ Y' Y₁ Y₂ q j) f = leftMate p q (f ≫ j.hom) := by
  refine leftDualHom_ext (Y := X) ?_
  rw [leftMate_comp_evaluation, leftMate_comp_evaluation,
    TauCeti.exactPairingCongrRight_evaluation, comp_whiskerRight_assoc]

/-- The right mate out of a pairing transported along an isomorphism `i` of its right member is
the untransported mate followed by `i.inv`. -/
theorem rightMate_exactPairingCongrRight_left {X Y Y₁ Y₂ Z : C} (p : ExactPairing X Y₂)
    (q : ExactPairing Y Z) (i : Y₁ ≅ Y₂) (f : X ⟶ Y) :
    rightMate (@exactPairingCongrRight C _ _ X Y₁ Y₂ p i) q f = rightMate p q f ≫ i.inv := by
  refine @rightHom_ext C _ _ X Y₁ Z (exactPairingCongrRight i) _ _ ?_
  rw [rightMate_comp_evaluation, TauCeti.exactPairingCongrRight_evaluation]
  simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
  rw [rightMate_comp_evaluation]

/-- The right mate into a pairing transported along an isomorphism `j` of its right member is
the untransported mate preceded by `j.hom`. -/
theorem rightMate_exactPairingCongrRight_right {X X' Y Z₁ Z₂ : C} (p : ExactPairing X X')
    (q : ExactPairing Y Z₂) (j : Z₁ ≅ Z₂) (f : X ⟶ Y) :
    rightMate p (@exactPairingCongrRight C _ _ Y Z₁ Z₂ q j) f = j.hom ≫ rightMate p q f := by
  refine rightHom_ext (X := X) ?_
  rw [rightMate_comp_evaluation, TauCeti.exactPairingCongrRight_evaluation, comp_whiskerRight,
    Category.assoc, rightMate_comp_evaluation, whisker_exchange_assoc]

/-- The right mate with respect to pairings transported along isomorphisms of their right
members is the untransported mate, conjugated by those isomorphisms. -/
theorem rightMate_exactPairingCongrRight {X Y Y₁ Y₂ Z₁ Z₂ : C} (p : ExactPairing X Y₂)
    (q : ExactPairing Y Z₂) (i : Y₁ ≅ Y₂) (j : Z₁ ≅ Z₂) (f : X ⟶ Y) :
    rightMate (@exactPairingCongrRight C _ _ X Y₁ Y₂ p i)
        (@exactPairingCongrRight C _ _ Y Z₁ Z₂ q j) f =
      j.hom ≫ rightMate p q f ≫ i.inv := by
  rw [rightMate_exactPairingCongrRight_left, rightMate_exactPairingCongrRight_right,
    Category.assoc]

/-- The right mate out of a pairing transported along an isomorphism `i` of its left member is
the untransported mate of `i.inv ≫ f`. -/
theorem rightMate_exactPairingCongrLeft_left {X₁ X₂ X' Y Y' : C} (p : ExactPairing X₂ X')
    (q : ExactPairing Y Y') (i : X₁ ≅ X₂) (f : X₁ ⟶ Y) :
    rightMate (@exactPairingCongrLeft C _ _ X₁ X₂ X' p i) q f = rightMate p q (i.inv ≫ f) := by
  refine @rightHom_ext C _ _ X₁ X' Y' (exactPairingCongrLeft i) _ _ ?_
  rw [rightMate_comp_evaluation, TauCeti.exactPairingCongrLeft_evaluation,
    ← whisker_exchange_assoc, rightMate_comp_evaluation, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.hom_inv_id_assoc]

/-- The right mate into a pairing transported along an isomorphism `j` of its left member is
the untransported mate of `f ≫ j.hom`. -/
theorem rightMate_exactPairingCongrLeft_right {X X' Y₁ Y₂ Y' : C} (p : ExactPairing X X')
    (q : ExactPairing Y₂ Y') (j : Y₁ ≅ Y₂) (f : X ⟶ Y₁) :
    rightMate p (@exactPairingCongrLeft C _ _ Y₁ Y₂ Y' q j) f = rightMate p q (f ≫ j.hom) := by
  refine rightHom_ext (X := X) ?_
  rw [rightMate_comp_evaluation, rightMate_comp_evaluation,
    TauCeti.exactPairingCongrLeft_evaluation, MonoidalCategory.whiskerLeft_comp_assoc]

/-- Tensoring a pairing transported along `i : Y₁ ≅ Y₁'` with a second pairing transports the
tensor product pairing along `Y₂ ◁ i`. -/
theorem tensor_exactPairingCongrRight_left {X₁ X₂ Y₁ Y₁' Y₂ : C} (p : ExactPairing X₁ Y₁')
    (q : ExactPairing X₂ Y₂) (i : Y₁ ≅ Y₁') :
    (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ (@exactPairingCongrRight C _ _ X₁ Y₁ Y₁' p i) q) =
      @exactPairingCongrRight C _ _ _ _ _ (@ExactPairing.tensor C _ _ X₁ X₂ Y₁' Y₂ p q)
        (whiskerLeftIso Y₂ i) := by
  refine ext_of_evaluation_eq _ _ ?_
  rw [TauCeti.exactPairingCongrRight_evaluation]
  simp only [tensor_evaluation, TauCeti.exactPairingCongrRight_evaluation, whiskerLeftIso_hom]
  monoidal

/-- Tensoring a pairing with a second pairing transported along `j : Y₂ ≅ Y₂'` transports the
tensor product pairing along `j ▷ Y₁`. -/
theorem tensor_exactPairingCongrRight_right {X₁ X₂ Y₁ Y₂ Y₂' : C} (p : ExactPairing X₁ Y₁)
    (q : ExactPairing X₂ Y₂') (j : Y₂ ≅ Y₂') :
    (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ p (@exactPairingCongrRight C _ _ X₂ Y₂ Y₂' q j)) =
      @exactPairingCongrRight C _ _ _ _ _ (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂' p q)
        (whiskerRightIso j Y₁) := by
  refine ext_of_coevaluation_eq _ _ ?_
  rw [TauCeti.exactPairingCongrRight_coevaluation]
  simp only [tensor_coevaluation, TauCeti.exactPairingCongrRight_coevaluation,
    whiskerRightIso_inv]
  monoidal

end CategoryTheory.ExactPairing

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Mathlib's right adjoint mate is the mate with respect to the ambient right duals. -/
theorem rightAdjointMate_eq_rightMate {X Y : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) :
    fᘁ = ExactPairing.rightMate HasRightDual.exact HasRightDual.exact f :=
  ExactPairing.rightHom_ext (X := X) (by
    rw [rightAdjointMate_comp_evaluation, ExactPairing.rightMate_comp_evaluation])

/-- Mathlib's left adjoint mate is the left mate with respect to the ambient left duals. -/
theorem leftAdjointMate_eq_leftMate {X Y : C} [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y) :
    (ᘁf) = ExactPairing.leftMate HasLeftDual.exact HasLeftDual.exact f :=
  ExactPairing.leftDualHom_ext (Y := X) (by
    rw [leftAdjointMate_comp_evaluation, ExactPairing.leftMate_comp_evaluation])

/-- The right adjoint mate of a transport is the transport along the induced equality of right
duals. -/
@[simp]
theorem eqToHom_rightAdjointMate [RightRigidCategory C] {X Y : C} (h : X = Y) :
    (eqToHom h)ᘁ = eqToHom (congrArg (fun Z : C ↦ (Zᘁ : C)) h.symm) := by
  subst h
  simp

/-- The left adjoint mate of a transport is the transport along the induced equality of left
duals. -/
@[simp]
theorem eqToHom_leftAdjointMate [LeftRigidCategory C] {X Y : C} (h : X = Y) :
    (ᘁ(eqToHom h)) = eqToHom (congrArg (fun Z : C ↦ (ᘁZ : C)) h.symm) := by
  subst h
  simp

end TauCeti

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An isomorphism `X ≅ Y` induces an isomorphism `Yᘁ ≅ Xᘁ` of right duals, whose components are
the right adjoint mates of those of `X ≅ Y`. -/
def Iso.rightAdjointMate {X Y : C} [HasRightDual X] [HasRightDual Y] (e : X ≅ Y) : Yᘁ ≅ Xᘁ where
  hom := e.homᘁ
  inv := e.invᘁ
  hom_inv_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]

/-- The component of `Iso.rightAdjointMate e` is the right adjoint mate of that of `e`. -/
@[simp]
theorem Iso.rightAdjointMate_hom {X Y : C} [HasRightDual X] [HasRightDual Y] (e : X ≅ Y) :
    e.rightAdjointMate.hom = e.homᘁ :=
  (rfl)

/-- The inverse of `Iso.rightAdjointMate e` is the right adjoint mate of the inverse of `e`. -/
@[simp]
theorem Iso.rightAdjointMate_inv {X Y : C} [HasRightDual X] [HasRightDual Y] (e : X ≅ Y) :
    e.rightAdjointMate.inv = e.invᘁ :=
  (rfl)

end CategoryTheory

namespace CategoryTheory.ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Calculus of the comparisons between duals -/

/-- The comparisons between three right duals of `X` compose. -/
@[simp]
theorem rightDualIso_trans {X Y₁ Y₂ Y₃ : C} (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂)
    (p₃ : ExactPairing X Y₃) : rightDualIso p₁ p₂ ≪≫ rightDualIso p₂ p₃ = rightDualIso p₁ p₃ := by
  ext
  rw [Iso.trans_hom, rightDualIso_hom, rightDualIso_hom, rightDualIso_hom, ← comp_rightMate,
    Category.comp_id]

/-- The comparisons between three left duals of `Y` compose. -/
@[simp]
theorem leftDualIso_trans {X₁ X₂ X₃ Y : C} (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y)
    (p₃ : ExactPairing X₃ Y) : leftDualIso p₁ p₂ ≪≫ leftDualIso p₂ p₃ = leftDualIso p₁ p₃ := by
  ext
  rw [Iso.trans_hom, leftDualIso_hom, leftDualIso_hom, leftDualIso_hom, ← comp_leftMate,
    Category.comp_id]

/-- The comparison between two tensor product pairings on `X₁ ⊗ X₂` is the reversed tensor
product of the comparisons between the pairings of the factors. -/
@[simp]
theorem rightDualIso_tensor {X₁ X₂ Y₁ Y₂ Y₁' Y₂' : C} (p₁ : ExactPairing X₁ Y₁)
    (p₂ : ExactPairing X₂ Y₂) (q₁ : ExactPairing X₁ Y₁') (q₂ : ExactPairing X₂ Y₂') :
    rightDualIso (@tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂) (@tensor C _ _ X₁ X₂ Y₁' Y₂' q₁ q₂) =
      rightDualIso p₂ q₂ ⊗ᵢ rightDualIso p₁ q₁ := by
  ext
  rw [rightDualIso_hom, tensorIso_hom, rightDualIso_hom, rightDualIso_hom, ← rightMate_tensorHom,
    id_tensorHom_id]

/-- The comparison between two tensor product pairings with `Y₁ ⊗ Y₂` is the reversed tensor
product of the comparisons between the pairings of the factors. -/
@[simp]
theorem leftDualIso_tensor {X₁ X₂ X₁' X₂' Y₁ Y₂ : C} (p₁ : ExactPairing X₁ Y₁)
    (p₂ : ExactPairing X₂ Y₂) (q₁ : ExactPairing X₁' Y₁) (q₂ : ExactPairing X₂' Y₂) :
    leftDualIso (@tensor C _ _ X₂ X₁ Y₂ Y₁ p₂ p₁) (@tensor C _ _ X₂' X₁' Y₂ Y₁ q₂ q₁) =
      leftDualIso p₂ q₂ ⊗ᵢ leftDualIso p₁ q₁ := by
  ext
  rw [leftDualIso_hom, tensorIso_hom, leftDualIso_hom, leftDualIso_hom, ← leftMate_tensorHom,
    id_tensorHom_id]

/-- Comparing a right dual of `X` with a pairing transported along `i : Y₂ ≅ Y₂'` goes through
the comparison with the untransported pairing, followed by the inverse of `i`. -/
@[simp]
theorem rightDualIso_exactPairingCongrRight {X Y₁ Y₂ Y₂' : C} (p : ExactPairing X Y₁)
    (q : ExactPairing X Y₂') (i : Y₂ ≅ Y₂') :
    rightDualIso p (@exactPairingCongrRight C _ _ X Y₂ Y₂' q i) = rightDualIso p q ≪≫ i.symm := by
  ext
  refine @rightHom_ext C _ _ X Y₂ Y₁ (exactPairingCongrRight i) _ _ ?_
  rw [rightDualIso_hom_whiskerRight_evaluation, Iso.trans_hom, Iso.symm_hom,
    TauCeti.exactPairingCongrRight_evaluation]
  simp [rightDualIso_hom_whiskerRight_evaluation]

/-- Transporting the left member of an exact pairing transports its right-dual comparison by the
mate. -/
@[simp]
theorem rightDualIso_exactPairingCongrLeft {X X' Y : C} [HasRightDual X] [HasRightDual X']
    (p : ExactPairing X' Y) (i : X ≅ X') :
    rightDualIso (@exactPairingCongrLeft C _ _ X X' Y p i) HasRightDual.exact =
      rightDualIso p HasRightDual.exact ≪≫ i.rightAdjointMate := by
  refine Iso.ext (ExactPairing.rightHom_ext (X := X) ?_)
  rw [ExactPairing.rightDualIso_hom_whiskerRight_evaluation, Iso.trans_hom,
    Iso.rightAdjointMate_hom, comp_whiskerRight, Category.assoc,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    ExactPairing.rightDualIso_hom_whiskerRight_evaluation]
  -- The remaining evaluation is the defining evaluation of exactPairingCongrLeft.
  rfl


/-- Comparing a left dual of `Y` with a pairing transported along `i : X₂ ≅ X₂'` goes through
the comparison with the untransported pairing, followed by the inverse of `i`. -/
@[simp]
theorem leftDualIso_exactPairingCongrLeft {X₁ X₂ X₂' Y : C} (p : ExactPairing X₁ Y)
    (q : ExactPairing X₂' Y) (i : X₂ ≅ X₂') :
    leftDualIso p (@exactPairingCongrLeft C _ _ X₂ X₂' Y q i) = leftDualIso p q ≪≫ i.symm := by
  ext
  refine @leftDualHom_ext C _ _ X₂ Y X₁ (exactPairingCongrLeft i) _ _ ?_
  rw [leftDualIso_hom, leftMate_comp_evaluation, Iso.trans_hom, Iso.symm_hom,
    TauCeti.exactPairingCongrLeft_evaluation]
  simp [leftDualIso_hom, leftMate_comp_evaluation]

/-- Comparing the chosen right dual of `X₁ ⊗ X₂` with a tensor product pairing transported along
`i : Y ≅ Y₂ ⊗ Y₁` goes through the reversal `rightDualTensorIso` of the chosen dual of the tensor
product, the reversed tensor product of the comparisons for the factors, and the inverse of `i`. -/
theorem rightDualIso_exactPairingCongrRight_tensor {X₁ X₂ Y₁ Y₂ Y : C} [HasRightDual X₁]
    [HasRightDual X₂] [HasRightDual (X₁ ⊗ X₂)] (q₁ : ExactPairing X₁ Y₁) (q₂ : ExactPairing X₂ Y₂)
    (i : Y ≅ Y₂ ⊗ Y₁) :
    rightDualIso HasRightDual.exact
        (@exactPairingCongrRight C _ _ (X₁ ⊗ X₂) Y (Y₂ ⊗ Y₁) (@tensor C _ _ X₁ X₂ Y₁ Y₂ q₁ q₂) i) =
      rightDualTensorIso X₁ X₂ ≪≫
        (rightDualIso HasRightDual.exact q₂ ⊗ᵢ rightDualIso HasRightDual.exact q₁) ≪≫ i.symm := by
  rw [rightDualIso_exactPairingCongrRight,
    ← rightDualIso_trans _ (@tensor C _ _ X₁ X₂ X₁ᘁ X₂ᘁ HasRightDual.exact HasRightDual.exact),
    rightDualIso_tensor, Iso.trans_assoc, rightDualTensorIso]

/-- Comparing the chosen left dual of `Y₁ ⊗ Y₂` with a tensor product pairing transported along
`i : X ≅ X₂ ⊗ X₁` goes through the reversal `leftDualTensorIso` of the chosen dual of the tensor
product, the reversed tensor product of the comparisons for the factors, and the inverse of `i`. -/
theorem leftDualIso_exactPairingCongrLeft_tensor {X₁ X₂ Y₁ Y₂ X : C} [HasLeftDual Y₁]
    [HasLeftDual Y₂] [HasLeftDual (Y₁ ⊗ Y₂)] (q₁ : ExactPairing X₁ Y₁) (q₂ : ExactPairing X₂ Y₂)
    (i : X ≅ X₂ ⊗ X₁) :
    leftDualIso HasLeftDual.exact
        (@exactPairingCongrLeft C _ _ X (X₂ ⊗ X₁) (Y₁ ⊗ Y₂) (@tensor C _ _ X₂ X₁ Y₂ Y₁ q₂ q₁) i) =
      leftDualTensorIso Y₁ Y₂ ≪≫
        (leftDualIso HasLeftDual.exact q₂ ⊗ᵢ leftDualIso HasLeftDual.exact q₁) ≪≫ i.symm := by
  rw [leftDualIso_exactPairingCongrLeft,
    ← leftDualIso_trans _ (@tensor C _ _ (ᘁY₂) (ᘁY₁) Y₂ Y₁ HasLeftDual.exact HasLeftDual.exact),
    leftDualIso_tensor, Iso.trans_assoc, leftDualTensorIso]

end CategoryTheory.ExactPairing

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Taking the left adjoint mate of a right adjoint mate recovers the original morphism. -/
@[simp]
theorem leftAdjointMate_rightAdjointMate {X Y : C} [HasRightDual X] [HasRightDual Y]
    (f : X ⟶ Y) : leftAdjointMate (fᘁ) = f := by
  rw [TauCeti.rightAdjointMate_eq_rightMate, TauCeti.leftAdjointMate_eq_leftMate]
  exact ExactPairing.leftMate_rightMate _ _ f

/-- Taking the right adjoint mate of a left adjoint mate recovers the original morphism. -/
@[simp]
theorem rightAdjointMate_leftAdjointMate {X Y : C} [HasLeftDual X] [HasLeftDual Y]
    (f : X ⟶ Y) : rightAdjointMate (leftAdjointMate f) = f := by
  rw [TauCeti.leftAdjointMate_eq_leftMate, TauCeti.rightAdjointMate_eq_rightMate]
  exact ExactPairing.rightMate_leftMate _ _ f

/-- Taking right adjoint mates is injective: the left adjoint mate is a left inverse. -/
theorem rightAdjointMate_injective {X Y : C} [HasRightDual X] [HasRightDual Y] :
    Function.Injective (rightAdjointMate : (X ⟶ Y) → (Yᘁ ⟶ Xᘁ)) :=
  Function.LeftInverse.injective leftAdjointMate_rightAdjointMate

/-- An isomorphism `a : X ≅ Y`, applied to `X` and through the mate of its inverse to `Xᘁ`, carries
the evaluation of `(Y, Yᘁ)` back to the evaluation of `(X, Xᘁ)`. -/
@[reassoc]
theorem Iso.rightAdjointMate_inv_tensorHom_hom_comp_evaluation {X Y : C} [HasRightDual X]
    [HasRightDual Y] (a : X ≅ Y) : (a.invᘁ ⊗ₘ a.hom) ≫ ε_ Y Yᘁ = ε_ X Xᘁ := by
  rw [tensorHom_def'_assoc, rightAdjointMate_comp_evaluation, ← whiskerLeft_comp_assoc,
    a.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- An isomorphism `a : X ≅ Y`, applied to `X` and through the mate of its inverse to `Xᘁ`, carries
the coevaluation of `(X, Xᘁ)` to the coevaluation of `(Y, Yᘁ)`. -/
@[reassoc]
theorem Iso.coevaluation_comp_hom_tensorHom_rightAdjointMate_inv {X Y : C} [HasRightDual X]
    [HasRightDual Y] (a : X ≅ Y) : η_ X Xᘁ ≫ (a.hom ⊗ₘ a.invᘁ) = η_ Y Yᘁ := by
  rw [tensorHom_def', coevaluation_comp_rightAdjointMate_assoc, ← comp_whiskerRight,
    a.inv_hom_id, id_whiskerRight, Category.comp_id]

/-- Transporting a self-duality by an isomorphism transports both legs of its cup. -/
@[reassoc]
theorem Iso.coevaluation_comp_whiskerLeft_selfDuality_inv {X Y : C} [HasRightDual X]
    [HasRightDual Y] (r : X ≅ Xᘁ) (e : X ≅ Y) :
    η_ Y Yᘁ ≫ Y ◁ (e.symm ≪≫ r ≪≫ e.symm.rightAdjointMate).inv =
      (η_ X Xᘁ ≫ X ◁ r.inv) ≫ (e.hom ⊗ₘ e.hom) := by
  simp only [Iso.trans_inv, Iso.rightAdjointMate_inv, Iso.symm_inv,
    MonoidalCategory.whiskerLeft_comp,
    coevaluation_comp_rightAdjointMate_assoc, tensorHom_def, Category.assoc,
    whisker_exchange_assoc]

/-- An isomorphism `X ≅ Y` induces an isomorphism `ᘁY ≅ ᘁX` of left duals, whose components are
the left adjoint mates of those of `X ≅ Y`. -/
def Iso.leftAdjointMate {X Y : C} [HasLeftDual X] [HasLeftDual Y] (e : X ≅ Y) :
    (ᘁY : C) ≅ (ᘁX : C) where
  hom := ᘁe.hom
  inv := ᘁe.inv
  hom_inv_id := by rw [← comp_leftAdjointMate, e.inv_hom_id, leftAdjointMate_id]
  inv_hom_id := by rw [← comp_leftAdjointMate, e.hom_inv_id, leftAdjointMate_id]

/-- The component of `Iso.leftAdjointMate e` is the left adjoint mate of that of `e`. -/
@[simp]
theorem Iso.leftAdjointMate_hom {X Y : C} [HasLeftDual X] [HasLeftDual Y] (e : X ≅ Y) :
    e.leftAdjointMate.hom = ᘁe.hom :=
  (rfl)

/-- The inverse of `Iso.leftAdjointMate e` is the left adjoint mate of the inverse of `e`. -/
@[simp]
theorem Iso.leftAdjointMate_inv {X Y : C} [HasLeftDual X] [HasLeftDual Y] (e : X ≅ Y) :
    e.leftAdjointMate.inv = ᘁe.inv :=
  (rfl)

/-- An isomorphism `a : X ≅ Y`, applied to `X` and through the left mate of its inverse to `ᘁX`,
carries the evaluation of `(ᘁY, Y)` back to the evaluation of `(ᘁX, X)`. -/
@[reassoc]
theorem Iso.hom_tensorHom_leftAdjointMate_inv_comp_evaluation {X Y : C} [HasLeftDual X]
    [HasLeftDual Y] (a : X ≅ Y) : (a.hom ⊗ₘ (ᘁa.inv)) ≫ ε_ (ᘁY) Y = ε_ (ᘁX) X := by
  rw [tensorHom_def_assoc, leftAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc,
    a.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- An isomorphism `a : X ≅ Y`, applied to `X` and through the left mate of its inverse to `ᘁX`,
carries the coevaluation of `(ᘁX, X)` to the coevaluation of `(ᘁY, Y)`. -/
@[reassoc]
theorem Iso.coevaluation_comp_leftAdjointMate_inv_tensorHom_hom {X Y : C} [HasLeftDual X]
    [HasLeftDual Y] (a : X ≅ Y) : η_ (ᘁX) X ≫ ((ᘁa.inv) ⊗ₘ a.hom) = η_ (ᘁY) Y := by
  rw [tensorHom_def, coevaluation_comp_leftAdjointMate_assoc, ← whiskerLeft_comp,
    a.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

end CategoryTheory
