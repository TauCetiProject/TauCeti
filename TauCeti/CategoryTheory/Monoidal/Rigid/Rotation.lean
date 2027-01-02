/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# Rotation of morphisms with three legs

In a monoidal category let `X`, `Y`, `Z` have duals. A morphism `f : X ⊗ Y ⟶ Z` can be turned by a
third of a full turn into a morphism `Y ⊗ Z' ⟶ X'`, and a morphism `g : Z ⟶ X ⊗ Y` into a morphism
`X' ⟶ Y ⊗ Z'`. The first rotation uses pairings in which `X` and `Z` are the right duals of `X'` and
`Z'`, the second one pairings in which they are the left duals.

The two rotations are compatible with closing up: `g ≫ f`, closed up along `Z`, is
`corotate g ≫ rotate f`, closed up along `X'`. Three rotations are a full turn, and give the double
right adjoint mate of `g` and the double left adjoint mate of `f` for the tensor product pairings.
So on morphisms `X ⊗ Y ⟶ Z` the double right adjoint mate is the inverse of three rotations, and on
morphisms `Z ⟶ X ⊗ Y` the double left adjoint mate is.
No pivotal structure is assumed, so a full turn need not be the identity.

The rotation of morphisms `X ⊗ Y ⟶ Z` is a bijection onto the morphisms `Y ⊗ Z' ⟶ X'`. Its inverse
is a composite of two Frobenius reciprocities. For right duals it is the mate
`(Y ⊗ B ⟶ A) ≃ (Aᘁ ⊗ Y ⟶ Bᘁ)`. In the same way the rotation of morphisms `Z ⟶ X ⊗ Y` is a bijection
onto the morphisms `X' ⟶ Y ⊗ Z'`, and for left duals its inverse is the mate
`(A ⟶ Y ⊗ B) ≃ (ᘁB ⟶ ᘁA ⊗ Y)`.

In a monoidal preadditive category the rotations are additive, and in a monoidal `R`-linear category
they are `R`-linear.

## Main definitions

* `CategoryTheory.ExactPairing.rotate`: the rotation of `f : X ⊗ Y ⟶ Z`.
* `CategoryTheory.ExactPairing.unrotateEquiv`: the bijection inverse to `rotate`, and
  `CategoryTheory.ExactPairing.unrotateLinearEquiv`, the same as a linear equivalence.
* `CategoryTheory.ExactPairing.corotate`: the rotation of `g : Z ⟶ X ⊗ Y`.
* `CategoryTheory.ExactPairing.uncorotateEquiv`: the bijection inverse to `corotate`, and
  `CategoryTheory.ExactPairing.uncorotateLinearEquiv`, the same as a linear equivalence.

## Main results

* `CategoryTheory.ExactPairing.tensorLeftHomEquiv_unrotateEquiv` and
  `CategoryTheory.ExactPairing.tensorRightHomEquiv_unrotateEquiv`: `unrotateEquiv` and Frobenius
  reciprocity.
* `CategoryTheory.ExactPairing.whiskerLeft_comp_unrotateEquiv`,
  `CategoryTheory.ExactPairing.unrotateEquiv_comp` and
  `CategoryTheory.ExactPairing.unrotateEquiv_comp_rightMate`: naturality of `unrotateEquiv`.
* `CategoryTheory.ExactPairing.unrotateEquiv_tensor`,
  `CategoryTheory.ExactPairing.unrotateEquiv_leftUnitor` and
  `CategoryTheory.ExactPairing.unrotateEquiv_rightUnitor`: its values at composites and unitors.
* `CategoryTheory.ExactPairing.tensorLeftHomEquiv_symm_uncorotateEquiv` and
  `CategoryTheory.ExactPairing.tensorRightHomEquiv_symm_uncorotateEquiv`: `uncorotateEquiv` and
  Frobenius reciprocity.
* `CategoryTheory.ExactPairing.uncorotateEquiv_comp_whiskerLeft`,
  `CategoryTheory.ExactPairing.uncorotateEquiv_comp` and
  `CategoryTheory.ExactPairing.leftMate_comp_uncorotateEquiv`: naturality of `uncorotateEquiv`.
* `CategoryTheory.ExactPairing.uncorotateEquiv_tensor`,
  `CategoryTheory.ExactPairing.uncorotateEquiv_leftUnitor_inv` and
  `CategoryTheory.ExactPairing.uncorotateEquiv_rightUnitor_inv`: its values at composites and
  inverses of unitors.
* `CategoryTheory.ExactPairing.coevaluation_comp_corotate_comp_rotate_evaluation` and
  `CategoryTheory.ExactPairing.coevaluation_comp_uncorotateEquiv_comp_unrotateEquiv_evaluation`: the
  compatibility with closing up, for the rotations and for their inverses.
* `CategoryTheory.ExactPairing.corotate_corotate_corotate_eq_rightMate_rightMate` and
  `CategoryTheory.ExactPairing.rotate_rotate_rotate_eq_leftMate_leftMate`: three rotations are
  the double mate.
* `CategoryTheory.ExactPairing.rightMate_rightMate_rotate_rotate_rotate` and
  `CategoryTheory.ExactPairing.rotate_rotate_rotate_rightMate_rightMate`: on `X ⊗ Y ⟶ Z`, the double
  right adjoint mate and three rotations are inverse to each other.
* `CategoryTheory.ExactPairing.leftMate_leftMate_corotate_corotate_corotate` and
  `CategoryTheory.ExactPairing.corotate_corotate_corotate_leftMate_leftMate`: on `Z ⟶ X ⊗ Y`, the
  double left adjoint mate and three rotations are inverse to each other.
* `CategoryTheory.ExactPairing.rotate_add`, `CategoryTheory.ExactPairing.rotate_sum`,
  `CategoryTheory.ExactPairing.rotate_smul`, and the same for `unrotateEquiv`, `corotate` and
  `uncorotateEquiv`: linearity.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.2, for the rotation of splitting and fusion spaces.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X X' X'' Y Y' Y'' Z Z' Z'' : C}

/-- The rotation `Y ⊗ Z' ⟶ X'` of a morphism `f : X ⊗ Y ⟶ Z`: the coevaluation `𝟙 ⟶ X' ⊗ X`,
followed by `f` and by the evaluation `Z ⊗ Z' ⟶ 𝟙`. -/
def rotate (_ : ExactPairing X' X) (_ : ExactPairing Z' Z) (f : X ⊗ Y ⟶ Z) : Y ⊗ Z' ⟶ X' :=
  tensorLeftHomEquiv (Y ⊗ Z') X' X (𝟙_ C) ((α_ X Y Z').inv ≫ f ▷ Z' ≫ ε_ Z' Z) ≫ (ρ_ X').hom

/-- The rotation of `f`, written out. -/
theorem rotate_eq (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z) (f : X ⊗ Y ⟶ Z) :
    rotate pX pZ f = (λ_ (Y ⊗ Z')).inv ≫ η_ X' X ▷ (Y ⊗ Z') ≫ (α_ X' X (Y ⊗ Z')).hom ≫
      X' ◁ ((α_ X Y Z').inv ≫ f ▷ Z' ≫ ε_ Z' Z) ≫ (ρ_ X').hom := by
  dsimp only [rotate, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  simp only [Category.assoc]

/-- The characteristic property of the rotation of `f`: its evaluation against `X` is the evaluation
of `f` against `Z'`. -/
@[reassoc]
theorem whiskerLeft_rotate_comp_evaluation (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z)
    (f : X ⊗ Y ⟶ Z) :
    X ◁ rotate pX pZ f ≫ ε_ X' X = (α_ X Y Z').inv ≫ f ▷ Z' ≫ ε_ Z' Z := by
  -- Mathlib states the transposition formula for an ambient left dual; `⟨X'⟩` makes the given
  -- pairing the ambient one, and its left dual is `X'` by definition.
  have h := @tensorLeftHomEquiv_whiskerLeft_comp_evaluation C _ _ (Y ⊗ Z') X ⟨X'⟩ (rotate pX pZ f)
  refine (tensorLeftHomEquiv (Y ⊗ Z') X' X (𝟙_ C)).injective (h.trans ?_)
  simp only [rotate, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The rotation `X' ⟶ Y ⊗ Z'` of a morphism `g : Z ⟶ X ⊗ Y`: the coevaluation `𝟙 ⟶ Z ⊗ Z'`,
followed by `g` and by the evaluation `X' ⊗ X ⟶ 𝟙`. -/
def corotate (_ : ExactPairing X X') (_ : ExactPairing Z Z') (g : Z ⟶ X ⊗ Y) : X' ⟶ Y ⊗ Z' :=
  (ρ_ X').inv ≫ (tensorLeftHomEquiv (𝟙_ C) X X' (Y ⊗ Z')).symm
    (η_ Z Z' ≫ g ▷ Z' ≫ (α_ X Y Z').hom)

/-- The rotation of `g`, written out. -/
theorem corotate_eq (pX : ExactPairing X X') (pZ : ExactPairing Z Z') (g : Z ⟶ X ⊗ Y) :
    corotate pX pZ g = (ρ_ X').inv ≫ X' ◁ (η_ Z Z' ≫ g ▷ Z' ≫ (α_ X Y Z').hom) ≫
      (α_ X' X (Y ⊗ Z')).inv ≫ ε_ X X' ▷ (Y ⊗ Z') ≫ (λ_ (Y ⊗ Z')).hom :=
  (rfl)

/-- The characteristic property of the rotation of `g`: applying it after the coevaluation of `X`
is applying `g` after the coevaluation of `Z`. -/
@[reassoc]
theorem coevaluation_comp_whiskerLeft_corotate (pX : ExactPairing X X') (pZ : ExactPairing Z Z')
    (g : Z ⟶ X ⊗ Y) :
    η_ X X' ≫ X ◁ corotate pX pZ g = η_ Z Z' ≫ g ▷ Z' ≫ (α_ X Y Z').hom := by
  apply (tensorLeftHomEquiv (𝟙_ C) X X' (Y ⊗ Z')).symm.injective
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft, corotate, Iso.hom_inv_id_assoc]

/-- The rotation of `g`, as a composite of two Frobenius reciprocities: `X` is moved from the target
to the source, and then `Z` from the source to the target. -/
theorem corotate_eq_tensorRightHomEquiv (pX : ExactPairing X X') (pZ : ExactPairing Z Z')
    (g : Z ⟶ X ⊗ Y) :
    corotate pX pZ g = tensorRightHomEquiv X' Z Z' Y ((tensorLeftHomEquiv Z X X' Y).symm g) := by
  refine rightDualHom_ext (X := X) ?_
  rw [coevaluation_comp_whiskerLeft_corotate,
    ← TauCeti.coevaluation_whiskerRight_tensorLeftHomEquiv, Equiv.apply_symm_apply]

/-- Evaluating the rotation of `g` against `Z` is evaluating `g` against `X'`. -/
@[reassoc]
theorem corotate_whiskerRight_comp_evaluation (pX : ExactPairing X X') (pZ : ExactPairing Z Z')
    (g : Z ⟶ X ⊗ Y) :
    corotate pX pZ g ▷ Z ≫ (α_ Y Z' Z).hom ≫ Y ◁ ε_ Z Z' =
      X' ◁ g ≫ (α_ X' X Y).inv ≫ ε_ X X' ▷ Y ≫ (λ_ Y).hom ≫ (ρ_ Y).inv := by
  have h := (tensorRightHomEquiv X' Z Z' Y).symm_apply_apply ((tensorLeftHomEquiv Z X X' Y).symm g)
  rw [← corotate_eq_tensorRightHomEquiv pX pZ] at h
  -- Written out, `h` is the claim followed by the right unitor of `Y`.
  dsimp only [tensorRightHomEquiv, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk] at h
  rw [← cancel_mono (ρ_ Y).hom]
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h

/-- The rotation of `f`, as a composite of two Frobenius reciprocities: `X` is moved from the source
to the target, and then `Z` from the target to the source. -/
theorem rotate_eq_tensorRightHomEquiv_symm (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z)
    (f : X ⊗ Y ⟶ Z) :
    rotate pX pZ f = (tensorRightHomEquiv Y Z' Z X').symm (tensorLeftHomEquiv Y X' X Z f) := by
  rw [rotate_eq]
  dsimp only [tensorRightHomEquiv, tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  calc
    _ = 𝟙 _ ⊗≫ η_ X' X ▷ Y ▷ Z' ⊗≫ X' ◁ f ▷ Z' ⊗≫ X' ◁ ε_ Z' Z ⊗≫ 𝟙 _ := by
      simp only [whiskerLeft_comp]
      monoidal
    _ = _ := by
      simp only [comp_whiskerRight]
      monoidal

/-- Applying the rotation of `f` after the coevaluation of `Z'` is applying `f` after the
coevaluation of `X'`. -/
@[reassoc]
theorem whiskerLeft_coevaluation_comp_rotate_whiskerRight (pX : ExactPairing X' X)
    (pZ : ExactPairing Z' Z) (f : X ⊗ Y ⟶ Z) :
    Y ◁ η_ Z' Z ≫ (α_ Y Z' Z).inv ≫ rotate pX pZ f ▷ Z =
      (ρ_ Y).hom ≫ (λ_ Y).inv ≫ η_ X' X ▷ Y ≫ (α_ X' X Y).hom ≫ X' ◁ f := by
  have h := (tensorRightHomEquiv Y Z' Z X').apply_symm_apply (tensorLeftHomEquiv Y X' X Z f)
  rw [← rotate_eq_tensorRightHomEquiv_symm pX pZ] at h
  -- Written out, `h` is the claim preceded by the inverse right unitor of `Y`.
  dsimp only [tensorRightHomEquiv, tensorLeftHomEquiv, Equiv.coe_fn_mk] at h
  rw [← cancel_epi (ρ_ Y).inv]
  simpa only [Iso.inv_hom_id_assoc] using h

/-- The bijection inverse to the rotation: it sends `g : Y ⊗ Z' ⟶ X'` to the morphism `X ⊗ Y ⟶ Z`
whose rotation is `g`. It is a composite of two Frobenius reciprocities: `Z'` is moved from the
source to the target, and then `X'` from the target to the source. For the pairings of `A` and `B`
with their right duals it is the mate `(Y ⊗ B ⟶ A) ≃ (Aᘁ ⊗ Y ⟶ Bᘁ)`. -/
def unrotateEquiv (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z) :
    (Y ⊗ Z' ⟶ X') ≃ (X ⊗ Y ⟶ Z) where
  toFun g := (tensorLeftHomEquiv Y X' X Z).symm (tensorRightHomEquiv Y Z' Z X' g)
  invFun := rotate pX pZ
  left_inv g := by
    rw [rotate_eq_tensorRightHomEquiv_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  right_inv f := by
    simp only [rotate_eq_tensorRightHomEquiv_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- `unrotateEquiv`, as a composite of two Frobenius reciprocities. -/
theorem unrotateEquiv_apply (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z)
    (g : Y ⊗ Z' ⟶ X') :
    unrotateEquiv pX pZ g =
      (tensorLeftHomEquiv Y X' X Z).symm (tensorRightHomEquiv Y Z' Z X' g) :=
  (rfl)

/-- The inverse of `CategoryTheory.ExactPairing.unrotateEquiv` is the rotation. -/
@[simp]
theorem unrotateEquiv_symm_apply (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z)
    (f : X ⊗ Y ⟶ Z) : (unrotateEquiv pX pZ).symm f = rotate pX pZ f :=
  (rfl)

/-- The rotation of `unrotateEquiv pX pZ g` is `g`. -/
@[simp]
theorem rotate_unrotateEquiv (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z)
    (g : Y ⊗ Z' ⟶ X') : rotate pX pZ (unrotateEquiv pX pZ g) = g :=
  (unrotateEquiv pX pZ).symm_apply_apply g

/-- Every `f : X ⊗ Y ⟶ Z` is recovered from its rotation. -/
@[simp]
theorem unrotateEquiv_rotate (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z)
    (f : X ⊗ Y ⟶ Z) : unrotateEquiv pX pZ (rotate pX pZ f) = f :=
  (unrotateEquiv pX pZ).apply_symm_apply f

/-- `unrotateEquiv pX pZ g` corresponds to the same morphism `Y ⟶ X' ⊗ Z` as `g`. -/
@[simp]
theorem tensorLeftHomEquiv_unrotateEquiv (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z)
    (g : Y ⊗ Z' ⟶ X') :
    tensorLeftHomEquiv Y X' X Z (unrotateEquiv pX pZ g) = tensorRightHomEquiv Y Z' Z X' g :=
  (tensorLeftHomEquiv Y X' X Z).apply_symm_apply _

/-- Evaluating `unrotateEquiv pX pZ g` against `Z'` is evaluating `g` against `X`. -/
@[reassoc]
theorem unrotateEquiv_whiskerRight_evaluation (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z)
    (g : Y ⊗ Z' ⟶ X') :
    unrotateEquiv pX pZ g ▷ Z' ≫ ε_ Z' Z = (α_ X Y Z').hom ≫ X ◁ g ≫ ε_ X' X := by
  have h := whiskerLeft_rotate_comp_evaluation pX pZ (unrotateEquiv pX pZ g)
  rw [rotate_unrotateEquiv] at h
  rw [h, Iso.hom_inv_id_assoc]

/-- Applying `unrotateEquiv pX pZ g` after the coevaluation of `X'` is applying `g` after the
coevaluation of `Z'`. -/
@[reassoc]
theorem coevaluation_whiskerRight_comp_whiskerLeft_unrotateEquiv (pX : ExactPairing X' X)
    (pZ : ExactPairing Z' Z) (g : Y ⊗ Z' ⟶ X') :
    η_ X' X ▷ Y ≫ (α_ X' X Y).hom ≫ X' ◁ unrotateEquiv pX pZ g =
      (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ η_ Z' Z ≫ (α_ Y Z' Z).inv ≫ g ▷ Z := by
  have h := whiskerLeft_coevaluation_comp_rotate_whiskerRight pX pZ (unrotateEquiv pX pZ g)
  rw [rotate_unrotateEquiv] at h
  rw [h, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- `unrotateEquiv` is natural in `Y`. -/
@[reassoc]
theorem whiskerLeft_comp_unrotateEquiv {Y₁ : C} (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z)
    (h : Y ⟶ Y₁) (g : Y₁ ⊗ Z' ⟶ X') :
    X ◁ h ≫ unrotateEquiv pX pZ g = unrotateEquiv pX pZ (h ▷ Z' ≫ g) := by
  refine rightHom_ext (X := Z') ?_
  rw [comp_whiskerRight_assoc, unrotateEquiv_whiskerRight_evaluation,
    unrotateEquiv_whiskerRight_evaluation, associator_naturality_middle_assoc,
    whiskerLeft_comp_assoc]

/-- `unrotateEquiv` is natural in `X'`. -/
theorem unrotateEquiv_comp {W W' : C} (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z)
    (pW : ExactPairing W' W) (g : Y ⊗ Z' ⟶ X') (f : X' ⟶ W') :
    unrotateEquiv pW pZ (g ≫ f) = rightMate pX pW f ▷ Y ≫ unrotateEquiv pX pZ g := by
  refine rightHom_ext (X := Z') ?_
  rw [unrotateEquiv_whiskerRight_evaluation, comp_whiskerRight_assoc,
    unrotateEquiv_whiskerRight_evaluation, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, rightMate_comp_evaluation, whiskerLeft_comp_assoc]

/-- `unrotateEquiv` is natural in `Z'`. -/
@[reassoc]
theorem unrotateEquiv_comp_rightMate {W W' : C} (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z)
    (pW : ExactPairing W' W) (g : Y ⊗ Z' ⟶ X') (h : W' ⟶ Z') :
    unrotateEquiv pX pZ g ≫ rightMate pW pZ h = unrotateEquiv pX pW (Y ◁ h ≫ g) := by
  refine rightHom_ext (X := W') ?_
  rw [comp_whiskerRight_assoc, rightMate_comp_evaluation, ← whisker_exchange_assoc,
    unrotateEquiv_whiskerRight_evaluation, unrotateEquiv_whiskerRight_evaluation,
    associator_naturality_right_assoc, whiskerLeft_comp_assoc]

/-- `unrotateEquiv` of a composite `(Y ⊗ V) ⊗ Z' ⟶ Y ⊗ W' ⟶ X'` is the composite of the values of
`unrotateEquiv` at its factors. -/
theorem unrotateEquiv_tensor {V W W' : C} (pX : ExactPairing X' X) (pW : ExactPairing W' W)
    (pZ : ExactPairing Z' Z) (g : Y ⊗ W' ⟶ X') (g' : V ⊗ Z' ⟶ W') :
    unrotateEquiv pX pZ ((α_ Y V Z').hom ≫ Y ◁ g' ≫ g) =
      (α_ X Y V).inv ≫ unrotateEquiv pX pW g ▷ V ≫ unrotateEquiv pW pZ g' := by
  refine rightHom_ext (X := Z') ?_
  simp only [comp_whiskerRight, Category.assoc, unrotateEquiv_whiskerRight_evaluation]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    unrotateEquiv_whiskerRight_evaluation]
  simp only [whiskerLeft_comp]
  monoidal

/-- `unrotateEquiv` sends the left unitor of `X'` to the right unitor of `X`. -/
@[simp]
theorem unrotateEquiv_leftUnitor (pX : ExactPairing X' X) :
    unrotateEquiv pX pX (λ_ X').hom = (ρ_ X).hom := by
  refine rightHom_ext (X := X') ?_
  rw [unrotateEquiv_whiskerRight_evaluation, triangle_assoc]

/-- For the self-pairing of the unit, `unrotateEquiv` sends the right unitor of `X'` to the
evaluation of `X'` against `X`. -/
@[simp]
theorem unrotateEquiv_rightUnitor (pX : ExactPairing X' X) :
    unrotateEquiv pX (exactPairingUnit (C := C)) (ρ_ X').hom = ε_ X' X := by
  refine rightHom_ext (X := 𝟙_ C) ?_
  rw [unrotateEquiv_whiskerRight_evaluation, TauCeti.ExactPairing.unit_evaluation,
    rightUnitor_naturality, rightUnitor_tensor_hom, Category.assoc]

/-- Moving `Y` in `unrotateEquiv pX pZ g` from the source to the target gives the right adjoint mate
of `g` for the tensor product pairing. -/
@[simp]
theorem tensorRightHomEquiv_unrotateEquiv (pX : ExactPairing X' X) (pY : ExactPairing Y Y')
    (pZ : ExactPairing Z' Z) (g : Y ⊗ Z' ⟶ X') :
    tensorRightHomEquiv X Y Y' Z (unrotateEquiv pX pZ g) =
      rightMate (tensor : ExactPairing (Y ⊗ Z') (Z ⊗ Y')) pX g := by
  rw [← Equiv.eq_symm_apply]
  refine rightHom_ext (X := Z') ?_
  rw [unrotateEquiv_whiskerRight_evaluation,
    ← rightMate_comp_evaluation (tensor : ExactPairing (Y ⊗ Z') (Z ⊗ Y')) pX g, tensor_evaluation]
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk, comp_whiskerRight, Category.assoc]
  monoidal

/-- The bijection inverse to the rotation of morphisms `Z ⟶ X ⊗ Y`: it sends `h : X' ⟶ Y ⊗ Z'` to
the morphism `Z ⟶ X ⊗ Y` whose rotation is `h`. It is a composite of two Frobenius reciprocities:
`Z'` is moved from the target to the source, and then `X'` from the source to the target. For the
pairings of `A` and `B` with their left duals it is the mate `(A ⟶ Y ⊗ B) ≃ (ᘁB ⟶ ᘁA ⊗ Y)`. -/
def uncorotateEquiv (pX : ExactPairing X X') (pZ : ExactPairing Z Z') :
    (X' ⟶ Y ⊗ Z') ≃ (Z ⟶ X ⊗ Y) where
  toFun h := tensorLeftHomEquiv Z X X' Y ((tensorRightHomEquiv X' Z Z' Y).symm h)
  invFun := corotate pX pZ
  left_inv h := by
    rw [corotate_eq_tensorRightHomEquiv, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  right_inv g := by
    simp only [corotate_eq_tensorRightHomEquiv, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- `uncorotateEquiv`, as a composite of two Frobenius reciprocities. -/
theorem uncorotateEquiv_apply (pX : ExactPairing X X') (pZ : ExactPairing Z Z')
    (h : X' ⟶ Y ⊗ Z') :
    uncorotateEquiv pX pZ h =
      tensorLeftHomEquiv Z X X' Y ((tensorRightHomEquiv X' Z Z' Y).symm h) :=
  (rfl)

/-- The inverse of `CategoryTheory.ExactPairing.uncorotateEquiv` is the rotation. -/
@[simp]
theorem uncorotateEquiv_symm_apply (pX : ExactPairing X X') (pZ : ExactPairing Z Z')
    (g : Z ⟶ X ⊗ Y) : (uncorotateEquiv pX pZ).symm g = corotate pX pZ g :=
  (rfl)

/-- The rotation of `uncorotateEquiv pX pZ h` is `h`. -/
@[simp]
theorem corotate_uncorotateEquiv (pX : ExactPairing X X') (pZ : ExactPairing Z Z')
    (h : X' ⟶ Y ⊗ Z') : corotate pX pZ (uncorotateEquiv pX pZ h) = h :=
  (uncorotateEquiv pX pZ).symm_apply_apply h

/-- Every `g : Z ⟶ X ⊗ Y` is recovered from its rotation. -/
@[simp]
theorem uncorotateEquiv_corotate (pX : ExactPairing X X') (pZ : ExactPairing Z Z')
    (g : Z ⟶ X ⊗ Y) : uncorotateEquiv pX pZ (corotate pX pZ g) = g :=
  (uncorotateEquiv pX pZ).apply_symm_apply g

/-- `uncorotateEquiv pX pZ h` corresponds to the same morphism `X' ⊗ Z ⟶ Y` as `h`. -/
@[simp]
theorem tensorLeftHomEquiv_symm_uncorotateEquiv (pX : ExactPairing X X') (pZ : ExactPairing Z Z')
    (h : X' ⟶ Y ⊗ Z') :
    (tensorLeftHomEquiv Z X X' Y).symm (uncorotateEquiv pX pZ h) =
      (tensorRightHomEquiv X' Z Z' Y).symm h :=
  (tensorLeftHomEquiv Z X X' Y).symm_apply_apply _

/-- Applying `uncorotateEquiv pX pZ h` after the coevaluation of `Z` is applying `h` after the
coevaluation of `X`. -/
@[reassoc]
theorem coevaluation_comp_uncorotateEquiv_whiskerRight (pX : ExactPairing X X')
    (pZ : ExactPairing Z Z') (h : X' ⟶ Y ⊗ Z') :
    η_ Z Z' ≫ uncorotateEquiv pX pZ h ▷ Z' ≫ (α_ X Y Z').hom = η_ X X' ≫ X ◁ h := by
  rw [← coevaluation_comp_whiskerLeft_corotate pX pZ, corotate_uncorotateEquiv]

/-- Evaluating `uncorotateEquiv pX pZ h` against `X'` is evaluating `h` against `Z`. -/
@[reassoc]
theorem whiskerLeft_uncorotateEquiv_comp_evaluation (pX : ExactPairing X X')
    (pZ : ExactPairing Z Z') (h : X' ⟶ Y ⊗ Z') :
    X' ◁ uncorotateEquiv pX pZ h ≫ (α_ X' X Y).inv ≫ ε_ X X' ▷ Y =
      h ▷ Z ≫ (α_ Y Z' Z).hom ≫ Y ◁ ε_ Z Z' ≫ (ρ_ Y).hom ≫ (λ_ Y).inv := by
  have h' := corotate_whiskerRight_comp_evaluation_assoc pX pZ (uncorotateEquiv pX pZ h)
    ((ρ_ Y).hom ≫ (λ_ Y).inv)
  rw [corotate_uncorotateEquiv] at h'
  rw [h', Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- `uncorotateEquiv` is natural in `Y`. -/
@[reassoc]
theorem uncorotateEquiv_comp_whiskerLeft {Y₁ : C} (pX : ExactPairing X X')
    (pZ : ExactPairing Z Z') (h : X' ⟶ Y ⊗ Z') (k : Y ⟶ Y₁) :
    uncorotateEquiv pX pZ h ≫ X ◁ k = uncorotateEquiv pX pZ (h ≫ k ▷ Z') := by
  refine leftHom_ext (Y := Z') ?_
  rw [← cancel_mono (α_ X Y₁ Z').hom]
  simp only [comp_whiskerRight, Category.assoc]
  rw [coevaluation_comp_uncorotateEquiv_whiskerRight, associator_naturality_middle,
    coevaluation_comp_uncorotateEquiv_whiskerRight_assoc, whiskerLeft_comp]

/-- `uncorotateEquiv` is natural in `X'`. -/
theorem uncorotateEquiv_comp {W W' : C} (pX : ExactPairing X X') (pZ : ExactPairing Z Z')
    (pW : ExactPairing W W') (f : W' ⟶ X') (h : X' ⟶ Y ⊗ Z') :
    uncorotateEquiv pW pZ (f ≫ h) = uncorotateEquiv pX pZ h ≫ leftMate pW pX f ▷ Y := by
  refine leftHom_ext (Y := Z') ?_
  rw [← cancel_mono (α_ W Y Z').hom]
  simp only [comp_whiskerRight, Category.assoc]
  rw [coevaluation_comp_uncorotateEquiv_whiskerRight, associator_naturality_left,
    coevaluation_comp_uncorotateEquiv_whiskerRight_assoc, whisker_exchange,
    coevaluation_comp_leftMate_assoc, whiskerLeft_comp]

/-- `uncorotateEquiv` is natural in `Z'`. -/
@[reassoc]
theorem leftMate_comp_uncorotateEquiv {W W' : C} (pX : ExactPairing X X') (pZ : ExactPairing Z Z')
    (pW : ExactPairing W W') (h : X' ⟶ Y ⊗ Z') (k : Z' ⟶ W') :
    leftMate pZ pW k ≫ uncorotateEquiv pX pZ h = uncorotateEquiv pX pW (h ≫ Y ◁ k) := by
  refine leftHom_ext (Y := W') ?_
  rw [← cancel_mono (α_ X Y W').hom]
  simp only [comp_whiskerRight, Category.assoc]
  rw [coevaluation_comp_uncorotateEquiv_whiskerRight, coevaluation_comp_leftMate_assoc,
    whisker_exchange_assoc, associator_naturality_right,
    coevaluation_comp_uncorotateEquiv_whiskerRight_assoc, whiskerLeft_comp]

/-- `uncorotateEquiv` of a composite `X' ⟶ Y ⊗ W' ⟶ (Y ⊗ V) ⊗ Z'` is the composite of the values of
`uncorotateEquiv` at its factors. -/
theorem uncorotateEquiv_tensor {V W W' : C} (pX : ExactPairing X X') (pW : ExactPairing W W')
    (pZ : ExactPairing Z Z') (h : X' ⟶ Y ⊗ W') (h' : W' ⟶ V ⊗ Z') :
    uncorotateEquiv pX pZ (h ≫ Y ◁ h' ≫ (α_ Y V Z').inv) =
      uncorotateEquiv pW pZ h' ≫ uncorotateEquiv pX pW h ▷ V ≫ (α_ X Y V).hom := by
  refine leftHom_ext (Y := Z') ?_
  rw [← cancel_mono (α_ X (Y ⊗ V) Z').hom, Category.assoc, Category.assoc,
    coevaluation_comp_uncorotateEquiv_whiskerRight]
  symm
  calc
    _ = η_ Z Z' ≫ uncorotateEquiv pW pZ h' ▷ Z' ≫ (α_ W V Z').hom ≫
          uncorotateEquiv pX pW h ▷ (V ⊗ Z') ≫ (α_ X Y (V ⊗ Z')).hom ≫ X ◁ (α_ Y V Z').inv := by
      monoidal
    _ = _ := by
      rw [coevaluation_comp_uncorotateEquiv_whiskerRight_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc, coevaluation_comp_uncorotateEquiv_whiskerRight_assoc]
      simp only [whiskerLeft_comp]

/-- `uncorotateEquiv` sends the inverse of the left unitor of `X'` to the inverse of the right
unitor of `X`. -/
@[simp]
theorem uncorotateEquiv_leftUnitor_inv (pX : ExactPairing X X') :
    uncorotateEquiv pX pX (λ_ X').inv = (ρ_ X).inv := by
  refine leftHom_ext (Y := X') ?_
  rw [← cancel_mono (α_ X (𝟙_ C) X').hom, Category.assoc, Category.assoc,
    coevaluation_comp_uncorotateEquiv_whiskerRight, triangle_assoc_comp_right_inv]

/-- For the self-pairing of the unit, `uncorotateEquiv` sends the inverse of the right unitor of
`X'` to the coevaluation of `X` and `X'`. -/
@[simp]
theorem uncorotateEquiv_rightUnitor_inv (pX : ExactPairing X X') :
    uncorotateEquiv pX (exactPairingUnit (C := C)) (ρ_ X').inv = η_ X X' := by
  refine leftHom_ext (Y := 𝟙_ C) ?_
  rw [← cancel_mono (α_ X X' (𝟙_ C)).hom, Category.assoc, Category.assoc,
    coevaluation_comp_uncorotateEquiv_whiskerRight, TauCeti.ExactPairing.unit_coevaluation,
    ← rightUnitor_inv_naturality_assoc, rightUnitor_tensor_inv, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Moving `Y` in `uncorotateEquiv pX pZ h` from the target to the source gives the left adjoint
mate of `h` for the tensor product pairing. -/
@[simp]
theorem tensorRightHomEquiv_symm_uncorotateEquiv (pX : ExactPairing X X')
    (pY : ExactPairing Y' Y) (pZ : ExactPairing Z Z') (h : X' ⟶ Y ⊗ Z') :
    (tensorRightHomEquiv Z Y' Y X).symm (uncorotateEquiv pX pZ h) =
      leftMate pX (tensor : ExactPairing (Z ⊗ Y') (Y ⊗ Z')) h := by
  rw [Equiv.symm_apply_eq]
  refine leftHom_ext (Y := Z') ?_
  rw [← cancel_mono (α_ X Y Z').hom, Category.assoc, Category.assoc,
    coevaluation_comp_uncorotateEquiv_whiskerRight,
    ← coevaluation_comp_leftMate pX (tensor : ExactPairing (Z ⊗ Y') (Y ⊗ Z')) h,
    tensor_coevaluation]
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, comp_whiskerRight, Category.assoc]
  monoidal

/-- **Rotation and closing up.** The composite `g ≫ f`, closed up along `Z`, is the composite of the
rotations of `g` and `f`, closed up along `X'`. -/
theorem coevaluation_comp_corotate_comp_rotate_evaluation (pX : ExactPairing X X')
    (pX' : ExactPairing X' X) (pZ : ExactPairing Z Z') (pZ' : ExactPairing Z' Z)
    (g : Z ⟶ X ⊗ Y) (f : X ⊗ Y ⟶ Z) :
    η_ X X' ≫ X ◁ (corotate pX pZ g ≫ rotate pX' pZ' f) ≫ ε_ X' X =
      η_ Z Z' ≫ (g ≫ f) ▷ Z' ≫ ε_ Z' Z := by
  rw [whiskerLeft_comp, Category.assoc, coevaluation_comp_whiskerLeft_corotate_assoc,
    whiskerLeft_rotate_comp_evaluation, Iso.hom_inv_id_assoc, comp_whiskerRight, Category.assoc]

/-- **Inverse rotation and closing up.** The composite of the inverse rotations of `h` and `g`,
closed up along `Z`, is `h ≫ g`, closed up along `X'`. -/
theorem coevaluation_comp_uncorotateEquiv_comp_unrotateEquiv_evaluation (pX : ExactPairing X X')
    (pX' : ExactPairing X' X) (pZ : ExactPairing Z Z') (pZ' : ExactPairing Z' Z)
    (h : X' ⟶ Y ⊗ Z') (g : Y ⊗ Z' ⟶ X') :
    η_ Z Z' ≫ (uncorotateEquiv pX pZ h ≫ unrotateEquiv pX' pZ' g) ▷ Z' ≫ ε_ Z' Z =
      η_ X X' ≫ X ◁ (h ≫ g) ≫ ε_ X' X := by
  rw [← coevaluation_comp_corotate_comp_rotate_evaluation pX pX', corotate_uncorotateEquiv,
    rotate_unrotateEquiv]

/-- The right adjoint mate of `g : Z ⟶ X ⊗ Y` for the tensor product pairing, in terms of the
rotation of `g`. -/
theorem rightMate_tensor_eq_corotate (pX : ExactPairing X X') (pY : ExactPairing Y Y')
    (pZ : ExactPairing Z Z') (g : Z ⟶ X ⊗ Y) :
    rightMate pZ (tensor : ExactPairing (X ⊗ Y) (Y' ⊗ X')) g =
      Y' ◁ corotate pX pZ g ≫ (α_ Y' Y Z').inv ≫ ε_ Y Y' ▷ Z' ≫ (λ_ Z').hom := by
  refine rightHom_ext (X := Z) ?_
  rw [rightMate_comp_evaluation, tensor_evaluation_eq_comp]
  symm
  calc
    _ = 𝟙 _ ⊗≫ Y' ◁ corotate pX pZ g ▷ Z ⊗≫ (ε_ Y Y' ▷ (Z' ⊗ Z) ≫ 𝟙_ C ◁ ε_ Z Z') ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ Y' ◁ (corotate pX pZ g ▷ Z ≫ (α_ Y Z' Z).hom ≫ Y ◁ ε_ Z Z') ⊗≫
          ε_ Y Y' ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [corotate_whiskerRight_comp_evaluation]; monoidal

/-- **Three rotations are a full turn**: applied three times to `g : Z ⟶ X ⊗ Y`, the rotation gives
the double right adjoint mate of `g`, for the tensor product pairings of `X ⊗ Y` with `Y' ⊗ X'` and
of `Y' ⊗ X'` with `X'' ⊗ Y''`. -/
theorem corotate_corotate_corotate_eq_rightMate_rightMate (pX : ExactPairing X X')
    (pY : ExactPairing Y Y') (pZ : ExactPairing Z Z') (pX' : ExactPairing X' X'')
    (pY' : ExactPairing Y' Y'') (pZ' : ExactPairing Z' Z'') (g : Z ⟶ X ⊗ Y) :
    corotate pZ' pY' (corotate pY pX' (corotate pX pZ g)) =
      rightMate (tensor : ExactPairing (Y' ⊗ X') (X'' ⊗ Y'')) pZ'
        (rightMate pZ (tensor : ExactPairing (X ⊗ Y) (Y' ⊗ X')) g) := by
  refine rightHom_ext (X := Y' ⊗ X') ?_
  rw [rightMate_comp_evaluation, tensor_evaluation_eq_comp, rightMate_tensor_eq_corotate]
  set g₁ := corotate pX pZ g
  have h₂ := corotate_whiskerRight_comp_evaluation pY pX' g₁
  have h₃ := corotate_whiskerRight_comp_evaluation pZ' pY' (corotate pY pX' g₁)
  set g₂ := corotate pY pX' g₁
  calc
    _ = 𝟙 _ ⊗≫ (corotate pZ' pY' g₂ ▷ Y' ≫ (α_ X'' Y'' Y').hom ≫ X'' ◁ ε_ Y' Y'') ▷ X' ⊗≫
          ε_ X' X'' := by monoidal
    _ = 𝟙 _ ⊗≫ Z'' ◁ g₂ ▷ X' ⊗≫ (ε_ Z' Z'' ▷ (X'' ⊗ X') ≫ 𝟙_ C ◁ ε_ X' X'') ⊗≫ 𝟙 _ := by
      rw [h₃]; monoidal
    _ = 𝟙 _ ⊗≫ Z'' ◁ (g₂ ▷ X' ≫ (α_ Z' X'' X').hom ≫ Z' ◁ ε_ X' X'') ⊗≫ ε_ Z' Z'' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [h₂]; monoidal

/-- The left adjoint mate of `f : X ⊗ Y ⟶ Z` for the tensor product pairing, in terms of the
rotation of `f`. -/
theorem leftMate_tensor_eq_rotate (pX : ExactPairing X' X) (pY : ExactPairing Y' Y)
    (pZ : ExactPairing Z' Z) (f : X ⊗ Y ⟶ Z) :
    leftMate (tensor : ExactPairing (Y' ⊗ X') (X ⊗ Y)) pZ f =
      (λ_ Z').inv ≫ η_ Y' Y ▷ Z' ≫ (α_ Y' Y Z').hom ≫ Y' ◁ rotate pX pZ f := by
  refine leftHom_ext (Y := Z) ?_
  rw [coevaluation_comp_leftMate, tensor_coevaluation_eq_comp]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ Z' Z ≫ η_ Y' Y ▷ (Z' ⊗ Z)) ⊗≫ Y' ◁ rotate pX pZ f ▷ Z ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ Y' Y ⊗≫
          Y' ◁ (Y ◁ η_ Z' Z ≫ (α_ Y Z' Z).inv ≫ rotate pX pZ f ▷ Z) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [whiskerLeft_coevaluation_comp_rotate_whiskerRight]; monoidal

/-- **Three rotations are a full turn**: applied three times to `f : X ⊗ Y ⟶ Z`, the rotation gives
the double left adjoint mate of `f`, for the tensor product pairings of `Y' ⊗ X'` with `X ⊗ Y` and
of `X'' ⊗ Y''` with `Y' ⊗ X'`. -/
theorem rotate_rotate_rotate_eq_leftMate_leftMate (pX : ExactPairing X' X) (pY : ExactPairing Y' Y)
    (pZ : ExactPairing Z' Z) (pX' : ExactPairing X'' X') (pY' : ExactPairing Y'' Y')
    (pZ' : ExactPairing Z'' Z') (f : X ⊗ Y ⟶ Z) :
    rotate pZ' pY' (rotate pY pX' (rotate pX pZ f)) =
      leftMate pZ' (tensor : ExactPairing (X'' ⊗ Y'') (Y' ⊗ X'))
        (leftMate (tensor : ExactPairing (Y' ⊗ X') (X ⊗ Y)) pZ f) := by
  refine leftHom_ext (Y := Y' ⊗ X') ?_
  rw [coevaluation_comp_leftMate, tensor_coevaluation_eq_comp, leftMate_tensor_eq_rotate]
  set f₁ := rotate pX pZ f
  have h₂ := whiskerLeft_coevaluation_comp_rotate_whiskerRight pY pX' f₁
  have h₃ := whiskerLeft_coevaluation_comp_rotate_whiskerRight pZ' pY' (rotate pY pX' f₁)
  set f₂ := rotate pY pX' f₁
  calc
    _ = 𝟙 _ ⊗≫ η_ X'' X' ⊗≫
          (X'' ◁ η_ Y'' Y' ≫ (α_ X'' Y'' Y').inv ≫ rotate pZ' pY' f₂ ▷ Y') ▷ X' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ X'' X' ≫ η_ Z'' Z' ▷ (X'' ⊗ X')) ⊗≫ Z'' ◁ f₂ ▷ X' ⊗≫ 𝟙 _ := by
      rw [h₃]; monoidal
    _ = 𝟙 _ ⊗≫ η_ Z'' Z' ⊗≫
          Z'' ◁ (Z' ◁ η_ X'' X' ≫ (α_ Z' X'' X').inv ≫ f₂ ▷ X') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [h₂]; monoidal

/-- **The double right adjoint mate undoes three rotations** of `f : X ⊗ Y ⟶ Z`, for the same
pairings. -/
@[simp]
theorem rightMate_rightMate_rotate_rotate_rotate (pX : ExactPairing X' X) (pY : ExactPairing Y' Y)
    (pZ : ExactPairing Z' Z) (pX' : ExactPairing X'' X') (pY' : ExactPairing Y'' Y')
    (pZ' : ExactPairing Z'' Z') (f : X ⊗ Y ⟶ Z) :
    rightMate pZ (tensor : ExactPairing (Y' ⊗ X') (X ⊗ Y))
      (rightMate (tensor : ExactPairing (X'' ⊗ Y'') (Y' ⊗ X')) pZ'
        (rotate pZ' pY' (rotate pY pX' (rotate pX pZ f)))) = f := by
  rw [rotate_rotate_rotate_eq_leftMate_leftMate, rightMate_leftMate, rightMate_leftMate]

/-- **Three rotations undo the double right adjoint mate** of `f : X ⊗ Y ⟶ Z`, for the same
pairings. So the double right adjoint mate is the inverse of a full turn by `rotate`. -/
@[simp]
theorem rotate_rotate_rotate_rightMate_rightMate (pX : ExactPairing X X') (pY : ExactPairing Y Y')
    (pZ : ExactPairing Z Z') (pX' : ExactPairing X' X'') (pY' : ExactPairing Y' Y'')
    (pZ' : ExactPairing Z' Z'') (f : X ⊗ Y ⟶ Z) :
    rotate pZ pY (rotate pY' pX (rotate pX' pZ'
      (rightMate pZ' (tensor : ExactPairing (Y' ⊗ X') (X'' ⊗ Y''))
        (rightMate (tensor : ExactPairing (X ⊗ Y) (Y' ⊗ X')) pZ f)))) = f := by
  rw [rotate_rotate_rotate_eq_leftMate_leftMate, leftMate_rightMate, leftMate_rightMate]

/-- **The double left adjoint mate undoes three rotations** of `g : Z ⟶ X ⊗ Y`, for the same
pairings. -/
@[simp]
theorem leftMate_leftMate_corotate_corotate_corotate (pX : ExactPairing X X')
    (pY : ExactPairing Y Y') (pZ : ExactPairing Z Z') (pX' : ExactPairing X' X'')
    (pY' : ExactPairing Y' Y'') (pZ' : ExactPairing Z' Z'') (g : Z ⟶ X ⊗ Y) :
    leftMate (tensor : ExactPairing (X ⊗ Y) (Y' ⊗ X')) pZ
      (leftMate pZ' (tensor : ExactPairing (Y' ⊗ X') (X'' ⊗ Y''))
        (corotate pZ' pY' (corotate pY pX' (corotate pX pZ g)))) = g := by
  rw [corotate_corotate_corotate_eq_rightMate_rightMate, leftMate_rightMate, leftMate_rightMate]

/-- **Three rotations undo the double left adjoint mate** of `g : Z ⟶ X ⊗ Y`, for the same
pairings. So the double left adjoint mate is the inverse of a full turn by `corotate`. -/
@[simp]
theorem corotate_corotate_corotate_leftMate_leftMate (pX : ExactPairing X' X)
    (pY : ExactPairing Y' Y) (pZ : ExactPairing Z' Z) (pX' : ExactPairing X'' X')
    (pY' : ExactPairing Y'' Y') (pZ' : ExactPairing Z'' Z') (g : Z ⟶ X ⊗ Y) :
    corotate pZ pY (corotate pY' pX (corotate pX' pZ'
      (leftMate (tensor : ExactPairing (X'' ⊗ Y'') (Y' ⊗ X')) pZ'
        (leftMate pZ (tensor : ExactPairing (Y' ⊗ X') (X ⊗ Y)) g)))) = g := by
  rw [corotate_corotate_corotate_eq_rightMate_rightMate, rightMate_leftMate, rightMate_leftMate]

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- The rotation of morphisms `X ⊗ Y ⟶ Z` is additive. -/
@[simp]
theorem rotate_add (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z) (f g : X ⊗ Y ⟶ Z) :
    rotate pX pZ (f + g) = rotate pX pZ f + rotate pX pZ g := by
  simp [rotate_eq]

/-- The rotation of morphisms `X ⊗ Y ⟶ Z` commutes with finite sums. -/
@[simp]
theorem rotate_sum (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z)
    {ι : Type*} (s : Finset ι) (f : ι → (X ⊗ Y ⟶ Z)) :
    rotate pX pZ (∑ i ∈ s, f i) = ∑ i ∈ s, rotate pX pZ (f i) := by
  simp [rotate_eq, sum_whiskerRight, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp]

/-- The rotation of morphisms `X ⊗ Y ⟶ Z` is `R`-linear in a monoidal `R`-linear category. -/
@[simp]
theorem rotate_smul {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]
    (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z) (r : R) (f : X ⊗ Y ⟶ Z) :
    rotate pX pZ (r • f) = r • rotate pX pZ f := by
  simp [rotate_eq]

/-- The inverse rotation of morphisms `Y ⊗ Z' ⟶ X'` is additive. -/
@[simp]
theorem unrotateEquiv_add (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z)
    (f g : Y ⊗ Z' ⟶ X') :
    unrotateEquiv pX pZ (f + g) = unrotateEquiv pX pZ f + unrotateEquiv pX pZ g :=
  (unrotateEquiv pX pZ).symm.injective (by simp)

/-- The inverse rotation of morphisms `Y ⊗ Z' ⟶ X'` commutes with finite sums. -/
@[simp]
theorem unrotateEquiv_sum (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z)
    {ι : Type*} (s : Finset ι) (f : ι → (Y ⊗ Z' ⟶ X')) :
    unrotateEquiv pX pZ (∑ i ∈ s, f i) = ∑ i ∈ s, unrotateEquiv pX pZ (f i) :=
  (unrotateEquiv pX pZ).symm.injective (by simp)

/-- The inverse rotation of morphisms `Y ⊗ Z' ⟶ X'` is `R`-linear in a monoidal `R`-linear
category. -/
@[simp]
theorem unrotateEquiv_smul {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]
    (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z) (r : R) (f : Y ⊗ Z' ⟶ X') :
    unrotateEquiv pX pZ (r • f) = r • unrotateEquiv pX pZ f :=
  (unrotateEquiv pX pZ).symm.injective (by simp)

/-- In a monoidal `R`-linear category, `CategoryTheory.ExactPairing.unrotateEquiv` is an `R`-linear
equivalence. -/
def unrotateLinearEquiv (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C]
    (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z) :
    (Y ⊗ Z' ⟶ X') ≃ₗ[R] (X ⊗ Y ⟶ Z) :=
  { unrotateEquiv pX pZ with
    map_add' := unrotateEquiv_add pX pZ
    map_smul' := unrotateEquiv_smul pX pZ }

/-- The function underlying `unrotateLinearEquiv` is `unrotateEquiv`. -/
@[simp]
theorem unrotateLinearEquiv_apply (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C]
    (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z) (g : Y ⊗ Z' ⟶ X') :
    unrotateLinearEquiv R pX pZ g = unrotateEquiv pX pZ g :=
  (rfl)

/-- The inverse of `unrotateLinearEquiv` is the rotation. -/
@[simp]
theorem unrotateLinearEquiv_symm_apply (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C]
    (pX : ExactPairing X' X) (pZ : ExactPairing Z' Z) (f : X ⊗ Y ⟶ Z) :
    (unrotateLinearEquiv R pX pZ).symm f = rotate pX pZ f :=
  (rfl)

/-- The rotation of morphisms `Z ⟶ X ⊗ Y` is additive. -/
@[simp]
theorem corotate_add (pX : ExactPairing X X') (pZ : ExactPairing Z Z') (f g : Z ⟶ X ⊗ Y) :
    corotate pX pZ (f + g) = corotate pX pZ f + corotate pX pZ g := by
  simp [corotate_eq]

/-- The rotation of morphisms `Z ⟶ X ⊗ Y` commutes with finite sums. -/
@[simp]
theorem corotate_sum (pX : ExactPairing X X') (pZ : ExactPairing Z Z')
    {ι : Type*} (s : Finset ι) (f : ι → (Z ⟶ X ⊗ Y)) :
    corotate pX pZ (∑ i ∈ s, f i) = ∑ i ∈ s, corotate pX pZ (f i) := by
  simp [corotate_eq, sum_whiskerRight, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp]

/-- The rotation of morphisms `Z ⟶ X ⊗ Y` is `R`-linear in a monoidal `R`-linear category. -/
@[simp]
theorem corotate_smul {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]
    (pX : ExactPairing X X') (pZ : ExactPairing Z Z') (r : R) (f : Z ⟶ X ⊗ Y) :
    corotate pX pZ (r • f) = r • corotate pX pZ f := by
  simp [corotate_eq]

/-- The inverse rotation of morphisms `X' ⟶ Y ⊗ Z'` is additive. -/
@[simp]
theorem uncorotateEquiv_add (pX : ExactPairing X X') (pZ : ExactPairing Z Z')
    (f g : X' ⟶ Y ⊗ Z') :
    uncorotateEquiv pX pZ (f + g) = uncorotateEquiv pX pZ f + uncorotateEquiv pX pZ g :=
  (uncorotateEquiv pX pZ).symm.injective (by simp)

/-- The inverse rotation of morphisms `X' ⟶ Y ⊗ Z'` commutes with finite sums. -/
@[simp]
theorem uncorotateEquiv_sum (pX : ExactPairing X X') (pZ : ExactPairing Z Z')
    {ι : Type*} (s : Finset ι) (f : ι → (X' ⟶ Y ⊗ Z')) :
    uncorotateEquiv pX pZ (∑ i ∈ s, f i) = ∑ i ∈ s, uncorotateEquiv pX pZ (f i) :=
  (uncorotateEquiv pX pZ).symm.injective (by simp)

/-- The inverse rotation of morphisms `X' ⟶ Y ⊗ Z'` is `R`-linear in a monoidal `R`-linear
category. -/
@[simp]
theorem uncorotateEquiv_smul {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]
    (pX : ExactPairing X X') (pZ : ExactPairing Z Z') (r : R) (f : X' ⟶ Y ⊗ Z') :
    uncorotateEquiv pX pZ (r • f) = r • uncorotateEquiv pX pZ f :=
  (uncorotateEquiv pX pZ).symm.injective (by simp)

/-- In a monoidal `R`-linear category, `CategoryTheory.ExactPairing.uncorotateEquiv` is an
`R`-linear equivalence. -/
def uncorotateLinearEquiv (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C]
    (pX : ExactPairing X X') (pZ : ExactPairing Z Z') :
    (X' ⟶ Y ⊗ Z') ≃ₗ[R] (Z ⟶ X ⊗ Y) :=
  { uncorotateEquiv pX pZ with
    map_add' := uncorotateEquiv_add pX pZ
    map_smul' := uncorotateEquiv_smul pX pZ }

/-- The function underlying `uncorotateLinearEquiv` is `uncorotateEquiv`. -/
@[simp]
theorem uncorotateLinearEquiv_apply (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C]
    (pX : ExactPairing X X') (pZ : ExactPairing Z Z') (h : X' ⟶ Y ⊗ Z') :
    uncorotateLinearEquiv R pX pZ h = uncorotateEquiv pX pZ h :=
  (rfl)

/-- The inverse of `uncorotateLinearEquiv` is the rotation. -/
@[simp]
theorem uncorotateLinearEquiv_symm_apply (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C]
    (pX : ExactPairing X X') (pZ : ExactPairing Z Z') (g : Z ⟶ X ⊗ Y) :
    (uncorotateLinearEquiv R pX pZ).symm g = corotate pX pZ g :=
  (rfl)

end Linear

end CategoryTheory.ExactPairing
