/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Exact pairings in rigid monoidal categories

This file records evaluation and coevaluation formulas for the self-pairing of the unit, for
transported exact pairings, and for the adjunction associated to an exact pairing, and registers
the resulting adjoints of tensoring with a dualizable object as instances. It also
computes the loop obtained by closing up a tensor product `f ⊗ₘ g` of morphisms with the
tensor product pairings: in string diagrams, the loop of `f` sits inside the loop of `g`.

## Main declarations

* `TauCeti.ExactPairing.unit_evaluation` and `TauCeti.ExactPairing.unit_coevaluation`: the
  evaluation and coevaluation of Mathlib's self-pairing of the unit;
* `TauCeti.exactPairingCongrLeft_evaluation` and
  `TauCeti.exactPairingCongrLeft_coevaluation`: transport in the left argument;
* `TauCeti.exactPairingCongrRight_evaluation` and
  `TauCeti.exactPairingCongrRight_coevaluation`: transport in the right argument;
* `TauCeti.exactPairingCongr_evaluation` and
  `TauCeti.exactPairingCongr_coevaluation`: simultaneous transport in both arguments;
* `TauCeti.ExactPairing.coevaluation_whiskerLeft_tensorHom_evaluation` and
  `TauCeti.ExactPairing.coevaluation_tensorHom_whiskerRight_evaluation`: closing up `f ⊗ₘ g`
  with the tensor product pairings nests the loop of one factor inside the loop of the other;
* `Quiver.Hom.coevaluation_evaluation_tensorHom` and
  `Quiver.Hom.evaluation_coevaluation_tensorHom`: the zigzag identities with morphisms inserted on
  the outer factors;
* `TauCeti.tensorLeftAdjunction_unit_app` and `TauCeti.tensorLeftAdjunction_counit_app`: the unit
  and counit of the adjunction associated to an exact pairing;
* `TauCeti.isRightAdjoint_tensorLeft`, `TauCeti.isLeftAdjoint_tensorLeft`,
  `TauCeti.isLeftAdjoint_tensorRight` and `TauCeti.isRightAdjoint_tensorRight`: tensoring with an
  object having a right (resp. left) dual is a right (resp. left) adjoint on the left and a left
  (resp. right) adjoint on the right, so in a rigid category tensoring on either side preserves all
  limits and colimits;
* `TauCeti.whiskerLeft_zero_of_hasLeftDual`, `TauCeti.whiskerLeft_zero_of_hasRightDual`,
  `TauCeti.zero_whiskerRight_of_hasRightDual`, and `TauCeti.zero_whiskerRight_of_hasLeftDual`:
  whiskering on either side by an object with a left or right dual preserves zero morphisms;
* `TauCeti.leftAdjointMate_zero` and `TauCeti.rightAdjointMate_zero` preserve zero morphisms.
* `TauCeti.coevaluation_ne_zero` and `TauCeti.evaluation_ne_zero`: the coevaluation `η_ X Y` and
  the evaluation `ε_ X Y` of an exact pairing are nonzero when `X` is not a zero object;
* `TauCeti.coevaluation_whiskerRight_ne_zero` and `TauCeti.whiskerLeft_evaluation_ne_zero`: the
  morphisms `η_ X Y ▷ X` and `X ◁ ε_ X Y` are nonzero as well;
* `TauCeti.nontrivial_hom_tensor_rightDual_tensor`: there is a nonzero morphism from a nonzero
  object `X` to `(X ⊗ Xᘁ) ⊗ X`;
* `TauCeti.coevaluation_eq_zero_of_isZero_left` and `TauCeti.evaluation_eq_zero_of_isZero_right`:
  the coevaluation (resp. evaluation) of an exact pairing vanishes when its left (resp. right)
  object is a zero object;
* `TauCeti.isZero_right_of_isZero_left` and `TauCeti.isZero_left_of_isZero_right`: the right and
  left duals of a zero object are zero objects;
* `TauCeti.ExactPairing.homUnitEquiv`: for an exact pairing of `X` and `Y`, morphisms `X ⟶ 𝟙_ C`
  correspond to morphisms `𝟙_ C ⟶ Y`;
* `TauCeti.tensorRightHomEquiv_symm_apply`: the inverse of `CategoryTheory.tensorRightHomEquiv`,
  written out;
* `TauCeti.tensorRightHomEquiv_whiskerRight_comp`, `TauCeti.tensorRightHomEquiv_symm_comp`, and
  `TauCeti.tensorRightHomEquiv_whiskerLeft_comp`: naturality and dinaturality of
  `CategoryTheory.tensorRightHomEquiv`;
* `TauCeti.coevaluation_whiskerRight_tensorLeftHomEquiv`: the two Frobenius reciprocities
  `CategoryTheory.tensorLeftHomEquiv` and `CategoryTheory.tensorRightHomEquiv` of a morphism
  `S ⊗ T' ⟶ U` agree after inserting coevaluations;
* `TauCeti.whiskerLeft_rightAdjointMate_comp_evaluation`: for `φ : R ≅ 𝟙_ C` and a normalized
  pairing of `Rᘁ` and `R`, contracting `R` with the right adjoint mate of `φ.hom` is `φ`.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace ExactPairing

/-- The evaluation of the canonical self-pairing of the unit is the right unitor. -/
@[simp]
theorem unit_evaluation : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom :=
  (rfl)

/-- The coevaluation of the canonical self-pairing of the unit is the inverse right unitor. -/
@[simp]
theorem unit_coevaluation : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv :=
  (rfl)

end ExactPairing

/-- The evaluation of an exact pairing transported across an isomorphism in its left argument.

This is not a `simp` lemma: `CategoryTheory.exactPairingCongrLeft` is how a transported pairing
is *built*, so rewriting with it would unfold the evaluation of every such pairing and rob the
transported instance of its own normal form. -/
@[reassoc]
theorem exactPairingCongrLeft_evaluation {X X' Y : C} [ExactPairing X' Y] (i : X ≅ X') :
    @ExactPairing.evaluation C _ _ X Y (exactPairingCongrLeft i) = Y ◁ i.hom ≫ ε_ X' Y :=
  rfl

/-- The coevaluation of an exact pairing transported across an isomorphism in its left
argument. Not a `simp` lemma, for the reason given on
`TauCeti.exactPairingCongrLeft_evaluation`. -/
@[reassoc]
theorem exactPairingCongrLeft_coevaluation {X X' Y : C} [ExactPairing X' Y] (i : X ≅ X') :
    @ExactPairing.coevaluation C _ _ X Y (exactPairingCongrLeft i) = η_ X' Y ≫ i.inv ▷ Y :=
  rfl

/-- The evaluation of an exact pairing transported across an isomorphism in its right argument. -/
@[reassoc]
theorem exactPairingCongrRight_evaluation {X Y Y' : C} [ExactPairing X Y'] (j : Y ≅ Y') :
    @ExactPairing.evaluation C _ _ X Y (exactPairingCongrRight j) =
      j.hom ▷ X ≫ ε_ X Y' :=
  rfl

/-- The coevaluation of an exact pairing transported across an isomorphism in its right argument. -/
@[reassoc]
theorem exactPairingCongrRight_coevaluation {X Y Y' : C} [ExactPairing X Y'] (j : Y ≅ Y') :
    @ExactPairing.coevaluation C _ _ X Y (exactPairingCongrRight j) =
      η_ X Y' ≫ X ◁ j.inv :=
  rfl

/-- The evaluation of an exact pairing transported across isomorphisms in both arguments. -/
@[reassoc]
theorem exactPairingCongr_evaluation {X X' Y Y' : C} [ExactPairing X' Y']
    (i : X ≅ X') (j : Y ≅ Y') :
    @ExactPairing.evaluation C _ _ X Y (exactPairingCongr i j) =
      Y ◁ i.hom ≫ j.hom ▷ X' ≫ ε_ X' Y' := by
  rw [@exactPairingCongrLeft_evaluation C _ _ X X' Y (exactPairingCongrRight j) i,
    exactPairingCongrRight_evaluation]

/-- The coevaluation of an exact pairing transported across isomorphisms in both arguments. -/
@[reassoc]
theorem exactPairingCongr_coevaluation {X X' Y Y' : C} [ExactPairing X' Y']
    (i : X ≅ X') (j : Y ≅ Y') :
    @ExactPairing.coevaluation C _ _ X Y (exactPairingCongr i j) =
      η_ X' Y' ≫ X' ◁ j.inv ≫ i.inv ▷ Y := by
  rw [@exactPairingCongrLeft_coevaluation C _ _ X X' Y (exactPairingCongrRight j) i,
    exactPairingCongrRight_coevaluation]
  simp only [Category.assoc]

namespace ExactPairing

/-- Closing up `f ⊗ₘ g` between the coevaluation of the tensor product pairing of `(B, Y)` and
`(A, X)` and the evaluation of the tensor product pairing of `(X', A)` and `(Y', B)`: the result is
the loop of `g`, with the loop `η_ A X ≫ A ◁ f ≫ ε_ X' A` of `f` acting on `Y` from the left,
inside it. -/
theorem coevaluation_whiskerLeft_tensorHom_evaluation {A B X X' Y Y' : C}
    [ExactPairing A X] [ExactPairing X' A] [ExactPairing B Y] [ExactPairing Y' B]
    (f : X ⟶ X') (g : Y ⟶ Y') :
    η_ (B ⊗ A) (X ⊗ Y) ≫ (B ⊗ A) ◁ (f ⊗ₘ g) ≫ ε_ (X' ⊗ Y') (B ⊗ A) =
      η_ B Y ≫ B ◁ ((λ_ Y).inv ≫ (η_ A X ≫ A ◁ f ≫ ε_ X' A) ▷ Y ≫ (λ_ Y).hom ≫ g) ≫
        ε_ Y' B := by
  calc _ = η_ B Y ⊗≫ B ◁ (η_ A X ▷ Y ≫ (A ◁ f) ▷ Y ≫ (A ⊗ X') ◁ g ≫ ε_ X' A ▷ Y') ⊗≫
          ε_ Y' B := by
        rw [CategoryTheory.ExactPairing.tensor_coevaluation,
          CategoryTheory.ExactPairing.tensor_evaluation, tensorHom_def]
        monoidal
    -- The inner loop closes before `g` is applied.
    _ = η_ B Y ⊗≫ B ◁ (η_ A X ▷ Y ≫ (A ◁ f) ▷ Y ≫ ε_ X' A ▷ Y ≫ 𝟙_ C ◁ g) ⊗≫ ε_ Y' B := by
        rw [whisker_exchange]
    _ = _ := by monoidal

/-- Closing up `f ⊗ₘ g` between the coevaluation of the tensor product pairing of `(X, A)` and
`(Y, B)` and the evaluation of the tensor product pairing of `(B, Y')` and `(A, X')`: the result is
the loop of `f`, with the loop `η_ Y B ≫ g ▷ B ≫ ε_ B Y'` of `g` acting on `X'` from the right,
inside it. -/
theorem coevaluation_tensorHom_whiskerRight_evaluation {A B X X' Y Y' : C}
    [ExactPairing A X'] [ExactPairing X A] [ExactPairing B Y'] [ExactPairing Y B]
    (f : X ⟶ X') (g : Y ⟶ Y') :
    η_ (X ⊗ Y) (B ⊗ A) ≫ (f ⊗ₘ g) ▷ (B ⊗ A) ≫ ε_ (B ⊗ A) (X' ⊗ Y') =
      η_ X A ≫ (f ≫ (ρ_ X').inv ≫ X' ◁ (η_ Y B ≫ g ▷ B ≫ ε_ B Y') ≫ (ρ_ X').hom) ▷ A ≫
        ε_ A X' := by
  calc _ = η_ X A ⊗≫ (X ◁ η_ Y B ≫ f ▷ (Y ⊗ B) ≫ X' ◁ g ▷ B ≫ X' ◁ ε_ B Y') ▷ A ⊗≫
          ε_ A X' := by
        rw [CategoryTheory.ExactPairing.tensor_coevaluation,
          CategoryTheory.ExactPairing.tensor_evaluation, tensorHom_def]
        monoidal
    -- The inner loop opens after `f` is applied.
    _ = η_ X A ⊗≫ (f ▷ 𝟙_ C ≫ X' ◁ η_ Y B ≫ X' ◁ g ▷ B ≫ X' ◁ ε_ B Y') ▷ A ⊗≫ ε_ A X' := by
        rw [whisker_exchange_assoc]
    _ = _ := by monoidal

end ExactPairing

section Naturality

/-- The first zigzag identity of an exact pairing, with morphisms `c` and `b` inserted on the outer
factors. -/
theorem _root_.Quiver.Hom.coevaluation_evaluation_tensorHom {Z X Y W : C} [ExactPairing X Y]
    (c : Z ⟶ Y) (b : Y ⟶ W) :
    Z ◁ η_ X Y ≫ (α_ Z X Y).inv ≫ ((c ⊗ₘ 𝟙 X) ⊗ₘ b) ≫ ε_ X Y ▷ W =
      (ρ_ Z).hom ≫ c ≫ b ≫ (λ_ W).inv := by
  rw [tensorHom_id, tensorHom_def, Category.assoc, whisker_exchange,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ExactPairing.coevaluation_evaluation_assoc, rightUnitor_naturality_assoc,
    leftUnitor_inv_naturality]

/-- The second zigzag identity of an exact pairing, with morphisms `d` and `a` inserted on the
outer factors. -/
theorem _root_.Quiver.Hom.evaluation_coevaluation_tensorHom {Z X Y W : C} [ExactPairing X Y]
    (a : X ⟶ W) (d : Z ⟶ X) :
    η_ X Y ▷ Z ≫ (α_ X Y Z).hom ≫ (a ⊗ₘ (𝟙 Y ⊗ₘ d)) ≫ W ◁ ε_ X Y =
      (λ_ Z).hom ≫ d ≫ a ≫ (ρ_ W).inv := by
  rw [id_tensorHom, tensorHom_def', Category.assoc, ← whisker_exchange,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ExactPairing.evaluation_coevaluation_assoc, leftUnitor_naturality_assoc,
    rightUnitor_inv_naturality]

end Naturality

section Adjunction

variable (D Y : C) [ExactPairing D Y]

/-- The unit of the adjunction `tensorLeft Y ⊣ tensorLeft D` attached to an exact pairing
`ExactPairing D Y` inserts the coevaluation. -/
@[reassoc]
theorem tensorLeftAdjunction_unit_app (Z : C) :
    (tensorLeftAdjunction D Y).unit.app Z = (λ_ Z).inv ≫ η_ D Y ▷ Z ≫ (α_ D Y Z).hom := by
  simp [tensorLeftAdjunction, tensorLeftHomEquiv]

/-- The counit of the adjunction `tensorLeft Y ⊣ tensorLeft D` attached to an exact pairing
`ExactPairing D Y` contracts the evaluation. -/
@[reassoc]
theorem tensorLeftAdjunction_counit_app (Z : C) :
    (tensorLeftAdjunction D Y).counit.app Z = (α_ Y D Z).inv ≫ ε_ D Y ▷ Z ≫ (λ_ Z).hom := by
  simp [tensorLeftAdjunction, tensorLeftHomEquiv]

end Adjunction

section Adjoint

variable (X : C)

/-- Tensoring on the left with an object having a right dual is a right adjoint, with left
adjoint given by tensoring on the left with the dual. -/
instance isRightAdjoint_tensorLeft [HasRightDual X] : (tensorLeft X).IsRightAdjoint :=
  (tensorLeftAdjunction X Xᘁ).isRightAdjoint

/-- Tensoring on the left with an object having a left dual is a left adjoint, with right adjoint
given by tensoring on the left with the dual. -/
instance isLeftAdjoint_tensorLeft [HasLeftDual X] : (tensorLeft X).IsLeftAdjoint :=
  (tensorLeftAdjunction (ᘁX) X).isLeftAdjoint

/-- Tensoring on the right with an object having a right dual is a left adjoint, with right
adjoint given by tensoring on the right with the dual. -/
instance isLeftAdjoint_tensorRight [HasRightDual X] : (tensorRight X).IsLeftAdjoint :=
  (tensorRightAdjunction X Xᘁ).isLeftAdjoint

/-- Tensoring on the right with an object having a left dual is a right adjoint, with left
adjoint given by tensoring on the right with the dual. -/
instance isRightAdjoint_tensorRight [HasLeftDual X] : (tensorRight X).IsRightAdjoint :=
  (tensorRightAdjunction (ᘁX) X).isRightAdjoint

end Adjoint

section Zero

open Limits

section HasZeroMorphisms

variable [HasZeroMorphisms C]

/-- Whiskering on the left by an object with a left dual preserves zero morphisms. -/
@[simp]
theorem whiskerLeft_zero_of_hasLeftDual (W : C) [HasLeftDual W] {X Y : C} :
    W ◁ (0 : X ⟶ Y) = 0 :=
  (tensorLeft W).map_zero X Y

/-- Whiskering on the left by an object with a right dual preserves zero morphisms. -/
@[simp]
theorem whiskerLeft_zero_of_hasRightDual (W : C) [HasRightDual W] {X Y : C} :
    W ◁ (0 : X ⟶ Y) = 0 :=
  (tensorLeft W).map_zero X Y

/-- Whiskering on the right by an object with a right dual preserves zero morphisms. -/
@[simp]
theorem zero_whiskerRight_of_hasRightDual (W : C) [HasRightDual W] {X Y : C} :
    (0 : X ⟶ Y) ▷ W = 0 :=
  (tensorRight W).map_zero X Y

/-- Whiskering on the right by an object with a left dual preserves zero morphisms. -/
@[simp]
theorem zero_whiskerRight_of_hasLeftDual (W : C) [HasLeftDual W] {X Y : C} :
    (0 : X ⟶ Y) ▷ W = 0 :=
  (tensorRight W).map_zero X Y

/-- The left adjoint mate of the zero morphism is zero. -/
@[simp]
theorem leftAdjointMate_zero {X Y : C}
    [HasLeftDual X] [HasLeftDual Y] : (ᘁ(0 : X ⟶ Y)) = 0 := by
  simp [leftAdjointMate]

/-- The right adjoint mate of the zero morphism is zero. -/
@[simp]
theorem rightAdjointMate_zero {X Y : C}
    [HasRightDual X] [HasRightDual Y] : (0 : X ⟶ Y)ᘁ = 0 := by
  simp [rightAdjointMate]

/-- The coevaluation of an exact pairing of `X` with `Y`, tensored with `X` on the right, is nonzero
when `X` is nonzero. -/
theorem coevaluation_whiskerRight_ne_zero {X Y : C} [ExactPairing X Y] (hX : ¬IsZero X) :
    η_ X Y ▷ X ≠ 0 := by
  intro h
  have hz := ExactPairing.evaluation_coevaluation X Y
  rw [h, zero_comp] at hz
  exact hX ((IsZero.of_mono_eq_zero _ hz.symm).of_iso (λ_ X).symm)

/-- For a nonzero object `X` with a right dual there is a nonzero morphism from `X` to
`(X ⊗ Xᘁ) ⊗ X`, given by the coevaluation. -/
theorem nontrivial_hom_tensor_rightDual_tensor {X : C} [HasRightDual X] (hX : ¬IsZero X) :
    Nontrivial (X ⟶ (X ⊗ Xᘁ) ⊗ X) :=
  ⟨(λ_ X).inv ≫ η_ X Xᘁ ▷ X, 0, fun h ↦
    coevaluation_whiskerRight_ne_zero (Y := Xᘁ) hX
      ((cancel_epi (λ_ X).inv).1 (h.trans comp_zero.symm))⟩

/-- The evaluation of an exact pairing of `X` with `Y`, tensored with `X` on the left, is nonzero
when `X` is nonzero. -/
theorem whiskerLeft_evaluation_ne_zero {X Y : C} [ExactPairing X Y] (hX : ¬IsZero X) :
    X ◁ ε_ X Y ≠ 0 := by
  intro h
  have hz := ExactPairing.evaluation_coevaluation X Y
  rw [h, comp_zero, comp_zero] at hz
  exact hX ((IsZero.of_mono_eq_zero _ hz.symm).of_iso (λ_ X).symm)

/-- The coevaluation of an exact pairing of `X` with `Y` is nonzero when `X` is nonzero. -/
theorem coevaluation_ne_zero {X Y : C} [ExactPairing X Y] (hX : ¬IsZero X) : η_ X Y ≠ 0 := by
  intro h
  let : HasRightDual X := ⟨Y⟩
  exact coevaluation_whiskerRight_ne_zero (Y := Y) hX
    (by rw [h, zero_whiskerRight_of_hasRightDual])

/-- The evaluation of an exact pairing of `X` with `Y` is nonzero when `X` is nonzero. -/
theorem evaluation_ne_zero {X Y : C} [ExactPairing X Y] (hX : ¬IsZero X) : ε_ X Y ≠ 0 := by
  intro h
  let : HasRightDual X := ⟨Y⟩
  exact whiskerLeft_evaluation_ne_zero (Y := Y) hX (by rw [h, whiskerLeft_zero_of_hasRightDual])

/-- The coevaluation of an exact pairing of a zero object `X` with `Y` is zero. -/
theorem coevaluation_eq_zero_of_isZero_left {X Y : C} [ExactPairing X Y] (hX : IsZero X) :
    η_ X Y = 0 :=
  have := (tensorRightAdjunction X Y).isRightAdjoint
  ((tensorRight Y).map_isZero hX).eq_of_tgt _ _

/-- The evaluation of an exact pairing of `X` with a zero object `Y` is zero. -/
theorem evaluation_eq_zero_of_isZero_right {X Y : C} [ExactPairing X Y] (hY : IsZero Y) :
    ε_ X Y = 0 :=
  have := (tensorRightAdjunction X Y).isLeftAdjoint
  ((tensorRight X).map_isZero hY).eq_of_src _ _

end HasZeroMorphisms

/-- The right dual of a zero object is a zero object. -/
theorem isZero_right_of_isZero_left {X Y : C} [ExactPairing X Y] (hX : IsZero X) : IsZero Y := by
  have : HasZeroObject C := ⟨X, hX⟩
  let : HasZeroMorphisms C := HasZeroObject.zeroMorphismsOfZeroObject
  let : HasLeftDual Y := ⟨X⟩
  have hz := ExactPairing.coevaluation_evaluation X Y
  rw [coevaluation_eq_zero_of_isZero_left hX, whiskerLeft_zero_of_hasLeftDual, zero_comp] at hz
  exact (IsZero.of_mono_eq_zero _ hz.symm).of_iso (ρ_ Y).symm

/-- The left dual of a zero object is a zero object. -/
theorem isZero_left_of_isZero_right {X Y : C} [ExactPairing X Y] (hY : IsZero Y) : IsZero X := by
  have : HasZeroObject C := ⟨Y, hY⟩
  let : HasZeroMorphisms C := HasZeroObject.zeroMorphismsOfZeroObject
  let : HasRightDual X := ⟨Y⟩
  have hz := ExactPairing.evaluation_coevaluation X Y
  rw [evaluation_eq_zero_of_isZero_right hY, whiskerLeft_zero_of_hasRightDual, comp_zero,
    comp_zero] at hz
  exact (IsZero.of_mono_eq_zero _ hz.symm).of_iso (λ_ X).symm

end Zero

namespace ExactPairing

variable (X Y : C) [ExactPairing X Y]

/-- For an exact pairing of `X` and `Y`, morphisms `X ⟶ 𝟙_ C` correspond to morphisms
`𝟙_ C ⟶ Y`: a functional `φ` on `X` goes to the coevaluation followed by `φ`, and a morphism
`s : 𝟙_ C ⟶ Y` goes to evaluation against `s`. It is Mathlib's
`CategoryTheory.tensorRightHomEquiv` with both outer objects the unit, up to the unitors. -/
def homUnitEquiv : (X ⟶ 𝟙_ C) ≃ (𝟙_ C ⟶ Y) :=
  ((λ_ X).homCongr (Iso.refl _)).symm.trans
    ((tensorRightHomEquiv (𝟙_ C) X Y (𝟙_ C)).trans ((Iso.refl _).homCongr (λ_ Y)))

/-- The morphism `𝟙_ C ⟶ Y` of a functional `φ : X ⟶ 𝟙_ C` applies `φ` after the
coevaluation. -/
@[simp]
theorem homUnitEquiv_apply (φ : X ⟶ 𝟙_ C) :
    homUnitEquiv X Y φ = η_ X Y ≫ φ ▷ Y ≫ (λ_ Y).hom := by
  simp [homUnitEquiv, tensorRightHomEquiv, unitors_equal, unitors_inv_equal]

/-- The functional `X ⟶ 𝟙_ C` of a morphism `s : 𝟙_ C ⟶ Y` is evaluation against `s`. -/
@[simp]
theorem homUnitEquiv_symm_apply (s : 𝟙_ C ⟶ Y) :
    (homUnitEquiv X Y).symm s = (λ_ X).inv ≫ s ▷ X ≫ ε_ X Y := by
  simp [homUnitEquiv, tensorRightHomEquiv, unitors_equal, unitors_inv_equal]

end ExactPairing

section HomEquiv

/-- The inverse of `CategoryTheory.tensorRightHomEquiv`, written out: whisker with `Y` and evaluate
`Y' ⊗ Y`. -/
theorem tensorRightHomEquiv_symm_apply {X Y Y' Z : C} [ExactPairing Y Y'] (f : X ⟶ Z ⊗ Y') :
    (tensorRightHomEquiv X Y Y' Z).symm f =
      f ▷ Y ≫ (α_ _ _ _).hom ≫ Z ◁ ε_ Y Y' ≫ (ρ_ Z).hom :=
  rfl

/-- Naturality of `CategoryTheory.tensorRightHomEquiv` in its first argument. -/
@[reassoc]
theorem tensorRightHomEquiv_whiskerRight_comp {X X' Y Y' Z : C} [ExactPairing Y Y']
    (f : X ⟶ X') (g : X' ⊗ Y ⟶ Z) :
    tensorRightHomEquiv X Y Y' Z (f ▷ Y ≫ g) = f ≫ tensorRightHomEquiv X' Y Y' Z g := by
  apply (tensorRightHomEquiv X Y Y' Z).symm.injective
  rw [Equiv.symm_apply_apply, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]

/-- Naturality of `(CategoryTheory.tensorRightHomEquiv _ _ _ _).symm` in its target argument. -/
@[reassoc]
theorem tensorRightHomEquiv_symm_comp {X Y Y' Z Z' : C} [ExactPairing Y Y']
    (f : X ⟶ Z ⊗ Y') (g : Z ⟶ Z') :
    (tensorRightHomEquiv X Y Y' Z).symm f ≫ g =
      (tensorRightHomEquiv X Y Y' Z').symm (f ≫ g ▷ Y') := by
  apply (tensorRightHomEquiv X Y Y' Z').injective
  rw [tensorRightHomEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Dinaturality of `CategoryTheory.tensorRightHomEquiv` in the dualized object: precomposing
`g : X ⊗ Y' ⟶ Z` with `X ◁ f` corresponds under `tensorRightHomEquiv` to postcomposing with
`Z ◁ fᘁ`. -/
@[reassoc]
theorem tensorRightHomEquiv_whiskerLeft_comp {X Y Y' Z : C} [HasRightDual Y] [HasRightDual Y']
    (f : Y ⟶ Y') (g : X ⊗ Y' ⟶ Z) :
    tensorRightHomEquiv X Y Yᘁ Z (X ◁ f ≫ g) =
      tensorRightHomEquiv X Y' Y'ᘁ Z g ≫ Z ◁ fᘁ := by
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
  calc _ = 𝟙 _ ⊗≫ X ◁ (η_ Y Yᘁ ≫ f ▷ Yᘁ) ⊗≫ g ▷ Yᘁ := by
          simp only [comp_whiskerRight]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ Y' Y'ᘁ ≫ Y' ◁ fᘁ) ⊗≫ g ▷ Yᘁ := by
          rw [coevaluation_comp_rightAdjointMate]
    _ = 𝟙 _ ⊗≫ X ◁ η_ Y' Y'ᘁ ⊗≫ ((X ⊗ Y') ◁ fᘁ ≫ g ▷ Yᘁ) := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Inserting the coevaluation of `T'` and `T` before the Frobenius reciprocity
`CategoryTheory.tensorLeftHomEquiv` through `S'` is inserting the coevaluation of `S'` and `S`
before the Frobenius reciprocity `CategoryTheory.tensorRightHomEquiv` through `T'`. -/
@[reassoc]
theorem coevaluation_whiskerRight_tensorLeftHomEquiv {S S' T T' U : C} [ExactPairing S' S]
    [ExactPairing T' T] (h : S ⊗ T' ⟶ U) :
    η_ T' T ≫ tensorLeftHomEquiv T' S' S U h ▷ T ≫ (α_ _ _ _).hom =
      η_ S' S ≫ S' ◁ tensorRightHomEquiv S T' T U h := by
  dsimp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ T' T ≫ η_ S' S ▷ (T' ⊗ T)) ⊗≫ S' ◁ h ▷ T ⊗≫ 𝟙 _ := by
      simp only [comp_whiskerRight, Category.assoc]
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ S' S ▷ 𝟙_ C ≫ (S' ⊗ S) ◁ η_ T' T) ⊗≫ S' ◁ h ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      simp only [whiskerLeft_comp]
      monoidal

end HomEquiv

/-- For `φ : R ≅ 𝟙_ C` and a pairing of `Rᘁ` and `R` normalized by `η_ Rᘁ R ≫ ε_ R Rᘁ = 𝟙`,
contracting `R` with the right adjoint mate `φ.homᘁ : 𝟙_ C ⟶ Rᘁ` through the pairing is `φ`. -/
@[reassoc]
theorem whiskerLeft_rightAdjointMate_comp_evaluation {R : C} [HasRightDual R]
    [P : ExactPairing Rᘁ R] (φ : R ≅ 𝟙_ C) (hP : η_ (Rᘁ : C) R ≫ ε_ R Rᘁ = 𝟙 (𝟙_ C)) :
    R ◁ φ.homᘁ ≫ ε_ (Rᘁ : C) R = (ρ_ R).hom ≫ φ.hom := by
  -- By the normalization, the mate of `φ.hom` is `φ` applied after the coevaluation.
  have hm : (φ.homᘁ : 𝟙_ C ⟶ Rᘁ) = η_ (Rᘁ : C) R ≫ (Rᘁ : C) ◁ φ.hom ≫ (ρ_ _).hom := by
    apply (ExactPairing.homUnitEquiv R Rᘁ).symm.injective
    rw [← cancel_epi φ.inv, ExactPairing.homUnitEquiv_symm_apply,
      ExactPairing.homUnitEquiv_symm_apply, rightAdjointMate_comp_evaluation]
    trans 𝟙 (𝟙_ C)
    · -- The chosen right dual of the unit is the unit itself.
      dsimp only [HasRightDual.rightDual]
      rw [ExactPairing.unit_evaluation, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc,
        unitors_inv_equal, Iso.inv_hom_id]
    · rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, unitors_inv_equal,
        ← rightUnitor_inv_naturality_assoc]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
        whiskerLeft_id, Category.id_comp, hP]
  rw [hm]
  calc
    _ = 𝟙 _ ⊗≫ R ◁ η_ (Rᘁ : C) R ⊗≫ ((R ⊗ Rᘁ) ◁ φ.hom ≫ ε_ (Rᘁ : C) R ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      simp only [whiskerLeft_comp]
      monoidal
    _ = 𝟙 _ ⊗≫ (R ◁ η_ (Rᘁ : C) R ⊗≫ ε_ (Rᘁ : C) R ▷ R) ⊗≫ φ.hom := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

end TauCeti
