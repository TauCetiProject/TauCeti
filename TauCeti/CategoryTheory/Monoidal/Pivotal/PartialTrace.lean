/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace

/-!
# Partial traces in a pivotal category

In a pivotal category `C`, closing the first factor `X` of a morphism `h : X ⊗ Y ⟶ X ⊗ Z` using the
coevaluation of `pivotalExactPairing X` and the evaluation `ε_ X Xᘁ` yields the *left partial
trace* `TauCeti.leftPartialTrace h : Y ⟶ Z`. Closing the last factor of
`h : Y ⊗ X ⟶ Z ⊗ X` with the ordinary coevaluation and pivotal evaluation gives the right partial
trace. On a diagram with a left and a right factor, the two contractions commute.

This is the partial-trace operation underlying `TauCeti.leftTrace_tensorObj` (in
`TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor`, together with
`TauCeti.leftTrace_leftPartialTrace` and `TauCeti.leftPartialTrace_tensorObj`). The left partial
trace is natural in the untraced variables `Y` and `Z`, cyclic in the traced variable `X`, and
compatible with tensoring an untouched factor on the right. In a preadditive or `R`-linear monoidal
category it is additive, `R`-linear, and decomposes over binary biproducts in the traced variable.

## Main declarations

* `TauCeti.leftPartialTrace`: the left partial trace of `h : X ⊗ Y ⟶ X ⊗ Z` over `X`;
* `TauCeti.rightPartialTrace`: the right partial trace of `h : Y ⊗ X ⟶ Z ⊗ X` over `X`;
* `TauCeti.leftPartialTrace_rightPartialTrace`: interchange of the left and right contractions;
* `TauCeti.leftPartialTrace_whiskerLeft_comp` and `TauCeti.leftPartialTrace_comp_whiskerLeft`:
  naturality in the untraced factor;
* `TauCeti.leftPartialTrace_whiskerRight_comp` and `TauCeti.leftPartialTrace_conj_whiskerRight`:
  cyclicity and isomorphism invariance in the traced factor;
* `TauCeti.leftPartialTrace_whiskerRight`: compatibility with an untouched factor on the right;
* `TauCeti.leftPartialTrace_biprod`: decomposition over a binary biproduct in the traced factor.

## References

* M. Bärenz, J. Barrett, *Dichromatic State Sum Models for Four-Manifolds from Pivotal Functors*,
  [doi:10.1007/s00220-017-3012-9](https://doi.org/10.1007/s00220-017-3012-9), pp. 668–670

* A. Henriques, D. Penneys, J. Tener, *Categorified trace for module tensor categories over
  braided tensor categories*, [arXiv:1509.02937](https://arxiv.org/abs/1509.02937), §2.1
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§4.7, 8.13
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ExactPairing

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- The *left partial trace* of a morphism `h : X ⊗ Y ⟶ X ⊗ Z` over `X` in a pivotal category,
closing the `X`-factor with the coevaluation of `pivotalExactPairing X` and the evaluation
`ε_ X Xᘁ`. -/
noncomputable def leftPartialTrace {X Y Z : C} (h : X ⊗ Y ⟶ X ⊗ Z) : Y ⟶ Z :=
  (λ_ Y).inv ≫
    @coevaluation C _ _ Xᘁ X (pivotalExactPairing X) ▷ Y ≫ (α_ Xᘁ X Y).hom ≫
      Xᘁ ◁ h ≫ (α_ Xᘁ X Z).inv ≫ ε_ X Xᘁ ▷ Z ≫ (λ_ Z).hom

/-- The defining formula of the left partial trace. -/
theorem leftPartialTrace_def {X Y Z : C} (h : X ⊗ Y ⟶ X ⊗ Z) :
    leftPartialTrace h =
      (λ_ Y).inv ≫
        @coevaluation C _ _ Xᘁ X (pivotalExactPairing X) ▷ Y ≫ (α_ Xᘁ X Y).hom ≫
          Xᘁ ◁ h ≫ (α_ Xᘁ X Z).inv ≫ ε_ X Xᘁ ▷ Z ≫ (λ_ Z).hom :=
  (rfl)

/-- Close the rightmost factor of a morphism using the ordinary coevaluation and the
evaluation of the pivotal pairing. -/
noncomputable def rightPartialTrace {X Y Z : C} (h : Y ⊗ X ⟶ Z ⊗ X) : Y ⟶ Z :=
  (ρ_ Y).inv ≫ Y ◁ η_ X Xᘁ ≫ (α_ Y X Xᘁ).inv ≫ h ▷ Xᘁ ≫
    (α_ Z X Xᘁ).hom ≫ Z ◁ @evaluation C _ _ Xᘁ X (pivotalExactPairing X) ≫ (ρ_ Z).hom

/-- The defining formula of the right partial trace. -/
theorem rightPartialTrace_def {X Y Z : C} (h : Y ⊗ X ⟶ Z ⊗ X) :
    rightPartialTrace h =
      (ρ_ Y).inv ≫ Y ◁ η_ X Xᘁ ≫ (α_ Y X Xᘁ).inv ≫ h ▷ Xᘁ ≫
        (α_ Z X Xᘁ).hom ≫ Z ◁ @evaluation C _ _ Xᘁ X (pivotalExactPairing X) ≫ (ρ_ Z).hom :=
  (rfl)

/-- Precomposing with a morphism in the untraced factor pulls out of the left partial trace. -/
@[simp]
theorem leftPartialTrace_whiskerLeft_comp {X Y Y' Z : C} (f : Y' ⟶ Y) (h : X ⊗ Y ⟶ X ⊗ Z) :
    leftPartialTrace (X ◁ f ≫ h) = f ≫ leftPartialTrace h := by
  rw [leftPartialTrace_def, leftPartialTrace_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]

/-- Postcomposing with a morphism in the untraced factor pulls out of the left partial trace. -/
@[simp]
theorem leftPartialTrace_comp_whiskerLeft {X Y Z Z' : C} (h : X ⊗ Y ⟶ X ⊗ Z) (g : Z ⟶ Z') :
    leftPartialTrace (h ≫ X ◁ g) = leftPartialTrace h ≫ g := by
  rw [leftPartialTrace_def, leftPartialTrace_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  simp only [Category.assoc]

/-- The left partial trace of `X ◁ f` is left action by `leftDim X` followed by `f`. -/
theorem leftPartialTrace_whiskerLeft {X Y Z : C} (f : Y ⟶ Z) :
    leftPartialTrace (X ◁ f) = (λ_ Y).inv ≫ leftDim X ▷ Y ≫ (λ_ Y).hom ≫ f := by
  rw [leftPartialTrace_def, ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]
  calc
    _ = f ≫ (λ_ Z).inv ≫ (@coevaluation C _ _ Xᘁ X (pivotalExactPairing X) ≫
          Xᘁ ◁ 𝟙 X ≫ ε_ X Xᘁ) ▷ Z ≫ (λ_ Z).hom := by
      monoidal
    _ = f ≫ (λ_ Z).inv ≫ leftDim X ▷ Z ≫ (λ_ Z).hom := by
      rw [← leftTrace_def, leftTrace_id]
    _ = (λ_ Y).inv ≫ leftDim X ▷ Y ≫ (λ_ Y).hom ≫ f := by
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- The left partial trace of the identity on `X ⊗ Y` is left action by `leftDim X`. -/
theorem leftPartialTrace_id (X Y : C) :
    leftPartialTrace (𝟙 (X ⊗ Y)) = (λ_ Y).inv ≫ leftDim X ▷ Y ≫ (λ_ Y).hom := by
  simpa [MonoidalCategory.whiskerLeft_id] using leftPartialTrace_whiskerLeft (X := X) (𝟙 Y)

/-- The left partial trace over the tensor unit strips the left unitors. -/
@[simp]
theorem leftPartialTrace_unit {Y Z : C} (h : 𝟙_ C ⊗ Y ⟶ 𝟙_ C ⊗ Z) :
    leftPartialTrace h = (λ_ Y).inv ≫ h ≫ (λ_ Z).hom := by
  have hh : h = 𝟙_ C ◁ ((λ_ Y).inv ≫ h ≫ (λ_ Z).hom) := by
    simp [leftUnitor_inv_naturality_assoc]
  conv_lhs => rw [hh]
  rw [leftPartialTrace_whiskerLeft, leftDim_unit, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id_assoc]

/-- **Cyclicity of the left partial trace in the traced factor**:
`leftPartialTrace (f ▷ Y ≫ h) = leftPartialTrace (h ≫ f ▷ Z)`. -/
theorem leftPartialTrace_whiskerRight_comp {X₁ X₂ Y Z : C} (f : X₁ ⟶ X₂)
    (h : X₂ ⊗ Y ⟶ X₁ ⊗ Z) :
    leftPartialTrace (f ▷ Y ≫ h) = leftPartialTrace (h ≫ f ▷ Z) := by
  rw [leftPartialTrace_def, leftPartialTrace_def]
  calc
    _ = (λ_ Y).inv ≫ (@coevaluation C _ _ X₁ᘁ X₁ (pivotalExactPairing X₁) ≫ X₁ᘁ ◁ f) ▷ Y ≫
          (α_ X₁ᘁ X₂ Y).hom ≫ X₁ᘁ ◁ h ≫ (α_ X₁ᘁ X₁ Z).inv ≫ ε_ X₁ X₁ᘁ ▷ Z ≫ (λ_ Z).hom := by
      monoidal
    _ = (λ_ Y).inv ≫ (@coevaluation C _ _ X₂ᘁ X₂ (pivotalExactPairing X₂) ≫ fᘁ ▷ X₂) ▷ Y ≫
          (α_ X₁ᘁ X₂ Y).hom ≫ X₁ᘁ ◁ h ≫ (α_ X₁ᘁ X₁ Z).inv ≫ ε_ X₁ X₁ᘁ ▷ Z ≫ (λ_ Z).hom := by
      rw [← pivotalExactPairing_coevaluation_comp_rightAdjointMate_whiskerRight]
    _ = (λ_ Y).inv ≫ @coevaluation C _ _ X₂ᘁ X₂ (pivotalExactPairing X₂) ▷ Y ≫
          (α_ X₂ᘁ X₂ Y).hom ≫ (fᘁ ▷ (X₂ ⊗ Y) ≫ X₁ᘁ ◁ h) ≫ (α_ X₁ᘁ X₁ Z).inv ≫
            ε_ X₁ X₁ᘁ ▷ Z ≫ (λ_ Z).hom := by
      monoidal
    _ = (λ_ Y).inv ≫ @coevaluation C _ _ X₂ᘁ X₂ (pivotalExactPairing X₂) ▷ Y ≫
          (α_ X₂ᘁ X₂ Y).hom ≫ X₂ᘁ ◁ h ≫ (α_ X₂ᘁ X₁ Z).inv ≫
            (fᘁ ▷ X₁ ≫ ε_ X₁ X₁ᘁ) ▷ Z ≫ (λ_ Z).hom := by
      rw [← whisker_exchange]; monoidal
    _ = (λ_ Y).inv ≫ @coevaluation C _ _ X₂ᘁ X₂ (pivotalExactPairing X₂) ▷ Y ≫
          (α_ X₂ᘁ X₂ Y).hom ≫ X₂ᘁ ◁ h ≫ (α_ X₂ᘁ X₁ Z).inv ≫
            (X₂ᘁ ◁ f ≫ ε_ X₂ X₂ᘁ) ▷ Z ≫ (λ_ Z).hom := by
      rw [rightAdjointMate_comp_evaluation]
    _ = _ := by monoidal

/-- The left partial trace is invariant under conjugation by an isomorphism in the traced
factor. -/
theorem leftPartialTrace_conj_whiskerRight {X₁ X₂ Y Z : C} (e : X₁ ≅ X₂)
    (h : X₁ ⊗ Y ⟶ X₁ ⊗ Z) :
    leftPartialTrace (e.inv ▷ Y ≫ h ≫ e.hom ▷ Z) = leftPartialTrace h := by
  rw [leftPartialTrace_whiskerRight_comp, Category.assoc, ← comp_whiskerRight, e.hom_inv_id,
    id_whiskerRight, Category.comp_id]

/-- An untouched factor `W` on the right pulls out of the left partial trace. -/
theorem leftPartialTrace_whiskerRight {X Y Z : C} (h : X ⊗ Y ⟶ X ⊗ Z) (W : C) :
    leftPartialTrace ((α_ X Y W).inv ≫ h ▷ W ≫ (α_ X Z W).hom) = leftPartialTrace h ▷ W := by
  rw [leftPartialTrace_def, leftPartialTrace_def]
  monoidal

/-- Precomposing in the untraced factor pulls out of the right partial trace. -/
@[simp]
theorem rightPartialTrace_whiskerRight_comp {X Y Y' Z : C} (f : Y' ⟶ Y) (h : Y ⊗ X ⟶ Z ⊗ X) :
    rightPartialTrace (f ▷ X ≫ h) = f ≫ rightPartialTrace h := by
  rw [rightPartialTrace_def, rightPartialTrace_def, comp_whiskerRight, Category.assoc,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- Postcomposing in the untraced factor pulls out of the right partial trace. -/
@[simp]
theorem rightPartialTrace_comp_whiskerRight {X Y Z Z' : C} (h : Y ⊗ X ⟶ Z ⊗ X) (g : Z ⟶ Z') :
    rightPartialTrace (h ≫ g ▷ X) = rightPartialTrace h ≫ g := by
  rw [rightPartialTrace_def, rightPartialTrace_def, comp_whiskerRight, Category.assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [Category.assoc]

/-- Closing the left and right factors of an open diagram commutes. -/
theorem leftPartialTrace_rightPartialTrace {L R Y Z : C}
    (h : (L ⊗ Y) ⊗ R ⟶ (L ⊗ Z) ⊗ R) :
    leftPartialTrace (rightPartialTrace h) =
      rightPartialTrace (leftPartialTrace ((α_ L Y R).inv ≫ h ≫ (α_ L Z R).hom)) := by
  let k := (α_ L Y R).inv ≫ h ≫ (α_ L Z R).hom
  let cup := (ρ_ Y).inv ≫ Y ◁ η_ R Rᘁ ≫ (α_ Y R Rᘁ).inv
  let cap := (α_ Z R Rᘁ).hom ≫ Z ◁
    @evaluation C _ _ Rᘁ R (pivotalExactPairing R) ≫ (ρ_ Z).hom
  -- Express the right closure as a boundary composite for the left partial trace.
  have htrace : rightPartialTrace h =
      L ◁ cup ≫ ((α_ L (Y ⊗ R) Rᘁ).inv ≫ k ▷ Rᘁ ≫ (α_ L (Z ⊗ R) Rᘁ).hom) ≫ L ◁ cap := by
    rw [rightPartialTrace_def]
    dsimp only [cup, cap, k]
    monoidal
  rw [htrace, leftPartialTrace_whiskerLeft_comp, leftPartialTrace_comp_whiskerLeft,
    leftPartialTrace_whiskerRight, rightPartialTrace_def]
  simp only [cup, cap, k, Category.assoc]

section Zero

variable [HasZeroMorphisms C]

/-- The left partial trace of the zero morphism is zero. -/
@[simp]
theorem leftPartialTrace_zero (X Y Z : C) :
    leftPartialTrace (0 : X ⊗ Y ⟶ X ⊗ Z) = 0 := by
  simp [leftPartialTrace_def]

end Zero

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- The left partial trace is additive. -/
@[simp]
theorem leftPartialTrace_add {X Y Z : C} (f g : X ⊗ Y ⟶ X ⊗ Z) :
    leftPartialTrace (f + g) = leftPartialTrace f + leftPartialTrace g := by
  simp [leftPartialTrace_def]

/-- The left partial trace commutes with finite sums. -/
@[simp]
theorem leftPartialTrace_sum {ι : Type*} {X Y Z : C} (s : Finset ι) (f : ι → (X ⊗ Y ⟶ X ⊗ Z)) :
    leftPartialTrace (∑ i ∈ s, f i) = ∑ i ∈ s, leftPartialTrace (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- The left partial trace commutes with negation. -/
@[simp]
theorem leftPartialTrace_neg {X Y Z : C} (f : X ⊗ Y ⟶ X ⊗ Z) :
    leftPartialTrace (-f) = -leftPartialTrace f :=
  eq_neg_of_add_eq_zero_left (by rw [← leftPartialTrace_add, neg_add_cancel, leftPartialTrace_zero])

/-- The left partial trace commutes with subtraction. -/
@[simp]
theorem leftPartialTrace_sub {X Y Z : C} (f g : X ⊗ Y ⟶ X ⊗ Z) :
    leftPartialTrace (f - g) = leftPartialTrace f - leftPartialTrace g := by
  rw [sub_eq_add_neg, leftPartialTrace_add, leftPartialTrace_neg, sub_eq_add_neg]

/-- The left partial trace over a binary biproduct is the sum of the left partial traces of its
two diagonal components. -/
theorem leftPartialTrace_biprod {X₁ X₂ Y Z : C} [HasBinaryBiproduct X₁ X₂]
    (h : (X₁ ⊞ X₂) ⊗ Y ⟶ (X₁ ⊞ X₂) ⊗ Z) :
    leftPartialTrace h =
      leftPartialTrace (biprod.inl ▷ Y ≫ h ≫ biprod.fst ▷ Z) +
        leftPartialTrace (biprod.inr ▷ Y ≫ h ≫ biprod.snd ▷ Z) := by
  calc
    leftPartialTrace h =
        leftPartialTrace ((biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ▷ Y ≫ h) := by
      simp
    _ = _ := by
      rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, leftPartialTrace_add]
      simp only [comp_whiskerRight, Category.assoc,
        leftPartialTrace_whiskerRight_comp (biprod.fst : X₁ ⊞ X₂ ⟶ X₁),
        leftPartialTrace_whiskerRight_comp (biprod.snd : X₁ ⊞ X₂ ⟶ X₂)]

variable {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]

/-- The left partial trace is `R`-linear in an `R`-linear monoidal category. -/
@[simp]
theorem leftPartialTrace_smul {X Y Z : C} (r : R) (f : X ⊗ Y ⟶ X ⊗ Z) :
    leftPartialTrace (r • f) = r • leftPartialTrace f := by
  simp [leftPartialTrace_def]

end Linear

end TauCeti
