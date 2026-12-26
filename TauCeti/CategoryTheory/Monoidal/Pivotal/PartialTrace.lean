/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Data.Fintype.BigOperators

/-!
# Partial traces in a pivotal category

In a pivotal category `C`, closing the first factor `X` of a morphism `h : X ⊗ Y ⟶ X ⊗ Z` using the
coevaluation of `pivotalExactPairing X` and the evaluation `ε_ X Xᘁ` yields the *left partial
trace* `TauCeti.leftPartialTrace h : Y ⟶ Z`. Closing the last factor of
`h : Y ⊗ X ⟶ Z ⊗ X` with the ordinary coevaluation and pivotal evaluation gives the right partial
trace. The two right-trace decompositions in `TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor`
use this right closure.

The left partial trace is the operation underlying `TauCeti.leftTrace_tensorObj` (in
`TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor`, together with
`TauCeti.leftTrace_leftPartialTrace` and `TauCeti.leftPartialTrace_tensorObj`). The left partial
trace is natural in the untraced variables `Y` and `Z`, cyclic in the traced variable `X`, and
compatible with tensoring an untouched factor on the right. It decomposes over a binary
biproduct in a preadditive category. For an additive tensor product it is additive and decomposes
along arbitrary finite resolutions of the identity. It is `R`-linear in an `R`-linear monoidal
category.

## Main declarations

* `TauCeti.leftPartialTrace`: the left partial trace of `h : X ⊗ Y ⟶ X ⊗ Z` over `X`;
* `TauCeti.rightPartialTrace`: the right partial trace of `h : Y ⊗ X ⟶ Z ⊗ X` over `X`;
* `TauCeti.rightPartialTrace_whiskerRight_comp` and `TauCeti.rightPartialTrace_comp_whiskerRight`:
  naturality in the untraced factor of the right partial trace;
* `TauCeti.rightPartialTrace_id`, `TauCeti.rightPartialTrace_whiskerRight`, and
  `TauCeti.rightPartialTrace_unit`: the identity, pure-whiskering, and tensor-unit formulas;
* `TauCeti.rightPartialTrace_whiskerLeft_comp` and
  `TauCeti.rightPartialTrace_conj_whiskerLeft`: cyclicity and isomorphism invariance in the traced
  factor;
* `TauCeti.rightPartialTrace_whiskerLeft`: compatibility with an untouched factor on the left;
* `TauCeti.rightPartialTrace_zero`, `TauCeti.rightPartialTrace_add`,
  `TauCeti.rightPartialTrace_sum`, `TauCeti.rightPartialTrace_neg`,
  `TauCeti.rightPartialTrace_sub`, and `TauCeti.rightPartialTrace_smul`: additivity and linearity;
* `TauCeti.leftPartialTrace_whiskerLeft_comp` and `TauCeti.leftPartialTrace_comp_whiskerLeft`:
  naturality in the untraced factor;
* `TauCeti.leftPartialTrace_whiskerRight_comp` and `TauCeti.leftPartialTrace_conj_whiskerRight`:
  cyclicity and isomorphism invariance in the traced factor;
* `TauCeti.leftPartialTrace_whiskerRight`: compatibility with an untouched factor on the right;
* `TauCeti.leftPartialTrace_eq_sum_of_sum_comp_eq_id`: expansion along a finite resolution of
  the identity on the traced factor;
* `TauCeti.leftPartialTrace_biprod`: decomposition over a binary biproduct in the traced factor.

## References

* M. Bärenz, J. Barrett, *Dichromatic State Sum Models for Four-Manifolds from Pivotal Functors*,
  [doi:10.1007/s00220-017-3012-9](https://doi.org/10.1007/s00220-017-3012-9), pp. 668–670
  and Lemma 2.37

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

/-- The right partial trace of the identity on `Y ⊗ X` is right action by `rightDim X`. -/
theorem rightPartialTrace_id (Y X : C) :
    rightPartialTrace (𝟙 (Y ⊗ X)) = (ρ_ Y).inv ≫ Y ◁ rightDim X ≫ (ρ_ Y).hom := by
  rw [rightPartialTrace_def, ← rightTrace_id, rightTrace_def]
  monoidal

/-- The right partial trace of `f ▷ X` is right action by `rightDim X` followed by `f`. -/
theorem rightPartialTrace_whiskerRight {X Y Z : C} (f : Y ⟶ Z) :
    rightPartialTrace (f ▷ X) = (ρ_ Y).inv ≫ Y ◁ rightDim X ≫ (ρ_ Y).hom ≫ f := by
  rw [← Category.comp_id (f ▷ X), rightPartialTrace_whiskerRight_comp,
    rightPartialTrace_id, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality]

/-- The right partial trace over the tensor unit strips the right unitors. -/
@[simp]
theorem rightPartialTrace_unit {Y Z : C} (h : Y ⊗ 𝟙_ C ⟶ Z ⊗ 𝟙_ C) :
    rightPartialTrace h = (ρ_ Y).inv ≫ h ≫ (ρ_ Z).hom := by
  have hh : h = ((ρ_ Y).inv ≫ h ≫ (ρ_ Z).hom) ▷ 𝟙_ C := by
    simp [rightUnitor_inv_naturality_assoc]
  conv_lhs => rw [hh]
  rw [rightPartialTrace_whiskerRight, rightDim_unit, whiskerLeft_id, Category.id_comp,
    Iso.inv_hom_id_assoc]

/-- **Cyclicity of the right partial trace in the traced factor**:
`rightPartialTrace (Y ◁ f ≫ h) = rightPartialTrace (h ≫ Z ◁ f)`. -/
theorem rightPartialTrace_whiskerLeft_comp {X₁ X₂ Y Z : C} (f : X₁ ⟶ X₂)
    (h : Y ⊗ X₂ ⟶ Z ⊗ X₁) :
    rightPartialTrace (Y ◁ f ≫ h) = rightPartialTrace (h ≫ Z ◁ f) := by
  rw [rightPartialTrace_def, rightPartialTrace_def, pivotalExactPairing_evaluation,
    pivotalExactPairing_evaluation, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    comp_whiskerRight]
  calc
    _ = (ρ_ Y).inv ≫ Y ◁ (η_ X₁ X₁ᘁ ≫ f ▷ X₁ᘁ) ≫
          (α_ Y X₂ X₁ᘁ).inv ≫ h ▷ X₁ᘁ ≫ (α_ Z X₁ X₁ᘁ).hom ≫
          Z ◁ ((pivotalIsoApp X₁).hom ▷ X₁ᘁ ≫ ε_ X₁ᘁ X₁ᘁᘁ) ≫ (ρ_ Z).hom := by
      monoidal
    _ = (ρ_ Y).inv ≫ Y ◁ (η_ X₂ X₂ᘁ ≫ X₂ ◁ (fᘁ)) ≫
          (α_ Y X₂ X₁ᘁ).inv ≫ h ▷ X₁ᘁ ≫ (α_ Z X₁ X₁ᘁ).hom ≫
          Z ◁ ((pivotalIsoApp X₁).hom ▷ X₁ᘁ ≫ ε_ X₁ᘁ X₁ᘁᘁ) ≫ (ρ_ Z).hom := by
      rw [coevaluation_comp_rightAdjointMate]
    _ = (ρ_ Y).inv ≫ Y ◁ η_ X₂ X₂ᘁ ≫ (α_ Y X₂ X₂ᘁ).inv ≫
          ((Y ⊗ X₂) ◁ (fᘁ) ≫ h ▷ X₁ᘁ) ≫ (α_ Z X₁ X₁ᘁ).hom ≫
          Z ◁ ((pivotalIsoApp X₁).hom ▷ X₁ᘁ ≫ ε_ X₁ᘁ X₁ᘁᘁ) ≫ (ρ_ Z).hom := by
      monoidal
    _ = (ρ_ Y).inv ≫ Y ◁ η_ X₂ X₂ᘁ ≫ (α_ Y X₂ X₂ᘁ).inv ≫ h ▷ X₂ᘁ ≫
          (α_ Z X₁ X₂ᘁ).hom ≫ Z ◁ (X₁ ◁ (fᘁ) ≫
            (pivotalIsoApp X₁).hom ▷ X₁ᘁ ≫ ε_ X₁ᘁ X₁ᘁᘁ) ≫ (ρ_ Z).hom := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation (fᘁ),
        ← comp_whiskerRight_assoc, ← pivotalIsoApp_hom_naturality f]
      monoidal

/-- The right partial trace is invariant under conjugation by an isomorphism in the traced
factor. -/
theorem rightPartialTrace_conj_whiskerLeft {X₁ X₂ Y Z : C} (e : X₁ ≅ X₂)
    (h : Y ⊗ X₁ ⟶ Z ⊗ X₁) :
    rightPartialTrace (Y ◁ e.inv ≫ h ≫ Z ◁ e.hom) = rightPartialTrace h := by
  rw [rightPartialTrace_whiskerLeft_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    e.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- An untouched factor `W` on the left pulls out of the right partial trace. -/
theorem rightPartialTrace_whiskerLeft (W : C) {X Y Z : C} (h : Y ⊗ X ⟶ Z ⊗ X) :
    rightPartialTrace ((α_ W Y X).hom ≫ W ◁ h ≫ (α_ W Z X).inv) =
      W ◁ rightPartialTrace h := by
  rw [rightPartialTrace_def, rightPartialTrace_def]
  monoidal

section Zero

variable [HasZeroMorphisms C]

/-- The left partial trace of the zero morphism is zero. -/
@[simp]
theorem leftPartialTrace_zero (X Y Z : C) :
    leftPartialTrace (0 : X ⊗ Y ⟶ X ⊗ Z) = 0 := by
  simp [leftPartialTrace_def]

/-- The right partial trace of the zero morphism is zero. -/
@[simp]
theorem rightPartialTrace_zero (X Y Z : C) :
    rightPartialTrace (0 : Y ⊗ X ⟶ Z ⊗ X) = 0 := by
  simp [rightPartialTrace_def]

end Zero

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- The left partial trace is additive. -/
@[simp]
theorem leftPartialTrace_add {X Y Z : C} (f g : X ⊗ Y ⟶ X ⊗ Z) :
    leftPartialTrace (f + g) = leftPartialTrace f + leftPartialTrace g := by
  simp [leftPartialTrace_def]

/-- The right partial trace is additive. -/
@[simp]
theorem rightPartialTrace_add {X Y Z : C} (f g : Y ⊗ X ⟶ Z ⊗ X) :
    rightPartialTrace (f + g) = rightPartialTrace f + rightPartialTrace g := by
  simp [rightPartialTrace_def]

/-- The left partial trace commutes with finite sums. -/
@[simp]
theorem leftPartialTrace_sum {ι : Type*} {X Y Z : C} (s : Finset ι) (f : ι → (X ⊗ Y ⟶ X ⊗ Z)) :
    leftPartialTrace (∑ i ∈ s, f i) = ∑ i ∈ s, leftPartialTrace (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- The right partial trace commutes with finite sums. -/
@[simp]
theorem rightPartialTrace_sum {ι : Type*} {X Y Z : C} (s : Finset ι)
    (f : ι → (Y ⊗ X ⟶ Z ⊗ X)) :
    rightPartialTrace (∑ i ∈ s, f i) = ∑ i ∈ s, rightPartialTrace (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- The left partial trace commutes with negation. -/
@[simp]
theorem leftPartialTrace_neg {X Y Z : C} (f : X ⊗ Y ⟶ X ⊗ Z) :
    leftPartialTrace (-f) = -leftPartialTrace f :=
  eq_neg_of_add_eq_zero_left (by rw [← leftPartialTrace_add, neg_add_cancel, leftPartialTrace_zero])

/-- The right partial trace commutes with negation. -/
@[simp]
theorem rightPartialTrace_neg {X Y Z : C} (f : Y ⊗ X ⟶ Z ⊗ X) :
    rightPartialTrace (-f) = -rightPartialTrace f :=
  eq_neg_of_add_eq_zero_left (by rw [← rightPartialTrace_add, neg_add_cancel,
    rightPartialTrace_zero])

/-- The left partial trace commutes with subtraction. -/
@[simp]
theorem leftPartialTrace_sub {X Y Z : C} (f g : X ⊗ Y ⟶ X ⊗ Z) :
    leftPartialTrace (f - g) = leftPartialTrace f - leftPartialTrace g := by
  rw [sub_eq_add_neg, leftPartialTrace_add, leftPartialTrace_neg, sub_eq_add_neg]

/-- The right partial trace commutes with subtraction. -/
@[simp]
theorem rightPartialTrace_sub {X Y Z : C} (f g : Y ⊗ X ⟶ Z ⊗ X) :
    rightPartialTrace (f - g) = rightPartialTrace f - rightPartialTrace g := by
  rw [sub_eq_add_neg, rightPartialTrace_add, rightPartialTrace_neg, sub_eq_add_neg]
variable {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]

/-- The left partial trace is `R`-linear in an `R`-linear monoidal category. -/
@[simp]
theorem leftPartialTrace_smul {X Y Z : C} (r : R) (f : X ⊗ Y ⟶ X ⊗ Z) :
    leftPartialTrace (r • f) = r • leftPartialTrace f := by
  simp [leftPartialTrace_def]

/-- The right partial trace is `R`-linear in an `R`-linear monoidal category. -/
@[simp]
theorem rightPartialTrace_smul {X Y Z : C} (r : R) (f : Y ⊗ X ⟶ Z ⊗ X) :
    rightPartialTrace (r • f) = r • rightPartialTrace f := by
  simp [rightPartialTrace_def]

end Linear

section Resolution

variable [Preadditive C]

omit [PivotalCategory C] [Preadditive C] in
/-- The composite of right and left tensoring maps a morphism to its two-sided whiskering. -/
private theorem tensorRight_comp_tensorLeft_map {X Y U V : C} (f : U ⟶ V) :
    (tensorRight Y ⋙ tensorLeft Xᘁ).map f = Xᘁ ◁ (f ▷ Y) := by
  simp only [Functor.comp_map, tensorLeft, tensorRight, curriedTensor_obj_map,
    curriedTensor_map_app, Functor.flip_obj_map]

/-- A resolution after whiskering on both sides suffices for the diagonal expansion. -/
private theorem leftPartialTrace_eq_sum_of_whiskered_resolution {ι : Type*} {X Y Z : C}
    {W : ι → C} (s : Finset ι) (p : ∀ i, X ⟶ W i) (j : ∀ i, W i ⟶ X)
    (hs : ∑ i ∈ s, (tensorRight Y ⋙ tensorLeft Xᘁ).map (p i) ≫
      (tensorRight Y ⋙ tensorLeft Xᘁ).map (j i) = 𝟙 ((tensorRight Y ⋙ tensorLeft Xᘁ).obj X))
    (h : X ⊗ Y ⟶ X ⊗ Z) :
    leftPartialTrace h = ∑ i ∈ s, leftPartialTrace (j i ▷ Y ≫ h ≫ p i ▷ Z) := by
  have hwhiskered : ∑ i ∈ s, (Xᘁ ◁ (p i ▷ Y)) ≫ (Xᘁ ◁ (j i ▷ Y)) =
      𝟙 (Xᘁ ⊗ (X ⊗ Y)) := by
    simpa only [tensorRight_comp_tensorLeft_map, Functor.comp_obj, tensorLeft, tensorRight,
      Functor.flip_obj_obj, curriedTensor_obj_obj] using hs
  calc
    leftPartialTrace h = ∑ i ∈ s, leftPartialTrace ((p i ≫ j i) ▷ Y ≫ h) := by
      rw [leftPartialTrace_def, ← Category.id_comp (Xᘁ ◁ h), ← hwhiskered]
      simp only [leftPartialTrace_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, Preadditive.sum_comp, Preadditive.comp_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [comp_whiskerRight, Category.assoc, leftPartialTrace_whiskerRight_comp]
      simp only [Category.assoc]

/-- A finite resolution of the identity on the traced factor expands the left partial trace into
the sum of the traces of its diagonal components when the composite whiskering functor on
the traced factor is additive. See Bärenz–Barrett, Lemma 2.37, for the identity resolution
arising from dual bases in a spherical fusion category. -/
theorem leftPartialTrace_eq_sum_of_sum_comp_eq_id {ι : Type*} {X Y Z : C} {W : ι → C}
    [(tensorRight Y ⋙ tensorLeft Xᘁ).Additive] (s : Finset ι) (p : ∀ i, X ⟶ W i) (j : ∀ i, W i ⟶ X)
    (hs : ∑ i ∈ s, p i ≫ j i = 𝟙 X) (h : X ⊗ Y ⟶ X ⊗ Z) :
    leftPartialTrace h = ∑ i ∈ s, leftPartialTrace (j i ▷ Y ≫ h ≫ p i ▷ Z) := by
  apply leftPartialTrace_eq_sum_of_whiskered_resolution s p j _ h
  have hmap := congrArg ((tensorRight Y ⋙ tensorLeft Xᘁ).map : (X ⟶ X) → _) hs
  simpa only [Functor.map_sum, Functor.map_comp,
    (tensorRight Y ⋙ tensorLeft Xᘁ).map_id] using hmap

/-- The left partial trace over a binary biproduct is the sum of the left partial traces of its
two diagonal components, using the binary biproduct's resolution of the identity. -/
theorem leftPartialTrace_biprod {X₁ X₂ Y Z : C} [HasBinaryBiproduct X₁ X₂]
    (h : (X₁ ⊞ X₂) ⊗ Y ⟶ (X₁ ⊞ X₂) ⊗ Z) :
    leftPartialTrace h =
      leftPartialTrace (biprod.inl ▷ Y ≫ h ≫ biprod.fst ▷ Z) +
        leftPartialTrace (biprod.inr ▷ Y ≫ h ≫ biprod.snd ▷ Z) := by
  let B : C := X₁ ⊞ X₂
  let W : Bool → C := fun b => cond b X₁ X₂
  let p : ∀ b, B ⟶ W b
    | true => (biprod.fst : X₁ ⊞ X₂ ⟶ X₁)
    | false => (biprod.snd : X₁ ⊞ X₂ ⟶ X₂)
  let j : ∀ b, W b ⟶ B
    | true => (biprod.inl : X₁ ⟶ X₁ ⊞ X₂)
    | false => (biprod.inr : X₂ ⟶ X₁ ⊞ X₂)
  have p_true : p true = (biprod.fst : X₁ ⊞ X₂ ⟶ X₁) := rfl
  have p_false : p false = (biprod.snd : X₁ ⊞ X₂ ⟶ X₂) := rfl
  have j_true : j true = (biprod.inl : X₁ ⟶ X₁ ⊞ X₂) := rfl
  have j_false : j false = (biprod.inr : X₂ ⟶ X₁ ⊞ X₂) := rfl
  -- Both whiskerings preserve the given binary biproduct by rigidity.
  have : PreservesLimit (pair X₁ X₂) (tensorRight Y ⋙ tensorLeft Bᘁ) :=
    inferInstance
  have : PreservesBinaryBiproduct X₁ X₂ (tensorRight Y ⋙ tensorLeft Bᘁ) :=
    preservesBinaryBiproduct_of_preservesBinaryProduct _
  have htotal := IsBilimit.binary_total
    (isBinaryBilimitOfPreserves (tensorRight Y ⋙ tensorLeft Bᘁ)
      (BinaryBiproduct.isBilimit X₁ X₂))
  have hs : ∑ b, (tensorRight Y ⋙ tensorLeft Bᘁ).map (p b) ≫
      (tensorRight Y ⋙ tensorLeft Bᘁ).map (j b) = 𝟙 ((tensorRight Y ⋙ tensorLeft Bᘁ).obj B) := by
    simpa only [Fintype.sum_bool, p_true, p_false, j_true, j_false,
      Functor.mapBinaryBicone_pt, Functor.mapBinaryBicone_fst, Functor.mapBinaryBicone_snd,
      Functor.mapBinaryBicone_inl, Functor.mapBinaryBicone_inr] using htotal
  simpa only [Fintype.sum_bool, p_true, p_false, j_true, j_false] using
    leftPartialTrace_eq_sum_of_whiskered_resolution Finset.univ p j hs h

end Resolution

end TauCeti
