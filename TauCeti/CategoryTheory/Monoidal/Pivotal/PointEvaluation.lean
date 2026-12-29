/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace.Basic

/-!
# Evaluating a point of an object against its right dual

Let `C` be a pivotal category and `y : 𝟙_ C ⟶ B` a point of an object `B`. Contracting `y` with the
right dual `Bᘁ` gives a morphism `Bᘁ ⟶ 𝟙_ C`. The contraction can be made with `y` to the right of
`Bᘁ`, by the evaluation, or with `y` to the left of `Bᘁ`, by the evaluation of the pivotal pairing.
The two results agree, because the pivotal structure is monoidal. As a consequence, the mate of the
morphism `S ⟶ S ⊗ B` which inserts `y` is computed with the pivotal pairing of `B`.

## Main results

* `TauCeti.leftUnitor_inv_comp_whiskerRight_evaluation`: the two contractions of `y` agree;
* `TauCeti.rightAdjointMate_rightUnitor_inv_comp_whiskerLeft`: the mate of the insertion of `y`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §4.7
-/

public section

open CategoryTheory MonoidalCategory ExactPairing

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

-- The dual of `𝟙_ C` here is the one chosen by the rigid structure, not `hasRightDualUnit`.
attribute [-instance] hasRightDualUnit in
/-- The two evaluations of `𝟙_ C` against its right dual agree, up to unitors. -/
private theorem leftUnitor_inv_comp_evaluation_unit :
    (λ_ ((𝟙_ C)ᘁ : C)).inv ≫ @evaluation C _ _ (𝟙_ C)ᘁ (𝟙_ C) (pivotalExactPairing (𝟙_ C)) =
    (ρ_ ((𝟙_ C)ᘁ : C)).inv ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ := by
  have h : ((ρ_ ((𝟙_ C)ᘁ : C)).inv ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ) ≫
      η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (λ_ ((𝟙_ C)ᘁ : C)).hom = 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ (ε_ (𝟙_ C) (𝟙_ C)ᘁ ▷ 𝟙_ C ≫ 𝟙_ C ◁ η_ (𝟙_ C) (𝟙_ C)ᘁ) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (((𝟙_ C)ᘁ : C) ◁ η_ (𝟙_ C) (𝟙_ C)ᘁ ⊗≫
          ε_ (𝟙_ C) (𝟙_ C)ᘁ ▷ ((𝟙_ C)ᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [coevaluation_evaluation'']; monoidal
  have h' : η_ (𝟙_ C) (𝟙_ C)ᘁ ≫
      @evaluation C _ _ (𝟙_ C)ᘁ (𝟙_ C) (pivotalExactPairing (𝟙_ C)) = 𝟙 _ := by
    rw [← rightTrace_unit (𝟙 (𝟙_ C)), rightTrace_def, id_whiskerRight, Category.id_comp]
  calc _ = (((ρ_ ((𝟙_ C)ᘁ : C)).inv ≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ) ≫
        η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (λ_ ((𝟙_ C)ᘁ : C)).hom) ≫ (λ_ ((𝟙_ C)ᘁ : C)).inv ≫
          @evaluation C _ _ (𝟙_ C)ᘁ (𝟙_ C) (pivotalExactPairing (𝟙_ C)) := by
        rw [h, Category.id_comp]
    _ = _ := by simp only [Category.assoc, Iso.hom_inv_id_assoc, h', Category.comp_id]

-- The dual of `𝟙_ C` here is the one chosen by the rigid structure, not `hasRightDualUnit`.
attribute [-instance] hasRightDualUnit in
/-- **Evaluating a point against the right dual does not depend on the side**: for `y : 𝟙_ C ⟶ B`,
inserting `y` to the left of `Bᘁ` and applying the evaluation of the pivotal pairing is inserting
`y` to the right of `Bᘁ` and applying the evaluation. -/
theorem leftUnitor_inv_comp_whiskerRight_evaluation {B : C} (y : 𝟙_ C ⟶ B) :
    (λ_ (Bᘁ : C)).inv ≫ y ▷ Bᘁ ≫ @evaluation C _ _ Bᘁ B (pivotalExactPairing B) =
      (ρ_ (Bᘁ : C)).inv ≫ Bᘁ ◁ y ≫ ε_ B Bᘁ := by
  have h : y ▷ Bᘁ ≫ @ExactPairing.evaluation C _ _ Bᘁ B (pivotalExactPairing B) =
      𝟙_ C ◁ yᘁ ≫ @ExactPairing.evaluation C _ _ (𝟙_ C)ᘁ (𝟙_ C) (pivotalExactPairing (𝟙_ C)) := by
    rw [pivotalExactPairing_evaluation, pivotalExactPairing_evaluation,
      whiskerLeft_rightAdjointMate_comp_pivotalIsoApp_hom_whiskerRight]
  rw [h, ← leftUnitor_inv_naturality_assoc, leftUnitor_inv_comp_evaluation_unit,
    rightUnitor_inv_naturality_assoc, rightAdjointMate_comp_evaluation]

/-- The mate of the morphism `S ⟶ S ⊗ B` which inserts a point `y : 𝟙_ C ⟶ B` on the right, in terms
of the comparison `(S ⊗ B)ᘁ ≅ Bᘁ ⊗ Sᘁ`: insert `y` to the left of `Bᘁ` and apply the evaluation of
the pivotal pairing. -/
theorem rightAdjointMate_rightUnitor_inv_comp_whiskerLeft (S : C) {B : C} (y : 𝟙_ C ⟶ B) :
    ((ρ_ S).inv ≫ S ◁ y)ᘁ = (rightDualTensorIso S B).hom ≫ (λ_ _).inv ≫ y ▷ (Bᘁ ⊗ Sᘁ) ≫
      (α_ _ _ _).inv ≫ @evaluation C _ _ Bᘁ B (pivotalExactPairing B) ▷ Sᘁ ≫ (λ_ _).hom := by
  refine rightHom_ext (X := S) (Y := (Sᘁ : C)) ?_
  rw [rightAdjointMate_comp_evaluation, ← rightDualTensorIso_hom_whiskerRight_evaluation,
    ExactPairing.tensor_evaluation]
  calc _ = (rightDualTensorIso S B).hom ▷ S ⊗≫ (Bᘁ ◁ ((Sᘁ ⊗ S) ◁ y ≫ ε_ S Sᘁ ▷ B)) ⊗≫
        ε_ B Bᘁ := by
        rw [whisker_exchange_assoc]; monoidal
    _ = (rightDualTensorIso S B).hom ▷ S ⊗≫ Bᘁ ◁ ε_ S Sᘁ ⊗≫
        ((ρ_ (Bᘁ : C)).inv ≫ Bᘁ ◁ y ≫ ε_ B Bᘁ) := by
        rw [whisker_exchange]; monoidal
    _ = (rightDualTensorIso S B).hom ▷ S ⊗≫ (Bᘁ ◁ ε_ S Sᘁ ≫
        ((λ_ (Bᘁ : C)).inv ≫ y ▷ Bᘁ ≫
          @evaluation C _ _ Bᘁ B (pivotalExactPairing B)) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [← leftUnitor_inv_comp_whiskerRight_evaluation]; monoidal
    _ = _ := by
        rw [whisker_exchange]; monoidal

end TauCeti
