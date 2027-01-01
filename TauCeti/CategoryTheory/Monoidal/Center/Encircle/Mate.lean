/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Encircle

/-!
# Reversing and joining strands led around an object of the Drinfeld centre

Let `C` be a pivotal category and `X` an object of its Drinfeld centre. The operations
`CategoryTheory.Center.encircle` and `CategoryTheory.Center.coencircle` lead a strand around `X` in
the two directions. This file compares them for a strand and its dual, when `X` first maps to an
object `V` which is moved past the strand, and describes how a strand led around `X` joins a pair
of strands opened next to `X`.

## Main results

* `CategoryTheory.Center.encircle_whiskerRight_comp_eq_coencircle`: encircling by `A` is encircling
  by a right dual of `A` in the other direction;
* `CategoryTheory.Center.exists_encircle_eq_coencircle`: the simultaneous reversal for two
  morphisms which are adjoint for nested evaluations;
* `CategoryTheory.Center.coevaluation_comp_β_hom_comp_whiskerLeft_coencircle`: joining a strand led
  around `X` to a strand opened next to `X`.

## References

* S.-H. Ng, P. Schauenburg, *Congruence subgroups and generalized Frobenius–Schur indicators*,
  Comm. Math. Phys. **300** (2010), 1–46, [arXiv:0806.2493](https://arxiv.org/abs/0806.2493), §2
-/

public section

open CategoryTheory MonoidalCategory ExactPairing TauCeti

universe v u

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- **Reversing an encircling strand**: encircling by `A` is encircling by a right dual `B` of `A`
in the other direction. A morphism `h : V ⊗ A ⟶ A ⊗ V` is replaced by its mate
`B ⊗ V ⟶ V ⊗ B`, which opens `A ⊗ B`, applies `h`, and closes `B ⊗ A`. -/
theorem encircle_whiskerRight_comp_eq_coencircle {A B V : C} (p : ExactPairing A B)
    (h : V ⊗ A ⟶ A ⊗ V) (X : Center C) (f : X.1 ⟶ V) :
    encircle X (f ▷ A ≫ h) = coencircle X (B ◁ f ≫ (𝟙 _ ⊗≫ B ◁ V ◁
      @ExactPairing.coevaluation C _ _ A B p ⊗≫ B ◁ h ▷ B ⊗≫
        @ExactPairing.evaluation C _ _ A B p ▷ V ▷ B ⊗≫ 𝟙 _)) := by
  rw [encircle_eq_of_exactPairing X p, coencircle_eq_of_exactPairing X p.pivotalSwap,
    pivotalSwap_pivotalSwap]
  let c := @ExactPairing.coevaluation C _ _ B A p.pivotalSwap
  let η := @ExactPairing.coevaluation C _ _ A B p
  let ε := @ExactPairing.evaluation C _ _ A B p
  symm
  calc _ = 𝟙 _ ⊗≫ X.1 ◁ c ⊗≫ (X.2.β B).hom ▷ A ⊗≫ B ◁ f ▷ A ⊗≫
        B ◁ (V ◁ η ▷ A ⊗≫ h ▷ (B ⊗ A)) ⊗≫ (ε ▷ (V ⊗ B ⊗ A) ≫ 𝟙_ C ◁ V ◁ ε) ⊗≫ 𝟙 _ := by
        simp only [c, η, ε]; monoidal
    _ = 𝟙 _ ⊗≫ X.1 ◁ c ⊗≫ (X.2.β B).hom ▷ A ⊗≫ B ◁ f ▷ A ⊗≫
        B ◁ (V ◁ η ▷ A ⊗≫ (h ▷ (B ⊗ A) ≫ (A ⊗ V) ◁ ε)) ⊗≫ ε ▷ V ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X.1 ◁ c ⊗≫ (X.2.β B).hom ▷ A ⊗≫ B ◁ f ▷ A ⊗≫
        B ◁ V ◁ (η ▷ A ⊗≫ A ◁ ε) ⊗≫ B ◁ h ⊗≫ ε ▷ V ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [@ExactPairing.evaluation_coevaluation'' C _ _ A B p]; simp only [c, ε]; monoidal

/-- **Reversing both strands**: let `B` be a right dual of `A` and `W` a right dual of `V`, and let
`h : V ⊗ A ⟶ A ⊗ V` and `h' : W ⊗ B ⟶ B ⊗ W` be adjoint for the nested evaluations of `W ⊗ B` with
`A ⊗ V` and of `B ⊗ W` with `V ⊗ A`. Then a single morphism `g : B ⊗ V ⟶ V ⊗ B` describes both the
reversal of the strand `A` in `h` and the reversal of the strand `W` in `h'`. -/
theorem exists_encircle_eq_coencircle {A B V W : C} (p : ExactPairing A B) (q : ExactPairing V W)
    (h : V ⊗ A ⟶ A ⊗ V) (h' : W ⊗ B ⟶ B ⊗ W)
    (H : h' ▷ (V ⊗ A) ⊗≫ B ◁ @ExactPairing.evaluation C _ _ V W q ▷ A ⊗≫
        @ExactPairing.evaluation C _ _ A B p =
      (W ⊗ B) ◁ h ⊗≫ W ◁ @ExactPairing.evaluation C _ _ A B p ▷ V ⊗≫
        @ExactPairing.evaluation C _ _ V W q) :
    ∃ g : B ⊗ V ⟶ V ⊗ B,
      (∀ (X : Center C) (f : X.1 ⟶ V), encircle X (f ▷ A ≫ h) = coencircle X (B ◁ f ≫ g)) ∧
      ∀ (X : Center C) (x : X.1 ⟶ B), encircle X (x ▷ V ≫ g) = coencircle X (W ◁ x ≫ h') := by
  refine ⟨_, encircle_whiskerRight_comp_eq_coencircle p h, fun X x ↦
    (encircle_whiskerRight_comp_eq_coencircle q _ X x).trans ?_⟩
  congr 2
  let η := @ExactPairing.coevaluation C _ _ A B p
  let ε := @ExactPairing.evaluation C _ _ A B p
  let η' := @ExactPairing.coevaluation C _ _ V W q
  let ε' := @ExactPairing.evaluation C _ _ V W q
  calc _ = 𝟙 _ ⊗≫ W ◁ B ◁ η' ⊗≫ W ◁ B ◁ V ◁ η ▷ W ⊗≫
        ((W ⊗ B) ◁ h ⊗≫ W ◁ ε ▷ V ⊗≫ ε') ▷ (B ⊗ W) ⊗≫ 𝟙 _ := by
        simp only [η, ε, η', ε']; monoidal
    _ = 𝟙 _ ⊗≫ ((W ⊗ B) ◁ (η' ⊗≫ V ◁ η ▷ W) ≫ h' ▷ _) ⊗≫
        (B ◁ ε' ▷ A ⊗≫ ε) ▷ (B ⊗ W) ⊗≫ 𝟙 _ := by
        rw [← H]; simp only [ε, ε']; monoidal
    _ = h' ⊗≫ B ◁ W ◁ η' ⊗≫ B ◁ ((W ⊗ V) ◁ η ≫ ε' ▷ (A ⊗ B)) ▷ W ⊗≫
        ε ▷ (B ⊗ W) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = h' ⊗≫ B ◁ (W ◁ η' ⊗≫ ε' ▷ W) ⊗≫ (B ◁ η ⊗≫ ε ▷ B) ▷ W ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [@ExactPairing.coevaluation_evaluation'' C _ _ A B p,
          @ExactPairing.coevaluation_evaluation'' C _ _ V W q]
        monoidal

/-- Opening `Y ⊗ Yᘁ` to the right of `Z` and moving `Z` past `Y` commutes with leading a further
strand `B` around `Z`: the two strands together form the strand `Y ⊗ B`. -/
theorem coevaluation_comp_β_hom_comp_whiskerLeft_coencircle (Z : Center C) {V B : C}
    (φ : Z.1 ⟶ V) (g : B ⊗ V ⟶ V ⊗ B) (Y : C) :
    (ρ_ Z.1).inv ≫ Z.1 ◁ η_ Y Yᘁ ≫ (α_ Z.1 Y Yᘁ).inv ≫ (Z.2.β Y).hom ▷ Yᘁ ≫
        (α_ Y Z.1 Yᘁ).hom ≫ Y ◁ coencircle Z (B ◁ φ ≫ g) ▷ Yᘁ =
      ((ρ_ Z.1).inv ≫ Z.1 ◁ η_ (Y ⊗ B) (Y ⊗ B)ᘁ ≫ (α_ Z.1 (Y ⊗ B) (Y ⊗ B)ᘁ).inv ≫
        (Z.2.β (Y ⊗ B)).hom ▷ (Y ⊗ B)ᘁ ≫ (α_ (Y ⊗ B) Z.1 (Y ⊗ B)ᘁ).hom ≫
          (Y ⊗ B) ◁ φ ▷ (Y ⊗ B)ᘁ) ≫
      ((Y ⊗ B) ◁ V ◁ (rightDualTensorIso Y B).hom ⊗≫ Y ◁ g ▷ (Bᘁ ⊗ Yᘁ) ⊗≫
        Y ◁ V ◁ (@ExactPairing.evaluation C _ _ (Bᘁ : C) B (pivotalExactPairing B) ▷ Yᘁ ≫
          (λ_ _).hom)) := by
  let e := @ExactPairing.evaluation C _ _ (Bᘁ : C) B (pivotalExactPairing B)
  rw [coencircle_def]
  symm
  calc _ = 𝟙 _ ⊗≫ Z.1 ◁ η_ (Y ⊗ B) (Y ⊗ B)ᘁ ⊗≫ (Z.2.β (Y ⊗ B)).hom ▷ (Y ⊗ B)ᘁ ⊗≫
        ((Y ⊗ B) ◁ (φ ▷ (Y ⊗ B)ᘁ ≫ V ◁ (rightDualTensorIso Y B).hom)) ⊗≫
          Y ◁ g ▷ (Bᘁ ⊗ Yᘁ) ⊗≫ Y ◁ V ◁ e ▷ Yᘁ ⊗≫ 𝟙 _ := by simp only [e]; monoidal
    _ = 𝟙 _ ⊗≫ Z.1 ◁ η_ (Y ⊗ B) (Y ⊗ B)ᘁ ⊗≫ ((Z.2.β (Y ⊗ B)).hom ▷ (Y ⊗ B)ᘁ ≫
        ((Y ⊗ B) ⊗ Z.1) ◁ (rightDualTensorIso Y B).hom) ⊗≫ (Y ⊗ B) ◁ φ ▷ (Bᘁ ⊗ Yᘁ) ⊗≫
          Y ◁ g ▷ (Bᘁ ⊗ Yᘁ) ⊗≫ Y ◁ V ◁ e ▷ Yᘁ ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Z.1 ◁ (η_ (Y ⊗ B) (Y ⊗ B)ᘁ ≫ (Y ⊗ B) ◁ (rightDualTensorIso Y B).hom) ⊗≫
        (Z.2.β (Y ⊗ B)).hom ▷ (Bᘁ ⊗ Yᘁ) ⊗≫ (Y ⊗ B) ◁ φ ▷ (Bᘁ ⊗ Yᘁ) ⊗≫
          Y ◁ g ▷ (Bᘁ ⊗ Yᘁ) ⊗≫ Y ◁ V ◁ e ▷ Yᘁ ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Z.1 ◁ η_ Y Yᘁ ⊗≫ ((Z.1 ⊗ Y) ◁ η_ B Bᘁ ≫ (Z.2.β Y).hom ▷ (B ⊗ Bᘁ)) ▷ Yᘁ ⊗≫
        Y ◁ (Z.2.β B).hom ▷ (Bᘁ ⊗ Yᘁ) ⊗≫ (Y ⊗ B) ◁ φ ▷ (Bᘁ ⊗ Yᘁ) ⊗≫
          Y ◁ g ▷ (Bᘁ ⊗ Yᘁ) ⊗≫ Y ◁ V ◁ e ▷ Yᘁ ⊗≫ 𝟙 _ := by
        rw [coevaluation_comp_whiskerLeft_rightDualTensorIso_hom, ExactPairing.tensor_coevaluation,
          Z.2.monoidal]
        monoidal
    _ = _ := by rw [whisker_exchange]; simp only [e]; monoidal

end CategoryTheory.Center
