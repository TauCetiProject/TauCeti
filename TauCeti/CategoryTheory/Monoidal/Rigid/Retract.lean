/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# Exact pairings of retracts

Let `P` be an exact pairing of `X` with `Y`, let `Z` be a retract of `X` and let `W` be a retract
of `Y`. If the idempotent of `Y` cutting out `W` is the mate of the idempotent of `X` cutting out
`Z`, then compressing the coevaluation and evaluation of `P` to `Z` and `W` gives an exact pairing
of `Z` with `W`.

## Main declarations

* `CategoryTheory.ExactPairing.ofRetract`: the compressed pairing;
* `CategoryTheory.ExactPairing.ofRetract_coevaluation`,
  `CategoryTheory.ExactPairing.ofRetract_evaluation`: its coevaluation and evaluation.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y Z W : C}

private theorem ofRetract_coevaluation_evaluation (P : ExactPairing X Y) (h : Retract Z X)
    (k : Retract W Y) (hk : rightMate P P (h.r ≫ h.i) = k.r ≫ k.i) :
    W ◁ (η_ X Y ≫ h.r ▷ Y ≫ Z ◁ k.r) ≫ (α_ W Z W).inv ≫ (W ◁ h.i ≫ k.i ▷ X ≫ ε_ X Y) ▷ W =
      (ρ_ W).hom ≫ (λ_ W).inv := by
  calc
    _ = 𝟙 _ ⊗≫ W ◁ η_ X Y ⊗≫ W ◁ h.r ▷ Y ⊗≫ W ◁ (Z ◁ k.r ≫ h.i ▷ W) ⊗≫ k.i ▷ X ▷ W ⊗≫
          ε_ X Y ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (η_ X Y ≫ (h.r ≫ h.i) ▷ Y) ⊗≫ ((W ⊗ X) ◁ k.r ≫ (k.i ▷ X) ▷ W) ⊗≫
          ε_ X Y ▷ W ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (W ◁ (η_ X Y ≫ X ◁ (k.r ≫ k.i)) ≫ k.i ▷ (X ⊗ Y)) ⊗≫ (Y ⊗ X) ◁ k.r ⊗≫
          ε_ X Y ▷ W ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← coevaluation_comp_rightMate P P, hk]
      monoidal
    _ = 𝟙 _ ⊗≫ k.i ▷ 𝟙_ C ⊗≫ Y ◁ η_ X Y ⊗≫ ((Y ⊗ X) ◁ (k.r ≫ k.i ≫ k.r) ≫ ε_ X Y ▷ W) ⊗≫
          𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ k.i ▷ 𝟙_ C ⊗≫ (Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y) ⊗≫ 𝟙_ C ◁ k.r ⊗≫
          𝟙 _ := by
      rw [k.retract, Category.comp_id, whisker_exchange]
      monoidal
    _ = (ρ_ W).hom ≫ (k.i ≫ k.r) ≫ (λ_ W).inv := by
      rw [coevaluation_evaluation]
      monoidal
    _ = _ := by rw [k.retract, Category.id_comp]

private theorem ofRetract_evaluation_coevaluation (P : ExactPairing X Y) (h : Retract Z X)
    (k : Retract W Y) (hk : rightMate P P (h.r ≫ h.i) = k.r ≫ k.i) :
    (η_ X Y ≫ h.r ▷ Y ≫ Z ◁ k.r) ▷ Z ≫ (α_ Z W Z).hom ≫ Z ◁ (W ◁ h.i ≫ k.i ▷ X ≫ ε_ X Y) =
      (λ_ Z).hom ≫ (ρ_ Z).inv := by
  calc
    _ = 𝟙 _ ⊗≫ η_ X Y ▷ Z ⊗≫ h.r ▷ Y ▷ Z ⊗≫ Z ◁ k.r ▷ Z ⊗≫ Z ◁ (W ◁ h.i ≫ k.i ▷ X) ⊗≫
          Z ◁ ε_ X Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ X Y ▷ Z ⊗≫ (h.r ▷ (Y ⊗ Z) ≫
          Z ◁ ((k.r ≫ k.i) ▷ Z ≫ Y ◁ h.i ≫ ε_ X Y)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ ((η_ X Y ≫ X ◁ (k.r ≫ k.i)) ▷ Z ≫ (X ⊗ Y) ◁ h.i) ⊗≫ X ◁ ε_ X Y ⊗≫
          h.r ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ h.i ⊗≫ η_ X Y ▷ X ⊗≫ ((h.r ≫ h.i) ▷ (Y ⊗ X) ≫ X ◁ ε_ X Y) ⊗≫
          h.r ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      rw [← hk, coevaluation_comp_rightMate P P, ← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ h.i ⊗≫ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ⊗≫
          (h.r ≫ h.i ≫ h.r) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = (λ_ Z).hom ≫ (h.i ≫ h.r) ≫ (ρ_ Z).inv := by
      rw [evaluation_coevaluation, show h.r ≫ h.i ≫ h.r = h.r by simp]
      monoidal
    _ = _ := by rw [h.retract, Category.id_comp]

/-- The compression of an exact pairing of `X` with `Y` to a retract `Z` of `X` and a retract `W`
of `Y`, when the idempotent of `Y` cutting out `W` is the mate of the idempotent of `X` cutting
out `Z`.

Not an instance: it depends on the chosen retractions. -/
@[instance_reducible]
def ofRetract (P : ExactPairing X Y) (h : Retract Z X) (k : Retract W Y)
    (hk : rightMate P P (h.r ≫ h.i) = k.r ≫ k.i) : ExactPairing Z W where
  coevaluation' := η_ X Y ≫ h.r ▷ Y ≫ Z ◁ k.r
  evaluation' := W ◁ h.i ≫ k.i ▷ X ≫ ε_ X Y
  coevaluation_evaluation' := ofRetract_coevaluation_evaluation P h k hk
  evaluation_coevaluation' := ofRetract_evaluation_coevaluation P h k hk

/-- The coevaluation of a compressed pairing is the coevaluation followed by the two
retractions. -/
theorem ofRetract_coevaluation (P : ExactPairing X Y) (h : Retract Z X) (k : Retract W Y)
    (hk : rightMate P P (h.r ≫ h.i) = k.r ≫ k.i) :
    @coevaluation C _ _ Z W (P.ofRetract h k hk) = η_ X Y ≫ h.r ▷ Y ≫ Z ◁ k.r := (rfl)

/-- The evaluation of a compressed pairing is the two inclusions followed by the evaluation. -/
theorem ofRetract_evaluation (P : ExactPairing X Y) (h : Retract Z X) (k : Retract W Y)
    (hk : rightMate P P (h.r ≫ h.i) = k.r ≫ k.i) :
    @evaluation C _ _ Z W (P.ofRetract h k hk) = W ◁ h.i ≫ k.i ▷ X ≫ ε_ X Y := (rfl)

end CategoryTheory.ExactPairing
