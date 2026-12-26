/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Trace

/-!
# Coevaluation and evaluation under a group acting on both legs

Let `(X, Y)` be an exact pairing in a monoidal category, and let a group `G` act on `X` through
`ρ : G →* End X`. Then `G` acts on the dual `Y` by the mates of `ρ g⁻¹`, and `G × G` acts on
`X ⊗ Y`, one factor on each leg. The coevaluation `𝟙_ C ⟶ X ⊗ Y` is invariant under the diagonal of
`G × G`, but in general not under `G × G`: acting by `(g, h)` on it is the same as acting by
`g * h⁻¹` on the first leg. In a braided category the same holds for the braiding `X ⊗ Y ⟶ Y ⊗ X`
followed by the evaluation, and closing the loop gives the trace of `ρ (g * h⁻¹)`, which on the
diagonal is the dimension of `X`.

## Main declarations

* `CategoryTheory.ExactPairing.coevaluation_comp_tensorHom_rightMate`: a morphism on the first leg
  and a mate on the second leg, applied to the coevaluation, combine on the first leg.
* `CategoryTheory.ExactPairing.coevaluation_comp_tensorHom_rightMate_inv`,
  `CategoryTheory.ExactPairing.coevaluation_comp_tensorHom_rightMate_inv_self`: the action of
  `(g, h)` on the coevaluation, and its invariance under the diagonal.
* `CategoryTheory.ExactPairing.tensorHom_rightMate_inv_self_comp_evaluation`,
  `CategoryTheory.ExactPairing.tensorHom_rightMate_inv_self_comp_braiding_evaluation`: the
  invariance of the evaluation and of the symmetrized evaluation under the diagonal.
* `TauCeti.coevaluation_comp_tensorHom_rightMate_inv_comp_evaluation`: the closed loop with `(g, h)`
  inserted is the trace of `ρ (g * h⁻¹)`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  proof of Theorem IX.2.2
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace CategoryTheory.ExactPairing

/-- Applying `f` to the first leg and the mate of `g` to the second leg of a coevaluation is the
same as applying `g ≫ f` to the first leg of the coevaluation of the source of `g`. -/
@[reassoc]
theorem coevaluation_comp_tensorHom_rightMate {X X' Y Y' Z : C} (pX : ExactPairing X X')
    (pY : ExactPairing Y Y') (g : X ⟶ Y) (f : Y ⟶ Z) :
    η_ Y Y' ≫ (f ⊗ₘ rightMate pX pY g) = η_ X X' ≫ (g ≫ f) ▷ X' := by
  rw [tensorHom_def', coevaluation_comp_rightMate_assoc, comp_whiskerRight]

variable {G : Type w} [Group G] {X Y : C} (p : ExactPairing X Y) (ρ : G →* End X)

/-- Acting by `g` on `X` and by `h` on its dual `Y`, the coevaluation changes in the same way as
under the action of `g * h⁻¹` on `X` alone. -/
@[reassoc]
theorem coevaluation_comp_tensorHom_rightMate_inv (g h : G) :
    η_ X Y ≫ ((ρ g).asHom ⊗ₘ rightMate p p (ρ h⁻¹).asHom) = η_ X Y ≫ (ρ (g * h⁻¹)).asHom ▷ Y := by
  rw [coevaluation_comp_tensorHom_rightMate, map_mul, End.mul_asHom]

/-- The coevaluation is invariant under a group acting diagonally on `X` and its dual `Y`. -/
@[reassoc (attr := simp)]
theorem coevaluation_comp_tensorHom_rightMate_inv_self (g : G) :
    η_ X Y ≫ ((ρ g).asHom ⊗ₘ rightMate p p (ρ g⁻¹).asHom) = η_ X Y := by
  simp [coevaluation_comp_tensorHom_rightMate_inv]

/-- The evaluation is invariant under a group acting diagonally on the dual `Y` and on `X`. -/
@[reassoc (attr := simp)]
theorem tensorHom_rightMate_inv_self_comp_evaluation (g : G) :
    (rightMate p p (ρ g⁻¹).asHom ⊗ₘ (ρ g).asHom) ≫ ε_ X Y = ε_ X Y := by
  have h : (ρ g).asHom ≫ (ρ g⁻¹).asHom = 𝟙 X := by
    rw [← End.mul_asHom, ← map_mul, inv_mul_cancel, map_one, End.one_asHom]
  rw [tensorHom_def', Category.assoc, rightMate_comp_evaluation, ← whiskerLeft_comp_assoc, h,
    whiskerLeft_id, Category.id_comp]

-- Not a `simp` lemma: `simp` moves the braiding to the front and then uses the previous lemma.
/-- The braiding followed by the evaluation is invariant under a group acting diagonally on `X` and
its dual `Y`. -/
@[reassoc]
theorem tensorHom_rightMate_inv_self_comp_braiding_evaluation [BraidedCategory C] (g : G) :
    ((ρ g).asHom ⊗ₘ rightMate p p (ρ g⁻¹).asHom) ≫ (β_ X Y).hom ≫ ε_ X Y =
      (β_ X Y).hom ≫ ε_ X Y := by
  rw [braiding_naturality_assoc, tensorHom_rightMate_inv_self_comp_evaluation]

end CategoryTheory.ExactPairing

namespace TauCeti

variable [BraidedCategory C] {G : Type w} [Group G] {X Y : C} (p : ExactPairing X Y)
  (ρ : G →* End X)

/-- Acting by `g` on `X` and by `h` on its dual `Y` between the coevaluation and the symmetrized
evaluation gives the trace of `g * h⁻¹` on `X`. -/
theorem coevaluation_comp_tensorHom_rightMate_inv_comp_evaluation (g h : G) :
    η_ X Y ≫ ((ρ g).asHom ⊗ₘ rightMate p p (ρ h⁻¹).asHom) ≫ (β_ X Y).hom ≫ ε_ X Y =
      braidedTrace Y (ρ (g * h⁻¹)).asHom := by
  rw [coevaluation_comp_tensorHom_rightMate_inv_assoc, braidedTrace_def]

end TauCeti
