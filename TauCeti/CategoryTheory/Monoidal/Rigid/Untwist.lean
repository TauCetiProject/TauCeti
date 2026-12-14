/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Twisted

/-!
# Untwisting a pairing twisted by an object of dimension one

Let `P` be a pairing of `X` and `Y` twisted by `V` in a symmetric monoidal category
(`TauCeti.TwistedPairing X Y V`), with coevaluation `V ⟶ X ⊗ Y` and evaluation `Y ⊗ X ⟶ V`, and
let `W` be a right dual of `V`. Pairing the value `V` with `W` turns `P` into an ordinary pairing
of `X` and `Y ⊗ W`, with coevaluation and evaluation

`𝟙 ⟶ V ⊗ W ⟶ (X ⊗ Y) ⊗ W ≅ X ⊗ (Y ⊗ W)`,
`(Y ⊗ W) ⊗ X ⟶ (W ⊗ Y) ⊗ X ≅ W ⊗ (Y ⊗ X) ⟶ W ⊗ V ⟶ 𝟙`,

the second interchanging `Y` and `W` before evaluating `P` and then `W ⊗ V`. One of its zigzags
holds for every `V`, by the zigzags of `P` and of `(V, W)`. In the other, the line of `V` closes
into a loop around which `V` and `W` cross once: up to unitors it is `X` whiskered with the
**dimension** `𝟙 ⟶ V ⊗ W ⟶ W ⊗ V ⟶ 𝟙` of `V`, so it is the identity when the dimension of `V` is
the identity. When it is, `(X, Y ⊗ W)` is an exact
pairing (`TauCeti.TwistedPairing.untwist`), and `Y ⊗ W` is a right dual of `X`; any other right
dual of `X` is then canonically isomorphic to it (`CategoryTheory.rightDualIso`).

For complexes of modules a line of even degree has dimension one, while a line of odd degree has
dimension `-1`. Orientation lines of Fredholm operators are paired in this way into the complex
orientation line `V` of a tangent space of a symplectic manifold, a line of even degree, and the
untwisted pairing identifies the second factor, tensored with the dual of `V`, with the dual of
the first.

## Main definitions

* `TauCeti.TwistedPairing.untwist`: the exact pairing of `X` and `Y ⊗ W` obtained from a pairing
  of `X` and `Y` twisted by `V` and a right dual `W` of `V` of dimension one.

## Main results

* `TauCeti.TwistedPairing.untwist_coevaluation` and `TauCeti.TwistedPairing.untwist_evaluation`:
  the coevaluation and evaluation of the untwisted pairing.
* `TauCeti.TwistedPairing.untwist_evaluation_eq`: the evaluation interchanges `W` and `X` and then
  `V` and `W` instead.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Sections 2.10 and 4.7, on exact pairings, the zigzag identities and
  dimensions in symmetric categories.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TauCeti

namespace TwistedPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {X Y V : C} (P : TwistedPairing X Y V) (W : C) [ExactPairing V W]

/-- The evaluation of the untwisted pairing, interchanging `Y` and `W` first, may instead
interchange `W` and `X`, evaluate `P`, and interchange `V` and `W`. -/
private theorem untwist_evaluation_aux :
    (β_ Y W).hom ▷ X ≫ (α_ W Y X).hom ≫ W ◁ P.evaluation ≫ ε_ V W =
      (α_ Y W X).hom ≫ Y ◁ (β_ W X).hom ≫ (α_ Y X W).inv ≫ P.evaluation ▷ W ≫ (β_ V W).hom ≫
        ε_ V W := by
  -- Slide the interchange of `V` and `W` before `P`, where it is the interchange of `Y ⊗ X` and
  -- `W`; its crossing of `X` and `W` cancels the first crossing by symmetry.
  rw [braiding_naturality_left_assoc, braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id_assoc]

/-- Expanding `V ⊗ W` next to `Y` and then interchanging `Y` and `V` is expanding it on the other
side of `Y` and interchanging `Y` and `W`. -/
private theorem whiskerLeft_coevaluation_comp_braiding_whiskerRight :
    Y ◁ η_ V W ≫ (α_ Y V W).inv ≫ (β_ Y V).hom ▷ W =
      (β_ Y (𝟙_ C)).hom ≫ η_ V W ▷ Y ≫ (α_ V W Y).hom ≫ V ◁ (β_ W Y).hom ≫
        (α_ V Y W).inv := by
  have h := braiding_naturality_right Y (η_ V W)
  rw [braiding_tensor_right_hom] at h
  rw [← Category.assoc (β_ Y (𝟙_ C)).hom, ← h]
  simp [← MonoidalCategory.whiskerLeft_comp_assoc]

/-- The zigzag through `Y ⊗ W` of the untwisted pairing. It holds for every `V`. -/
private theorem untwist_coevaluation_evaluation_aux :
    (Y ⊗ W) ◁ (η_ V W ≫ P.coevaluation ▷ W ≫ (α_ X Y W).hom) ≫ (α_ (Y ⊗ W) X (Y ⊗ W)).inv ≫
        ((β_ Y W).hom ▷ X ≫ (α_ W Y X).hom ≫ W ◁ P.evaluation ≫ ε_ V W) ▷ (Y ⊗ W) =
      (ρ_ (Y ⊗ W)).hom ≫ (λ_ (Y ⊗ W)).inv := by
  -- Interchange `Y` and `W` first; the twisted zigzag of `P` through `Y` then moves `V` past `Y`,
  -- the zigzag of `(V, W)` through `W` closes, and the two interchanges of `Y` and `W` cancel.
  calc
    _ = ((Y ⊗ W) ◁ (η_ V W ≫ P.coevaluation ▷ W) ≫ (β_ Y W).hom ▷ ((X ⊗ Y) ⊗ W)) ⊗≫
          W ◁ P.evaluation ▷ (Y ⊗ W) ⊗≫ ε_ V W ▷ (Y ⊗ W) := by
      monoidal
    _ = 𝟙 _ ⊗≫ (β_ Y W).hom ⊗≫ W ◁ (Y ◁ η_ V W ≫ (α_ Y V W).inv ≫
          (Y ◁ P.coevaluation ≫ (α_ Y X Y).inv ≫ P.evaluation ▷ Y) ▷ W) ⊗≫
            ε_ V W ▷ (Y ⊗ W) := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (β_ Y W).hom ⊗≫ W ◁ (β_ Y (𝟙_ C)).hom ⊗≫ W ◁ η_ V W ▷ Y ⊗≫ ((W ⊗ V) ◁ (β_ W Y).hom ≫
          ε_ V W ▷ (Y ⊗ W)) ⊗≫ 𝟙 _ := by
      rw [P.coevaluation_evaluation, whiskerLeft_coevaluation_comp_braiding_whiskerRight]
      monoidal
    _ = 𝟙 _ ⊗≫ (β_ Y W).hom ⊗≫ W ◁ (β_ Y (𝟙_ C)).hom ⊗≫ (W ◁ η_ V W ⊗≫ ε_ V W ▷ W) ▷ Y ⊗≫
          (β_ W Y).hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ ((β_ Y W).hom ≫ (β_ W Y).hom) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.coevaluation_evaluation'', braiding_tensorUnit_right]
      monoidal
    _ = _ := by
      rw [SymmetricCategory.symmetry]
      monoidal

/-- The zigzag through `X` of the untwisted pairing: the line of `V` closes into a loop, so it is
the identity when `V` has dimension one. -/
private theorem untwist_evaluation_coevaluation_aux
    (hV : η_ V W ≫ (β_ V W).hom ≫ ε_ V W = 𝟙 (𝟙_ C)) :
    (η_ V W ≫ P.coevaluation ▷ W ≫ (α_ X Y W).hom) ▷ X ≫ (α_ X (Y ⊗ W) X).hom ≫
        X ◁ ((β_ Y W).hom ▷ X ≫ (α_ W Y X).hom ≫ W ◁ P.evaluation ≫ ε_ V W) =
      (λ_ X).hom ≫ (ρ_ X).inv := by
  -- Interchange `W` and `X` first; the twisted zigzag of `P` through `X` then moves `V` past `X`,
  -- and the loop of `V` and `W` around `X` is the dimension of `V`.
  rw [untwist_evaluation_aux]
  calc
    _ = 𝟙 _ ⊗≫ η_ V W ▷ X ⊗≫ (P.coevaluation ▷ (W ⊗ X) ≫ (X ⊗ Y) ◁ (β_ W X).hom) ⊗≫
          X ◁ P.evaluation ▷ W ⊗≫ X ◁ (β_ V W).hom ⊗≫ X ◁ ε_ V W ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ V W ▷ X ⊗≫ V ◁ (β_ W X).hom ⊗≫
          (P.coevaluation ▷ X ≫ (α_ X Y X).hom ≫ X ◁ P.evaluation) ▷ W ⊗≫
            X ◁ (β_ V W).hom ⊗≫ X ◁ ε_ V W ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ V W ▷ X ≫ (β_ (V ⊗ W) X).hom) ⊗≫ X ◁ (β_ V W).hom ⊗≫ X ◁ ε_ V W ⊗≫
          𝟙 _ := by
      rw [P.evaluation_coevaluation, braiding_tensor_left_hom]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ V W ≫ (β_ V W).hom ≫ ε_ V W) ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_left, braiding_tensorUnit_left]
      monoidal
    _ = _ := by
      rw [hV]
      monoidal

/-- **Untwisting a pairing.** A pairing `P` of `X` and `Y` twisted by `V`, and a right dual `W` of
`V` whose dimension `𝟙 ⟶ V ⊗ W ⟶ W ⊗ V ⟶ 𝟙` is the identity, give an exact pairing of `X` and
`Y ⊗ W`. Its coevaluation is `𝟙 ⟶ V ⊗ W ⟶ (X ⊗ Y) ⊗ W ≅ X ⊗ (Y ⊗ W)`, and its evaluation
interchanges `Y` and `W`, evaluates `P` and then evaluates `W ⊗ V`. -/
@[instance_reducible]
def untwist (hV : η_ V W ≫ (β_ V W).hom ≫ ε_ V W = 𝟙 (𝟙_ C)) : ExactPairing X (Y ⊗ W) where
  coevaluation' := η_ V W ≫ P.coevaluation ▷ W ≫ (α_ X Y W).hom
  evaluation' := (β_ Y W).hom ▷ X ≫ (α_ W Y X).hom ≫ W ◁ P.evaluation ≫ ε_ V W
  coevaluation_evaluation' := P.untwist_coevaluation_evaluation_aux W
  evaluation_coevaluation' := P.untwist_evaluation_coevaluation_aux W hV

variable (hV : η_ V W ≫ (β_ V W).hom ≫ ε_ V W = 𝟙 (𝟙_ C))

/-- The coevaluation of the untwisted pairing expands `V ⊗ W` and then `V` into `X ⊗ Y`. -/
theorem untwist_coevaluation :
    @ExactPairing.coevaluation _ _ _ X (Y ⊗ W) (P.untwist W hV) =
      η_ V W ≫ P.coevaluation ▷ W ≫ (α_ X Y W).hom :=
  (rfl)

/-- The evaluation of the untwisted pairing interchanges `Y` and `W`, evaluates `P` and then
evaluates `W ⊗ V`. -/
theorem untwist_evaluation :
    @ExactPairing.evaluation _ _ _ X (Y ⊗ W) (P.untwist W hV) =
      (β_ Y W).hom ▷ X ≫ (α_ W Y X).hom ≫ W ◁ P.evaluation ≫ ε_ V W :=
  (rfl)

/-- The evaluation of the untwisted pairing may instead interchange `W` and `X`, evaluate `P`, and
interchange `V` and `W` before evaluating `W ⊗ V`. -/
theorem untwist_evaluation_eq :
    @ExactPairing.evaluation _ _ _ X (Y ⊗ W) (P.untwist W hV) =
      (α_ Y W X).hom ≫ Y ◁ (β_ W X).hom ≫ (α_ Y X W).inv ≫ P.evaluation ▷ W ≫ (β_ V W).hom ≫
        ε_ V W :=
  P.untwist_evaluation_aux W

end TwistedPairing

end TauCeti
