/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Twist
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Pairing
public import TauCeti.CategoryTheory.Monoidal.Rigid.AssociatorTwist

/-!
# The self-duality of the standard representation of `SL₂` in the twist by `-1`

Let `R` be a commutative ring in which `2` is invertible, and let `V` be the standard representation
of `SL₂` over `R`. In the twist of the representations by the central element `-1`
(`TauCeti.SpecialLinear.centralTwist`), `V` is self-dual with the coevaluation of
`TauCeti.SpecialLinear.standardPairing` and the negative of its evaluation. The closed circle, which
is `-2` without the twist, is `2`.

## Main declarations

* `TauCeti.SpecialLinear.twistedStandardPairing`: the self-duality of `V` in the twist.
* `TauCeti.SpecialLinear.twistedStandardPairing_coevaluation`,
  `TauCeti.SpecialLinear.twistedStandardPairing_evaluation`: its coevaluation and evaluation.
* `TauCeti.SpecialLinear.twistedStandardPairing_circle`: its closed circle is `2`.

## References

* P. Tingley, *A minus sign that used to annoy me but now I know why it is there*,
  [arXiv:1002.0555](https://arxiv.org/abs/1002.0555), for the sign of the circle.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.SpecialLinear

open AssociatorTwist

universe u

variable (R : Type u) [CommRing R] [Invertible (2 : R)]

attribute [local instance] standardComodule standardPairing

/-- The standard representation of `SL₂`. -/
local notation "V₂" => FGComoduleCat.of (R := R) (C := coordinateHopfAlgebra R 2) (Fin 2 → R)

/-- The standard representation of `SL₂` in the twist. -/
local notation "V₂ᶻ" => Functor.obj (toTwisted (centralTwist R)) V₂

/-- **The self-duality of the standard representation in the twist**: the coevaluation of
`standardPairing` and the negative of its evaluation.

Marked `@[expose]` so that the results on `AssociatorTwist.ofInvolutionExactPairing`, such as its
Kauffman crossing and its image under a functor, apply to it in other modules. -/
@[expose, implicit_reducible]
noncomputable def twistedStandardPairing : ExactPairing V₂ᶻ V₂ᶻ :=
  ofInvolutionExactPairing R (centralInvolution_hom_comp_hom R) V₂ V₂

attribute [local instance] twistedStandardPairing

/-- The coevaluation in the twist is that of `standardPairing`. -/
theorem twistedStandardPairing_coevaluation : η_ V₂ᶻ V₂ᶻ = η_ V₂ V₂ :=
  ofInvolutionExactPairing_coevaluation R (centralInvolution_hom_comp_hom R) V₂ V₂

-- The priority is higher than that of `AssociatorTwist.ofInvolutionExactPairing_evaluation`, which
-- applies too and gives the evaluation multiplied by `-1` on the odd parts. Without `no_index`,
-- `simp` does not find this lemma: its index looks into the objects and the category.
/-- The evaluation in the twist is the negative of that of `standardPairing`. -/
@[simp high + 1]
theorem twistedStandardPairing_evaluation :
    @ExactPairing.evaluation (no_index _) _ _ (no_index V₂ᶻ) (no_index V₂ᶻ) _ =
      (-ε_ V₂ V₂ : V₂ ⊗ V₂ ⟶ 𝟙_ _) :=
  ofInvolutionExactPairing_evaluation_of_odd R (centralInvolution_hom_comp_hom R) V₂ V₂
    (centralInvolution_hom_app_standard_eq_neg_id R)

/-- The closed circle of the standard representation in the twist is `2`. -/
theorem twistedStandardPairing_circle :
    η_ V₂ᶻ V₂ᶻ ≫ ε_ V₂ᶻ V₂ᶻ = (2 : R) • 𝟙 (𝟙_ (centralTwist R).Twisted) := by
  have h : η_ V₂ V₂ ≫ (-ε_ V₂ V₂) =
      (2 : R) • 𝟙 (𝟙_ (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))) := by
    rw [Preadditive.comp_neg, standardPairing_circle, neg_smul, neg_neg]
  rw [twistedStandardPairing_coevaluation, twistedStandardPairing_evaluation]
  -- The composition, the unit and the linear structure of the twist are those of the category of
  -- representations.
  exact h

end TauCeti.SpecialLinear
