/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.ParityTwist
public import TauCeti.Algebra.TemperleyLieb.Category.Rigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.AssociatorTwist
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# The self-duality of the parity twist of the Temperley–Lieb category

In the twist `TauCeti.TLCat.parityTwist R δ` of the associator of the Temperley–Lieb category by the
sign `(-1) ^ (a * b * c)`, the composites of the triangle identities for the cup and the cap on one
strand are `-1` times the identity, up to unitors. The cup and the negative of the cap satisfy the
triangle identities, and the value of the circle is then `-δ`. If `2 = 0` in `R`, then the signs are
trivial and the cup and the cap themselves are a self-duality of the twist. In general `of n` is
dual to itself with the nested cups and `(-1) ^ n` times the nested caps. So the twist is a rigid
category, over every commutative ring `R`: here `2` need not be invertible, as it must be for
`TauCeti.AssociatorTwist.ofInvolutionRigidCategory`.

In the Temperley–Lieb category itself the cup and the negative of the cap also have the circle `-δ`,
but the composites of their triangle identities are `-1` times the identity.

## Main declarations

* `TauCeti.TLCat.parityTwistExactPairing`: the self-duality of each object of the twist.
* `TauCeti.TLCat.parityTwistRigidCategory`: the twist is rigid.
* `TauCeti.TLCat.parityTwist_evaluation_rightDual`, `TauCeti.TLCat.parityTwist_evaluation_leftDual`:
  the evaluations of the rigid structure.
* `TauCeti.TLCat.parityTwist_coevaluation_comp_evaluation_one`: the circle is `-δ`.
* `TauCeti.TLCat.parityTwist_cup_whiskerRight_comp_whiskerLeft_cap`,
  `TauCeti.TLCat.parityTwist_whiskerLeft_cup_comp_cap_whiskerRight`: the sign in the triangle
  identities of the twist for the cup and the cap.
* `TauCeti.TLCat.cup_comp_neg_cap`, `TauCeti.TLCat.cup_whiskerRight_comp_whiskerLeft_neg_cap`,
  `TauCeti.TLCat.whiskerLeft_cup_comp_neg_cap_whiskerRight`: the circle and the triangle identities
  for the cup and the negative of the cap without the twist.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R}

/-! ### The cup and the negative of the cap without the twist -/

/-- The circle of the cup and the negative of the cap is `-δ`. -/
theorem cup_comp_neg_cap : cup ≫ (-cap : (of 2 : TLCat R δ) ⟶ of 0) = (-δ) • 𝟙 (of 0) := by
  rw [Preadditive.comp_neg, cup_comp_cap, neg_smul]

/-- In `TLCat R δ` the composite of the triangle identity for the cup and the negative of the cap is
the negative of the identity. -/
theorem cup_whiskerRight_comp_whiskerLeft_neg_cap :
    cup ▷ (of 1 : TLCat R δ) ≫ of 1 ◁ (-cap) = -𝟙 (of 1) := by
  rw [CategoryTheory.whiskerLeft_neg, Preadditive.comp_neg, cup_whiskerRight_comp_whiskerLeft_cap]

/-- In `TLCat R δ` the composite of the other triangle identity for the cup and the negative of the
cap is the negative of the identity. -/
theorem whiskerLeft_cup_comp_neg_cap_whiskerRight :
    (of 1 : TLCat R δ) ◁ cup ≫ (-cap) ▷ of 1 = -𝟙 (of 1) := by
  rw [CategoryTheory.neg_whiskerRight, Preadditive.comp_neg, whiskerLeft_cup_comp_cap_whiskerRight]

/-! ### The self-duality of the twist -/

/-- **Each object of the parity twist is dual to itself**, with the coevaluation of `TLCat R δ` and
with `(-1) ^ n` times its evaluation on `of n`. -/
instance parityTwistExactPairing (T : (parityTwist R δ).Twisted) : ExactPairing T T :=
  (parityTwist R δ).exactPairingOfSmul ((parityTwist R δ).ofTwisted.obj T)
    ((parityTwist R δ).ofTwisted.obj T)
    (u := ((-1) ^ ((parityTwist R δ).ofTwisted.obj T).as : Rˣ))
    (by exact parityTwist_app_self ((parityTwist R δ).ofTwisted.obj T))

/-- The coevaluation of an object of the twist is that of `TLCat R δ`. -/
@[simp]
theorem parityTwist_coevaluation (T : (parityTwist R δ).Twisted) :
    η_ T T = η_ ((parityTwist R δ).ofTwisted.obj T) ((parityTwist R δ).ofTwisted.obj T) :=
  -- `toTwisted.obj (ofTwisted.obj T)` is `T`, by definition; also in the next lemma.
  AssociatorTwist.exactPairingOfSmul_coevaluation (parityTwist R δ)
    ((parityTwist R δ).ofTwisted.obj T) ((parityTwist R δ).ofTwisted.obj T)
    (parityTwist_app_self ((parityTwist R δ).ofTwisted.obj T))

/-- The evaluation of `of n` in the twist is `(-1) ^ n` times that of `TLCat R δ`. -/
@[simp]
theorem parityTwist_evaluation (T : (parityTwist R δ).Twisted) :
    ε_ T T = ((-1) ^ ((parityTwist R δ).ofTwisted.obj T).as : R) •
      ε_ ((parityTwist R δ).ofTwisted.obj T) ((parityTwist R δ).ofTwisted.obj T) := by
  refine (AssociatorTwist.exactPairingOfSmul_evaluation (parityTwist R δ)
    ((parityTwist R δ).ofTwisted.obj T) ((parityTwist R δ).ofTwisted.obj T)
    (parityTwist_app_self ((parityTwist R δ).ofTwisted.obj T))).trans ?_
  rw [← inv_pow, inv_neg, inv_one, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- The coevaluation of the generating object of the twist is the cup. -/
theorem parityTwist_coevaluation_one :
    η_ ((parityTwist R δ).toTwisted.obj (of 1)) ((parityTwist R δ).toTwisted.obj (of 1)) = cup :=
  (parityTwist_coevaluation _).trans coevaluation_one

/-- The evaluation of the generating object of the twist is the negative of the cap. -/
theorem parityTwist_evaluation_one :
    ε_ ((parityTwist R δ).toTwisted.obj (of 1)) ((parityTwist R δ).toTwisted.obj (of 1)) =
      (-cap : (of 2 : TLCat R δ) ⟶ of 0) := by
  have h : ((-1) ^ 1 : R) • (cap : (of 2 : TLCat R δ) ⟶ of 0) = -cap := by
    rw [pow_one, neg_one_smul]
  -- `(of 1).as` is `1`, by definition.
  exact (parityTwist_evaluation _).trans ((congrArg _ evaluation_one).trans h)

/-- **The circle of the self-duality of the generating object of the twist is `-δ`.** -/
theorem parityTwist_coevaluation_comp_evaluation_one :
    η_ ((parityTwist R δ).toTwisted.obj (of 1)) ((parityTwist R δ).toTwisted.obj (of 1)) ≫
        ε_ ((parityTwist R δ).toTwisted.obj (of 1)) ((parityTwist R δ).toTwisted.obj (of 1)) =
      (-δ) • 𝟙 (𝟙_ (parityTwist R δ).Twisted) := by
  rw [parityTwist_coevaluation_one, parityTwist_evaluation_one]
  -- The unit object of the twist is `of 0`, by definition.
  exact cup_comp_neg_cap

/-- **The triangle identity for the cup and the cap of `TLCat R δ` holds in the twist up to the sign
`-1`**: this is the composite with the associator of the twist. If `2 = 0` in `R`, then the sign is
trivial, and the cup and the cap remain a self-duality in the twist. -/
theorem parityTwist_cup_whiskerRight_comp_whiskerLeft_cap :
    (cup : (of 0 : TLCat R δ) ⟶ of 2) ▷ of 1 ≫
        ((α_ (of 1) (of 1) (of 1)).hom ≫ ((parityTwist R δ).app (of 1) (of 1) (of 1)).hom) ≫
          of 1 ◁ (cap : (of 2 : TLCat R δ) ⟶ of 0) =
      -((λ_ (of 1)).hom ≫ (ρ_ (of 1)).inv) := by
  have h := (parityTwist R δ).coevaluation_whiskerRight_comp_whiskerLeft_evaluation_of_app_hom
    (of 1) (of 1) (u := (-1 : R)) (by simp)
  rwa [coevaluation_one, evaluation_one, neg_one_smul] at h

/-- The composite of the second triangle identity for the cup and the cap of `TLCat R δ`, with the
inverse of the associator of the twist, also has the sign `-1`. -/
theorem parityTwist_whiskerLeft_cup_comp_cap_whiskerRight :
    of 1 ◁ (cup : (of 0 : TLCat R δ) ⟶ of 2) ≫
        (((parityTwist R δ).app (of 1) (of 1) (of 1)).inv ≫ (α_ (of 1) (of 1) (of 1)).inv) ≫
          (cap : (of 2 : TLCat R δ) ⟶ of 0) ▷ of 1 =
      -((ρ_ (of 1)).hom ≫ (λ_ (of 1)).inv) := by
  have h := (parityTwist R δ).whiskerLeft_coevaluation_comp_evaluation_whiskerRight_of_app_inv
    (of 1) (of 1) (u := (-1 : R)) (by simp)
  rwa [coevaluation_one, evaluation_one, neg_one_smul] at h

/-- **The parity twist of the Temperley–Lieb category is rigid**, and each object is its own
dual. -/
instance parityTwistRigidCategory : RigidCategory (parityTwist R δ).Twisted where
  rightDual X := { rightDual := X, exact := parityTwistExactPairing X }
  leftDual X := { leftDual := X, exact := parityTwistExactPairing X }

/-- Each object of the twist is its own right dual. -/
@[simp]
theorem parityTwist_rightDual (X : (parityTwist R δ).Twisted) : Xᘁ = X := (rfl)

/-- Each object of the twist is its own left dual. -/
@[simp]
theorem parityTwist_leftDual (X : (parityTwist R δ).Twisted) :
    (ᘁX : (parityTwist R δ).Twisted) = X := (rfl)

/-- The coevaluation of an object of the twist and its right dual is that of `TLCat R δ`. -/
@[simp]
theorem parityTwist_coevaluation_rightDual (T : (parityTwist R δ).Twisted) :
    η_ T Tᘁ = η_ ((parityTwist R δ).ofTwisted.obj T) ((parityTwist R δ).ofTwisted.obj T) :=
  parityTwist_coevaluation T

/-- The evaluation of an object of the twist and its right dual is `(-1) ^ n` times that of
`TLCat R δ`, for the object `of n`. -/
@[simp]
theorem parityTwist_evaluation_rightDual (T : (parityTwist R δ).Twisted) :
    ε_ T Tᘁ = ((-1) ^ ((parityTwist R δ).ofTwisted.obj T).as : R) •
      ε_ ((parityTwist R δ).ofTwisted.obj T) ((parityTwist R δ).ofTwisted.obj T) :=
  parityTwist_evaluation T

/-- The coevaluation of the left dual of an object of the twist and the object is that of
`TLCat R δ`. -/
@[simp]
theorem parityTwist_coevaluation_leftDual (T : (parityTwist R δ).Twisted) :
    η_ (ᘁT) T = η_ ((parityTwist R δ).ofTwisted.obj T) ((parityTwist R δ).ofTwisted.obj T) :=
  parityTwist_coevaluation T

/-- The evaluation of the left dual of an object of the twist and the object is `(-1) ^ n`
times that of `TLCat R δ`, for the object `of n`. -/
@[simp]
theorem parityTwist_evaluation_leftDual (T : (parityTwist R δ).Twisted) :
    ε_ (ᘁT) T = ((-1) ^ ((parityTwist R δ).ofTwisted.obj T).as : R) •
      ε_ ((parityTwist R δ).ofTwisted.obj T) ((parityTwist R δ).ofTwisted.obj T) :=
  parityTwist_evaluation T

end TauCeti.TLCat
