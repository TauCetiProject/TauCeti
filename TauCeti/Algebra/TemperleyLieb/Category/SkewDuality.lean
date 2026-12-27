/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.ParityTwist
public import TauCeti.Algebra.TemperleyLieb.Category.Rigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.AssociatorTwist

/-!
# The self-duality of the parity twist of the Temperley–Lieb category

In the twist `TauCeti.TLCat.parityTwist R δ` of the associator of the Temperley–Lieb category by the
sign `(-1) ^ (a * b * c)`, the cup and the cap on one strand satisfy the triangle identities only up
to the sign `-1`. The cup and the negative of the cap satisfy them, and the value of the circle is
then `-δ`. In general `of n` is dual to itself with the nested cups and `(-1) ^ n` times the nested
caps. So the twist is a rigid category, over every commutative ring `R`: here `2` need not be
invertible, as it must be for `TauCeti.AssociatorTwist.ofInvolutionRigidCategory`.

## Main declarations

* `TauCeti.TLCat.parityTwistExactPairing`: the self-duality of each object of the twist.
* `TauCeti.TLCat.parityTwistRigidCategory`: the twist is rigid.
* `TauCeti.TLCat.parityTwist_coevaluation_comp_evaluation_one`: the circle is `-δ`.
* `TauCeti.TLCat.parityTwist_cup_whiskerRight_comp_whiskerLeft_cap`: the sign in the triangle
  identity for the cup and the cap.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R}

private theorem neg_one_pow_units_smul (n : ℕ) {V W : TLCat R δ} (f : V ⟶ W) :
    ((-1) ^ n : ℤˣ) • f = ((-1) ^ n : R) • f := by
  rcases Nat.even_or_odd n with h | h <;> simp [h.neg_one_pow]

private theorem parityTwist_app_self (X : TLCat R δ) :
    ((parityTwist R δ).app X X X).hom = (((-1) ^ X.as : Rˣ) : R) • 𝟙 _ := by
  have h : Even (X.as * X.as * X.as) ↔ Even X.as := by simp [Nat.even_mul]
  rw [parityTwist_app_hom, neg_one_pow_units_smul, neg_one_pow_congr h, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one]

/-- **Each object of the parity twist is dual to itself**, with the coevaluation of `TLCat R δ` and
with `(-1) ^ n` times its evaluation on `of n`. -/
instance parityTwistExactPairing (X : TLCat R δ) :
    ExactPairing ((parityTwist R δ).toTwisted.obj X) ((parityTwist R δ).toTwisted.obj X) :=
  (parityTwist R δ).exactPairingOfSmul X X (u := ((-1) ^ X.as : Rˣ))
    (by exact parityTwist_app_self X) (by rw [parityTwist_app_self, ← inv_pow, inv_neg, inv_one])

-- The lemmas on the coevaluation and the evaluation are not `@[simp]`, since `simp` rewrites the
-- objects `toTwisted.obj X` in them first.

/-- The coevaluation of an object of the twist is that of `TLCat R δ`. -/
theorem parityTwist_coevaluation (X : TLCat R δ) :
    η_ ((parityTwist R δ).toTwisted.obj X) ((parityTwist R δ).toTwisted.obj X) = η_ X X :=
  AssociatorTwist.exactPairingOfSmul_coevaluation (u := ((-1) ^ X.as : Rˣ)) _ X X _ _

/-- The evaluation of `of n` in the twist is `(-1) ^ n` times that of `TLCat R δ`. -/
theorem parityTwist_evaluation (X : TLCat R δ) :
    ε_ ((parityTwist R δ).toTwisted.obj X) ((parityTwist R δ).toTwisted.obj X) =
      ((-1) ^ X.as : R) • ε_ X X := by
  refine (AssociatorTwist.exactPairingOfSmul_evaluation (u := ((-1) ^ X.as : Rˣ))
    _ X X _ _).trans ?_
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
  have h : cup ≫ (-cap : (of 2 : TLCat R δ) ⟶ of 0) = (-δ) • 𝟙 (of 0) := by
    rw [Preadditive.comp_neg, cup_comp_cap, neg_smul]
  exact h

/-- **The cup and the cap of `TLCat R δ` are not a self-duality in the twist**: the composite of the
first triangle identity, with the associator of the twist, has the sign `-1`. -/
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
  rightDual X := { rightDual := X, exact := parityTwistExactPairing (R := R) (δ := δ) X }
  leftDual X := { leftDual := X, exact := parityTwistExactPairing (R := R) (δ := δ) X }

/-- Each object of the twist is its own right dual. -/
theorem parityTwist_rightDual (X : (parityTwist R δ).Twisted) : Xᘁ = X := (rfl)

/-- Each object of the twist is its own left dual. -/
theorem parityTwist_leftDual (X : (parityTwist R δ).Twisted) :
    (ᘁX : (parityTwist R δ).Twisted) = X := (rfl)

end TauCeti.TLCat
