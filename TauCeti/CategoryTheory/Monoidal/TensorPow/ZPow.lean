/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# Integer tensor powers of an object with a right dual

For an object `X` with a right dual `Xᘁ` and an integer `m`, the tensor power `X^m` is
`tensorPow X m` for `m ≥ 0` and `tensorPow Xᘁ (-m)` for `m < 0`. This file defines these powers,
their functoriality for isomorphisms, and the coherence isomorphism `X^m ⊗ X^n ≅ X^n ⊗ X^m` for
exponents `m` and `n` which do not have opposite signs. For exponents of opposite signs there is no
such isomorphism in general.

The integer tensor powers `TauCeti.tensorZPow` of a module of rank one, in
`TauCeti/LinearAlgebra/TensorPower/ZPow/Basic.lean`, are a different construction.

## Main declarations

* `TauCeti.tensorPowInt`: the integer tensor powers;
* `TauCeti.tensorPowIntMapIso`: the integer tensor powers of an isomorphism;
* `TauCeti.tensorPowIntAddCommIso`: re-bracketing `X^m ⊗ X^n` as `X^n ⊗ X^m` if `0 ≤ m * n`.

## References

* S.-H. Ng, P. Schauenburg, *Congruence subgroups and generalized Frobenius–Schur indicators*,
  Comm. Math. Phys. **300** (2010), 1–46, [arXiv:0806.2493](https://arxiv.org/abs/0806.2493), §2
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Defs

variable (X : C) [HasRightDual X]

-- As for `tensorPow`, the powers with a given exponent compute, so that `tensorPow` and its
-- isomorphisms can be used for the powers with exponents `n` and `-(n + 1)`.
/-- The integer tensor powers of an object with a right dual: `tensorPow X m` for `m ≥ 0`, and
`tensorPow Xᘁ (-m)` for `m < 0`. -/
@[expose, reducible]
def tensorPowInt : ℤ → C
  | (n : ℕ) => tensorPow X n
  | Int.negSucc n => tensorPow Xᘁ (n + 1)

/-- An integer tensor power with a natural exponent is a tensor power. -/
theorem tensorPowInt_natCast (n : ℕ) : tensorPowInt X n = tensorPow X n := (rfl)

/-- An integer tensor power with exponent `-(n + 1)` is a tensor power of the right dual. -/
theorem tensorPowInt_negSucc (n : ℕ) :
    tensorPowInt X (Int.negSucc n) = tensorPow Xᘁ (n + 1) := (rfl)

/-- The integer tensor power with exponent zero is the unit. -/
theorem tensorPowInt_zero : tensorPowInt X 0 = 𝟙_ C := (rfl)

/-- An integer tensor power with exponent `-n` is a tensor power of the right dual. -/
theorem tensorPowInt_neg_natCast (n : ℕ) : tensorPowInt X (-n) = tensorPow Xᘁ n := by
  cases n <;> rfl

/-- The isomorphism `X^m ⊗ X^n ≅ X^n ⊗ X^m` between the two bracketings of the power with exponent
`m + n`, for exponents which do not have opposite signs. -/
def tensorPowIntAddCommIso : (m n : ℤ) → 0 ≤ m * n →
    (tensorPowInt X m ⊗ tensorPowInt X n ≅ tensorPowInt X n ⊗ tensorPowInt X m)
  | (m : ℕ), (n : ℕ), _ => tensorPowAddCommIso X m n
  | Int.negSucc m, Int.negSucc n, _ => tensorPowAddCommIso Xᘁ (m + 1) (n + 1)
  | (0 : ℕ), Int.negSucc n, _ => λ_ (tensorPow Xᘁ (n + 1)) ≪≫ (ρ_ (tensorPow Xᘁ (n + 1))).symm
  | Int.negSucc m, (0 : ℕ), _ => ρ_ (tensorPow Xᘁ (m + 1)) ≪≫ (λ_ (tensorPow Xᘁ (m + 1))).symm
  | (m + 1 : ℕ), Int.negSucc n, h => (Int.not_le.2 (Int.mul_neg_of_pos_of_neg (by omega)
      (Int.negSucc_lt_zero n)) h).elim
  | Int.negSucc m, (n + 1 : ℕ), h => (Int.not_le.2 (Int.mul_neg_of_neg_of_pos
      (Int.negSucc_lt_zero m) (by omega)) h).elim

/-- For natural exponents, `tensorPowIntAddCommIso` is `tensorPowAddCommIso`. -/
@[simp]
theorem tensorPowIntAddCommIso_natCast_natCast (m n : ℕ) (h : (0 : ℤ) ≤ m * n) :
    tensorPowIntAddCommIso X m n h = tensorPowAddCommIso X m n := by
  cases m <;> cases n <;> rfl

/-- For negative exponents, `tensorPowIntAddCommIso` is `tensorPowAddCommIso` for the dual. -/
@[simp]
theorem tensorPowIntAddCommIso_negSucc_negSucc (m n : ℕ) (h : 0 ≤ Int.negSucc m * Int.negSucc n) :
    tensorPowIntAddCommIso X (Int.negSucc m) (Int.negSucc n) h =
      tensorPowAddCommIso Xᘁ (m + 1) (n + 1) := (rfl)

/-- With first exponent zero, `tensorPowIntAddCommIso` consists of unitors. -/
theorem tensorPowIntAddCommIso_zero_left_hom (n : ℤ) (h : 0 ≤ 0 * n) :
    (tensorPowIntAddCommIso X 0 n h).hom =
      (λ_ (tensorPowInt X n)).hom ≫ (ρ_ (tensorPowInt X n)).inv := by
  -- The exponent `0 : ℤ` reduces to the cast of `0 : ℕ`, so the cases of the definition apply.
  match n with
  | (n : ℕ) => exact tensorPowAddCommIso_zero_left_hom X n
  | Int.negSucc n => rfl

/-- With second exponent zero, `tensorPowIntAddCommIso` consists of unitors. -/
theorem tensorPowIntAddCommIso_zero_right_hom (m : ℤ) (h : 0 ≤ m * 0) :
    (tensorPowIntAddCommIso X m 0 h).hom =
      (ρ_ (tensorPowInt X m)).hom ≫ (λ_ (tensorPowInt X m)).inv := by
  -- The exponent `0 : ℤ` reduces to the cast of `0 : ℕ`, so the cases of the definition apply.
  match m with
  | (m : ℕ) => exact tensorPowAddCommIso_zero_right_hom X m
  | Int.negSucc m => rfl

end Defs

section Map

variable {X Y Z : C} [HasRightDual X] [HasRightDual Y] [HasRightDual Z]

/-- The integer tensor powers of an isomorphism. For a negative exponent they are the tensor powers
of the inverse of its dual. -/
def tensorPowIntMapIso (e : X ≅ Y) : (n : ℤ) → tensorPowInt X n ≅ tensorPowInt Y n
  | (n : ℕ) => tensorPowMapIso e n
  | Int.negSucc n => tensorPowMapIso e.rightAdjointMate.symm (n + 1)

/-- For a natural exponent, `tensorPowIntMapIso` is `tensorPowMapIso`. -/
@[simp]
theorem tensorPowIntMapIso_natCast (e : X ≅ Y) (n : ℕ) :
    tensorPowIntMapIso e n = tensorPowMapIso e n := (rfl)

/-- For a negative exponent, `tensorPowIntMapIso` is `tensorPowMapIso` for the inverse of the dual
isomorphism. -/
@[simp]
theorem tensorPowIntMapIso_negSucc (e : X ≅ Y) (n : ℕ) :
    tensorPowIntMapIso e (Int.negSucc n) = tensorPowMapIso e.rightAdjointMate.symm (n + 1) := (rfl)

/-- The integer tensor powers of an identity isomorphism are identity isomorphisms. -/
@[simp]
theorem tensorPowIntMapIso_refl (X : C) [HasRightDual X] (n : ℤ) :
    tensorPowIntMapIso (Iso.refl X) n = Iso.refl (tensorPowInt X n) := by
  cases n <;> ext <;> simp

/-- The integer tensor powers of a composite are the composites of the integer tensor powers. -/
@[simp]
theorem tensorPowIntMapIso_trans (e : X ≅ Y) (e' : Y ≅ Z) (n : ℤ) :
    tensorPowIntMapIso (e ≪≫ e') n = tensorPowIntMapIso e n ≪≫ tensorPowIntMapIso e' n := by
  cases n <;> ext <;> simp [comp_rightAdjointMate]

end Map

end TauCeti
