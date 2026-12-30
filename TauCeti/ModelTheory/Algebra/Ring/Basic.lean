/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Algebra.Ring.Basic

/-!
# Unary numeral terms in the language of rings

This file defines unary integer numeral terms in `FirstOrder.Language.ring` and proves their
realization equations in compatible rings (`FirstOrder.Ring.CompatibleRing`), without importing
any term-encoding or computability infrastructure.

## Main results

* `FirstOrder.Ring.realize_natUnaryCast`: realizing `Nat.unaryCast n` in a compatible ring
  produces `(n : R)`.
* `FirstOrder.Ring.intTerm`: unary numeral term representing an integer `z : ℤ`, with its
  equations `intTerm_ofNat`, `intTerm_natCast`, `intTerm_negSucc`, and `intTerm_zero`.
* `FirstOrder.Ring.realize_intTerm`: realizing `intTerm z` in a compatible ring produces `(z : R)`.

## References

* `Mathlib.ModelTheory.Algebra.Ring.Basic` for `FirstOrder.Language.ring` and
  `FirstOrder.Ring.CompatibleRing`.
-/

public section

open FirstOrder Language

namespace FirstOrder.Ring

/-- Realizing `Nat.unaryCast n` in a compatible ring produces the cast `(n : R)`. -/
@[simp]
theorem realize_natUnaryCast {α R : Type*} [AddMonoidWithOne R] [Mul R] [Neg R]
    [CompatibleRing R] (n : ℕ) (v : α → R) :
    (Nat.unaryCast n : Language.ring.Term α).realize v = (n : R) := by
  induction n with
  | zero => simp [Nat.unaryCast]
  | succ n ih => simp [Nat.unaryCast, ih]

/-- Unary numeral term representing an integer `z : ℤ` in `Language.ring`. -/
def intTerm {α : Type*} : ℤ → Language.ring.Term α
  | Int.ofNat n => Nat.unaryCast n
  | Int.negSucc n => -(Nat.unaryCast (n + 1))

theorem intTerm_ofNat {α : Type*} (n : ℕ) :
    (intTerm (Int.ofNat n) : Language.ring.Term α) = Nat.unaryCast n := by
  rw [intTerm]

@[simp] theorem intTerm_natCast {α : Type*} (n : ℕ) :
    (intTerm (n : ℤ) : Language.ring.Term α) = Nat.unaryCast n :=
  intTerm_ofNat n

@[simp] theorem intTerm_negSucc {α : Type*} (n : ℕ) :
    (intTerm (Int.negSucc n) : Language.ring.Term α) = -(Nat.unaryCast (n + 1)) := by
  rw [intTerm]

@[simp] theorem intTerm_zero {α : Type*} :
    (intTerm (0 : ℤ) : Language.ring.Term α) = 0 := by
  simpa [Nat.unaryCast] using intTerm_ofNat (α := α) 0

/-- Realizing `intTerm z` in a compatible ring produces the integer cast `(z : R)`. -/
@[simp]
theorem realize_intTerm {α R : Type*} [AddGroupWithOne R] [Mul R] [CompatibleRing R]
    (z : ℤ) (v : α → R) :
    (intTerm z : Language.ring.Term α).realize v = (z : R) := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
    rw [intTerm_negSucc, realize_neg, realize_natUnaryCast, Int.cast_negSucc]

end FirstOrder.Ring
