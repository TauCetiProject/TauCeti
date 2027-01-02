/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QInteger

/-!
# Laurent q-integers

For an invertible parameter the finite geometric sums extend to negative exponents.
The factorization and addition laws hold even when `q - 1` is a zero divisor, and
specializing at one recovers the signed exponent.
-/

public section

namespace TauCeti.QCrys

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The q-integer of a signed exponent, with `[-n]_q = -q^(-n) [n]_q`. -/
def laurentQInteger : ℤ → R
  | .ofNat n => qInteger (q : R) n
  | .negSucc n => -(↑(q ^ Int.negSucc n) : R) * qInteger (q : R) (n + 1)

@[simp]
lemma laurentQInteger_natCast (n : ℕ) :
    laurentQInteger q n = qInteger (q : R) n := (rfl)

@[simp]
lemma laurentQInteger_zero : laurentQInteger q 0 = 0 := by
  rw [show (0 : ℤ) = (↑(0 : ℕ) : ℤ) from rfl, laurentQInteger_natCast, qInteger_zero]

lemma laurentQInteger_neg_natCast (n : ℕ) :
    laurentQInteger q (-n) = -(↑(q ^ (-(n : ℤ))) : R) * qInteger (q : R) n := by
  cases n with
  | zero => simp [qInteger_zero]
  | succ n => rfl

@[simp]
lemma laurentQInteger_one_left (n : ℤ) : laurentQInteger (1 : Rˣ) n = (n : R) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp [qInteger_one_left]
  · simp [laurentQInteger_neg_natCast, qInteger_one_left]

lemma sub_one_mul_laurentQInteger (n : ℤ) :
    ((q : R) - 1) * laurentQInteger q n = (↑(q ^ n) : R) - 1 := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [laurentQInteger_natCast, mul_comm, qInteger_mul_sub_one, zpow_natCast,
      Units.val_pow_eq_pow_val]
  · rw [laurentQInteger_neg_natCast, mul_comm, mul_assoc, qInteger_mul_sub_one, mul_sub,
      neg_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, mul_one, sub_neg_eq_add, add_comm, sub_eq_add_neg]

lemma laurentQInteger_succ (n : ℤ) :
    laurentQInteger q (n + 1) = laurentQInteger q n + (↑(q ^ n) : R) := by
  cases n with
  | ofNat m =>
    change qInteger (q : R) (m + 1) = qInteger (q : R) m + (↑(q ^ (m : ℤ)) : R)
    rw [qInteger_succ, zpow_natCast, Units.val_pow_eq_pow_val]
  | negSucc m =>
    rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by omega,
      show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by omega,
      laurentQInteger_neg_natCast, laurentQInteger_neg_natCast,
      show -(m : ℤ) = -((m + 1 : ℕ) : ℤ) + 1 by omega, zpow_add, zpow_one, Units.val_mul,
      qInteger_eq_sum, qInteger_eq_sum, geom_sum_succ, mul_add, mul_one, add_assoc,
      neg_add_cancel, add_zero, ← mul_assoc, neg_mul, neg_mul, neg_mul]

lemma laurentQInteger_add (m n : ℤ) :
    laurentQInteger q (m + n) = laurentQInteger q m + (↑(q ^ m) : R) * laurentQInteger q n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, laurentQInteger_succ, ih, zpow_add, Units.val_mul, laurentQInteger_succ,
      mul_add, add_assoc]
  | pred n ih =>
    have e := laurentQInteger_succ q (m + (-(n : ℤ) - 1))
    rw [add_assoc, sub_add_cancel, ih, zpow_add, Units.val_mul] at e
    have h := laurentQInteger_succ q (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h
    rw [h, mul_add, ← add_assoc] at e
    exact add_right_cancel e.symm

/-- The multiplication law for all signed exponents, including at roots of unity. -/
lemma laurentQInteger_mul (m n : ℤ) :
    laurentQInteger q (m * n) = laurentQInteger q m * laurentQInteger (q ^ m) n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, laurentQInteger_add, ih, laurentQInteger_succ, zpow_mul, mul_add,
      mul_comm _ (laurentQInteger q m)]
  | pred n ih =>
    have h := laurentQInteger_add q (m * (-(n : ℤ) - 1)) m
    rw [mul_sub, mul_one, sub_add_cancel, ih] at h
    have e := laurentQInteger_succ (q ^ m) (-(n : ℤ) - 1)
    rw [sub_add_cancel] at e
    rw [mul_sub, mul_one]
    rw [e, mul_add, ← zpow_mul, mul_sub, mul_one, mul_comm _ (laurentQInteger q m)] at h
    exact add_right_cancel h.symm

end TauCeti.QCrys
