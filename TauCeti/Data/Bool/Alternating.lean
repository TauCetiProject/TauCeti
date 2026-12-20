/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Bool.Basic

/-!
# Alternating Boolean sequences

Starting at a given Boolean, successive terms alternate between it and its complement.
The parity of the index determines the term and its associated sign.
-/

public section

namespace Bool

/-- Alternating Boolean sequence starting at `x`. -/
def altBool (x : Bool) (n : ℕ) : Bool :=
  (not^[n]) x

@[simp] lemma altBool_zero (x : Bool) : altBool x 0 = x := (rfl)
@[simp] lemma altBool_succ (x : Bool) (n : ℕ) : altBool x (n + 1) = !(altBool x n) :=
  Function.iterate_succ_apply' not n x

/-- Complementing the initial colour complements every term in the sequence. -/
lemma altBool_not (x : Bool) (n : ℕ) : altBool (!x) n = !(altBool x n) := by
  rw [← altBool_succ]
  exact (Function.iterate_succ_apply not n x).symm

/-- The tail of the alternating sequence starts with the opposite colour. -/
lemma altBool_succ_eq_altBool_not (x : Bool) (n : ℕ) : altBool x (n + 1) = altBool (!x) n :=
  Function.iterate_succ_apply not n x

/-- Alternating for `m + n` steps is the composition of the two colour changes. -/
lemma altBool_add (x : Bool) (m n : ℕ) : altBool x (m + n) = altBool (altBool x m) n := by
  rw [Nat.add_comm m n]
  exact Function.iterate_add_apply not n m x

/-- Applying the alternating colour change twice gives the original colour. -/
@[simp] lemma altBool_altBool (x : Bool) (n : ℕ) : altBool (altBool x n) n = x := by
  rw [← altBool_add, ← two_mul]
  have hnot : Function.Involutive not := not_not
  exact congrFun (hnot.iterate_two_mul n) x

/-- Alternating for `m` steps and then `h` steps has the same effect as `h - m` steps. -/
lemma altBool_altBool_of_le (x : Bool) {m h : ℕ} (hm : m ≤ h) :
    altBool (altBool x m) h = altBool x (h - m) := by
  calc
    altBool (altBool x m) h = altBool (altBool x m) (m + (h - m)) := by
      rw [Nat.add_comm m, Nat.sub_add_cancel hm]
    _ = altBool x (h - m) := by rw [altBool_add, altBool_altBool]

/-- The alternating sequence returns to its starting colour exactly at even indices. -/
lemma altBool_eq_iff_even (x : Bool) (n : ℕ) : altBool x n = x ↔ Even n := by
  have hnot : Function.Involutive not := not_not
  rcases Nat.even_or_odd n with hn | hn
  · simp [altBool, hnot.iterate_even hn, hn]
  · simp [altBool, hnot.iterate_odd hn, Nat.not_even_iff_odd.mpr hn]

/-- The alternating sequence has the opposite colour exactly at odd indices. -/
lemma altBool_eq_not_iff_odd (x : Bool) (n : ℕ) : altBool x n = !x ↔ Odd n := by
  rw [Bool.eq_not_iff, ne_eq, altBool_eq_iff_even, Nat.not_even_iff_odd]

/-- The signs of the initial and final colours differ by `(-1)^n` after `n` alternations,
where `true` has sign `1`. -/
lemma neg_one_pow_mul_altBool_sign_mul_sign {S : Type*} [Ring S] (x : Bool) (n : ℕ) :
    (-1 : S) ^ n * (if altBool x n = true then (1 : S) else -1) *
      (if x = true then (1 : S) else -1) = 1 := by
  induction n with
  | zero => cases x <;> simp
  | succ n ih =>
    rw [pow_succ', altBool_succ]
    have hnot : (if (!altBool x n) = true then (1 : S) else -1) =
        -(if altBool x n = true then (1 : S) else -1) := by cases altBool x n <;> simp
    rw [hnot, neg_one_mul, neg_mul_neg, ih]

end Bool
