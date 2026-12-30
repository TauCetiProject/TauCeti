/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
import TauCeti.Data.Nat.Choose.Cast
import Mathlib.Tactic.LinearCombination

/-!
# Rational binomial coefficients with integer lower index

Extending by zero below the natural numbers makes Pascal's rule and both cleared shift
relations valid at every integer index.
-/

public section

namespace TauCeti

/-- The binomial coefficient `C(n, k)`, extended by `0` to `k < 0`. -/
def binom (n : ℕ) (k : ℤ) : ℚ := if 0 ≤ k then n.choose k.toNat else 0

/-- The defining equation at an arbitrary integer index. -/
theorem binom_def (n : ℕ) (k : ℤ) :
    binom n k = if 0 ≤ k then (n.choose k.toNat : ℚ) else 0 := (rfl)

/-- The value of `binom` at a natural number `k`. -/
@[simp] theorem binom_natCast (n m : ℕ) : binom n m = n.choose m := by simp [binom]

/-- The value of `binom` at `k < 0`. -/
@[simp] theorem binom_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) : binom n k = 0 := by
  simp [binom, not_le.2 hk]

/-- The Pascal rule for `binom`. -/
theorem binom_succ (n : ℕ) (r : ℤ) : binom (n + 1) r = binom n r + binom n (r - 1) := by
  rcases lt_or_ge r 0 with h | h
  · rw [binom_of_neg _ h, binom_of_neg _ h, binom_of_neg _ (by omega)]
    simp
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    cases m with
    | zero => simp [binom]
    | succ m =>
      have : ((m + 1 : ℕ) : ℤ) - 1 = m := by push_cast; ring
      rw [this, binom_natCast, binom_natCast, binom_natCast, Nat.choose_succ_succ', add_comm]
      push_cast
      ring

/-- `(n - k + 1) C(n + 1, k) = (n + 1) C(n, k)`. -/
theorem sub_add_one_mul_binom (n : ℕ) (k : ℤ) :
    ((n : ℚ) - k + 1) * binom (n + 1) k = (n + 1) * binom n k := by
  obtain hk | hk := lt_or_ge k 0
  · simp [binom_of_neg _ hk]
  lift k to ℕ using hk
  rw [binom_natCast, binom_natCast, Int.cast_natCast]
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.add_one_mul_choose_eq n k)
  have h' := Nat.cast_choose_mul_sub (R := ℚ) (n + 1) k
  push_cast at h h'
  linear_combination h' - h

/-- `(k + 1) C(n, k + 1) = (n - k) C(n, k)`. -/
theorem add_one_mul_binom (n : ℕ) (k : ℤ) :
    ((k : ℚ) + 1) * binom n (k + 1) = (n - k) * binom n k := by
  obtain hk | hk := lt_or_ge k 0
  · obtain rfl | hk' := eq_or_ne k (-1)
    · simp [binom_of_neg]
    · simp [binom_of_neg _ hk, binom_of_neg n (show k + 1 < 0 by omega)]
  lift k to ℕ using hk
  rw [← Nat.cast_succ, binom_natCast, binom_natCast, Int.cast_natCast]
  simpa [mul_comm] using (Nat.cast_choose_mul_sub (R := ℚ) n k).symm

end TauCeti
