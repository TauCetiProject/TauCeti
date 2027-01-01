/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Ring.Defs
import TauCeti.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Cast.Commute

/-!
# Binomial coefficients with integer lower index

Extending by zero below the natural numbers makes Pascal's rule and both cleared shift
relations valid at every integer index.
-/

public section

namespace Nat

/-- The binomial coefficient `C(n, k)`, extended by `0` to `k < 0`. -/
def binom (n : ℕ) (k : ℤ) : ℕ := if 0 ≤ k then n.choose k.toNat else 0

/-- The defining equation at an arbitrary integer index. -/
theorem binom_def (n : ℕ) (k : ℤ) :
    binom n k = if 0 ≤ k then n.choose k.toNat else 0 := (rfl)

/-- The value of `binom` at a natural number `k`. -/
@[simp] theorem binom_natCast (n m : ℕ) : binom n m = n.choose m := by simp [binom]

/-- The value of `binom` at `k < 0`. -/
@[simp] theorem binom_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) : binom n k = 0 := by
  simp [binom, not_le.2 hk]

/-- The Pascal rule for `binom`. -/
theorem binom_succ (n : ℕ) (r : ℤ) : binom (n + 1) r = binom n r + binom n (r - 1) := by
  rcases lt_or_ge r 0 with h | h
  · rw [binom_of_neg _ h, binom_of_neg _ h, binom_of_neg _ (by omega)]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    cases m with
    | zero => simp [binom]
    | succ m =>
      have : ((m + 1 : ℕ) : ℤ) - 1 = m := by omega
      rw [this, binom_natCast, binom_natCast, binom_natCast, Nat.choose_succ_succ', add_comm]

/-- `(n - k + 1) C(n + 1, k) = (n + 1) C(n, k)`. -/
theorem sub_add_one_mul_binom {R : Type*} [NonAssocRing R] (n : ℕ) (k : ℤ) :
    ((n : R) - k + 1) * binom (n + 1) k = (n + 1) * binom n k := by
  obtain hk | hk := lt_or_ge k 0
  · simp [binom_of_neg _ hk]
  lift k to ℕ using hk
  rw [binom_natCast, binom_natCast, Int.cast_natCast]
  rw [sub_add_eq_add_sub, ← cast_succ, ← (cast_commute ((n + 1).choose k) _).eq,
    cast_choose_mul_sub]
  simpa only [cast_mul, cast_succ] using congrArg (Nat.cast : ℕ → R)
    ((Nat.mul_comm (k + 1) _).trans (Nat.add_one_mul_choose_eq n k).symm)

/-- `(k + 1) C(n, k + 1) = (n - k) C(n, k)`. -/
theorem add_one_mul_binom {R : Type*} [NonAssocRing R] (n : ℕ) (k : ℤ) :
    ((k : R) + 1) * binom n (k + 1) = (n - k) * binom n k := by
  obtain hk | hk := lt_or_ge k 0
  · obtain rfl | hk' := eq_or_ne k (-1)
    · simp [binom_of_neg]
    · simp [binom_of_neg _ hk, binom_of_neg n (show k + 1 < 0 by omega)]
  lift k to ℕ using hk
  rw [← Nat.cast_succ, binom_natCast, binom_natCast, Int.cast_natCast]
  rw [← cast_choose_mul_sub, (cast_commute (n.choose k) _).eq]

end Nat
