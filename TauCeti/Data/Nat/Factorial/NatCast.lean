/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GroupWithZero.Divisibility
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.NatCast
import TauCeti.Data.Nat.Factorial.Basic

/-!
# Factorials vanishing in a semiring

If a positive natural number `m` vanishes in a semiring `R`, then so does the factorial of every
natural number `k ≥ m`, since `m ∣ k !`. Conversely, if `d !` is nonzero in a ring, then the
integers `0, …, d` are distinct in it, since their differences are positive and at most `d`.
When `n !` is a unit in a ring, the alternating sum of the products of the inverse
factorials `1 / (i ! (n - i)!)` over `i ≤ n` vanishes for `n ≠ 0`, being `(1 - 1) ^ n / n !`.

In an ordered semiring, `n ! ≤ M ^ n` whenever `n ≤ M`, since `n ! ≤ n ^ n`. In an ordered ring,
a power of `n` exceeds the corresponding falling factorial by at most the pairwise-collision bound.

## Main results

* `Nat.cast_factorial_eq_zero_of_le`: `(m : R) = 0` with `0 < m ≤ k` gives `(k ! : R) = 0`.
* `Nat.cast_two_pow_mul_factorial_ne_zero`: `(2 ^ n * n ! : R) ≠ 0` in characteristic zero.
* `Nat.cast_factorial_le_pow_of_le`: `(n ! : R) ≤ M ^ n` when `(n : R) ≤ M`.
* `Nat.cast_pow_succ_sub_descFactorial_succ_le`:
  `(n : R) ^ (k + 1) - (n)_{k + 1} ≤ ((k + 1).choose 2) * (n : R) ^ k` in an ordered ring.
* `Nat.cast_sub_pow_le_cast_descFactorial`: in an ordered ring,
  `(a - b) ^ j ≤ n (n - 1) ⋯ (n - j + 1)` if `0 ≤ a - b ≤ n + 1 - j`.
* `IsUnit.natCast_of_natCast_factorial`: if `n !` is a unit, so is every `k` with `0 < k ≤ n`.
* `TauCeti.injective_natCast_fin_of_factorial_ne_zero`: if `d !` is nonzero in a ring, the
  integers `0, …, d` are distinct in it.
* `TauCeti.sum_range_neg_one_pow_mul_ringInverse_factorial`: if `n !` is a unit,
  `∑_{i ≤ n} (-1) ^ (n - i) / (i ! (n - i)!)` is `1` for `n = 0` and `0` otherwise.
-/

public section

namespace Nat

variable {R : Type*} [Semiring R]

/-- The factorial at the next odd index gains two factors, also after casting. -/
theorem cast_factorial_two_mul_succ_add_one (n : ℕ) :
    ((2 * (n + 1) + 1)! : R) = (2 * n + 3) * (2 * n + 2) * (2 * n + 1)! := by
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega, factorial_succ, factorial_succ, ← mul_assoc]
  push_cast
  norm_num [add_assoc]

/-- If `m` is positive and vanishes in `R`, so does the factorial of every `k ≥ m`. -/
theorem cast_factorial_eq_zero_of_le {m k : ℕ} (hm : 0 < m) (hmR : (m : R) = 0) (hk : m ≤ k) :
    (k.factorial : R) = 0 := by
  simpa only [hmR, zero_dvd_iff] using
    (Nat.cast_dvd_cast (Nat.dvd_factorial hm hk) : (m : R) ∣ (k.factorial : R))

/-- In a semiring of characteristic zero, `2 ^ n * n !` is nonzero. -/
theorem cast_two_pow_mul_factorial_ne_zero [CharZero R] (n : ℕ) :
    (2 ^ n * n.factorial : R) ≠ 0 := by
  exact_mod_cast (Nat.mul_pos (Nat.two_pow_pos n) n.factorial_pos).ne'

/-- In an ordered semiring, `n ! ≤ M ^ n` whenever `n ≤ M`. -/
theorem cast_factorial_le_pow_of_le [PartialOrder R] [IsOrderedRing R] {n : ℕ} {M : R}
    (hn : (n : R) ≤ M) : (n.factorial : R) ≤ M ^ n :=
  calc (n.factorial : R) ≤ (n : R) ^ n :=
        (Nat.mono_cast (Nat.factorial_le_pow n)).trans_eq (Nat.cast_pow n n)
    _ ≤ M ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) hn n

/-- In an ordered ring, a power of `n` exceeds the corresponding falling factorial by at most the
pairwise-collision bound: `(n : A) ^ (k + 1) - (n)_{k + 1} ≤ ((k + 1).choose 2) * (n : A) ^ k`.
This is the cast of `Nat.pow_succ_le_descFactorial_succ_add`. -/
theorem cast_pow_succ_sub_descFactorial_succ_le {A : Type*} [Ring A] [PartialOrder A]
    [IsOrderedRing A] (n k : ℕ) :
    (n : A) ^ (k + 1) - n.descFactorial (k + 1) ≤ (k + 1).choose 2 * (n : A) ^ k :=
  sub_le_iff_le_add'.2 <| by
    simpa using Nat.mono_cast (α := A) (Nat.pow_succ_le_descFactorial_succ_add n k)

/-- In an ordered ring, `(a - b) ^ j ≤ n (n - 1) ⋯ (n - j + 1)` for natural numbers `b ≤ a` with
`a - b ≤ n + 1 - j`: every factor on the right is at least `a - b`. -/
theorem cast_sub_pow_le_cast_descFactorial {A : Type*} [Ring A] [PartialOrder A] [IsOrderedRing A]
    {a b j n : ℕ} (hba : b ≤ a) (h : a + j ≤ n + 1 + b) :
    ((a : A) - b) ^ j ≤ n.descFactorial j := by
  rw [← Nat.cast_sub hba, ← Nat.cast_pow]
  exact Nat.mono_cast ((Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_sub_le_descFactorial n j))

end Nat

/-- If `n !` is a unit in a semiring, then every natural number `k` with `0 < k ≤ n` is a unit.
Mathlib's `IsUnit.natCast_factorial_of_le` is the same statement for `k !`. -/
theorem IsUnit.natCast_of_natCast_factorial {A : Type*} [Semiring A] {n : ℕ}
    (hn : IsUnit (n.factorial : A)) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ n) : IsUnit (k : A) := by
  have h := hn.natCast_factorial_of_le hk
  rw [← Nat.mul_factorial_pred hk0.ne', Nat.cast_mul, (Nat.cast_commute _ _).isUnit_mul_iff] at h
  exact h.1

namespace TauCeti

/-- The inverse of a unit factorial cancels multiplication by that factorial on a module. -/
theorem inverse_factorial_smul_factorial_nsmul {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {n : ℕ} (hn : IsUnit (n.factorial : R)) (x : M) :
    Ring.inverse (n.factorial : R) • (n.factorial • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, Ring.inverse_mul_cancel _ hn, one_smul]

/-- **The integers `0, …, d` are distinct in a ring where `d !` is nonzero**: their differences are
positive integers at most `d`, which would otherwise make `d !` vanish. In particular this holds
in a field of characteristic zero or greater than `d`. -/
theorem injective_natCast_fin_of_factorial_ne_zero {R : Type*} [Ring R] {d : ℕ}
    (hd : (d.factorial : R) ≠ 0) : Function.Injective fun i : Fin (d + 1) ↦ (i : R) := by
  intro a b hab
  dsimp only at hab
  by_contra hne
  have := a.is_le
  have := b.is_le
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h <;>
  · exact hd (Nat.cast_factorial_eq_zero_of_le (Nat.sub_pos_of_lt h)
      (by rw [Nat.cast_sub (Nat.le_of_lt h), hab, sub_self]) (by omega))

open Finset in
/-- **The alternating sum of inverse factorials.** If `n !` is a unit in a ring `A`, then
`∑_{i ≤ n} (-1) ^ (n - i) / (i ! (n - i)!)` is `1` for `n = 0` and `0` otherwise: multiplied
by `n !` it is the binomial expansion of `(1 - 1) ^ n`. -/
theorem sum_range_neg_one_pow_mul_ringInverse_factorial {A : Type*} [Ring A] {n : ℕ}
    (hn : IsUnit (n.factorial : A)) :
    ∑ i ∈ range (n + 1), (-1) ^ (n - i) *
        (Ring.inverse (i.factorial : A) * Ring.inverse ((n - i).factorial : A)) =
      if n = 0 then 1 else 0 := by
  -- Multiply by the unit `n !`: the summands become `(-1) ^ (n - i) * n.choose i`.
  have hchoose (i : ℕ) (hi : i ∈ range (n + 1)) :
      (n.factorial : A) * ((-1) ^ (n - i) *
          (Ring.inverse (i.factorial : A) * Ring.inverse ((n - i).factorial : A))) =
        1 ^ i * (-1) ^ (n - i) * (n.choose i : A) := by
    have hi : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    -- The sign `(-1) ^ (n - i)` is central and the casts commute, so the factorials cancel.
    rw [← Nat.choose_mul_factorial_mul_factorial hi, Nat.cast_mul, Nat.cast_mul, one_pow, one_mul,
      mul_assoc (n.choose i : A), (Nat.cast_commute (α := A) i.factorial (n - i).factorial).eq,
      ((Commute.neg_one_right _).pow_right _).left_comm]
    simp only [mul_assoc]
    rw [Ring.mul_inverse_cancel_left _ _ (hn.natCast_factorial_of_le hi),
      Ring.mul_inverse_cancel _ (hn.natCast_factorial_of_le (Nat.sub_le n i)), mul_one]
  apply hn.mul_left_cancel
  rw [mul_sum, sum_congr rfl hchoose, ← (Commute.one_left (-1 : A)).add_pow, add_neg_cancel,
    zero_pow_eq]
  split_ifs with h
  · simp [h]
  · simp

end TauCeti
