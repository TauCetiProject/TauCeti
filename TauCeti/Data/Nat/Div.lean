/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Notation
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Division of natural numbers

## Main results

* `Nat.mul_div_add_one_div`: division by `m` as a multiplication by the precomputed number
  `K / m + 1`, followed by a division by `K`. If `K` is a power of two, the second division is a
  shift.

## References

* T. Granlund and P. L. Montgomery, *Division by invariant integers using multiplication*,
  Proceedings of PLDI 1994, 61–72, for division by a fixed number as a multiplication and a shift.
* D. Lemire, O. Kaser and N. Kurz, *Faster remainder by direct computation*, Software: Practice
  and Experience 49 (2019), for the multiplier `K / m + 1`, where `K` is a power of two.
-/

public section

namespace Nat

/-- **Division by a multiplication.** If `c * (c + 1) < K`, then the quotient of `c` by any `m` is
the quotient of `c * (K / m + 1)` by `K`. The number `K / m + 1` does not depend on `c`, so many
numbers can be divided by the same `m` with one division by `m`. This is the method of Granlund and
Montgomery for division by a fixed number. -/
theorem mul_div_add_one_div {c K : ℕ} (h : c * (c + 1) < K) (m : ℕ) :
    c * (K / m + 1) / K = c / m := by
  have hdiv := Nat.div_add_mod K m
  rcases Nat.lt_or_ge c m with hm | hm
  · -- Both quotients are zero.
    have hle : (c + 1) * (K / m) ≤ K := (Nat.mul_le_mul_right _ hm).trans (by omega)
    rw [Nat.div_eq_of_lt hm, Nat.div_eq_of_lt]
    rcases Nat.le_total (K / m) c with hq | hq
    · exact (Nat.mul_le_mul_left c (Nat.succ_le_succ hq)).trans_lt h
    · rcases hq.eq_or_lt with hq | hq
      · rwa [← hq]
      · linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [Nat.div_zero, Nat.div_zero, Nat.div_eq_of_lt]
    exact (Nat.mul_le_mul_left c (by omega)).trans_lt h
  have h1 := Nat.mod_lt K hm0
  have h2 := Nat.mod_lt c hm0
  have hdc := Nat.div_add_mod c m
  -- The number `m * (K / m + 1)` lies between `K` and `K + m`, and `c * m < K`.
  refine Nat.div_eq_of_lt_le (Nat.le_of_mul_le_mul_left (c := m) ?_ hm0)
    (Nat.lt_of_mul_lt_mul_left (a := m) ?_)
  · calc m * (c / m * K) = m * (c / m) * K := by ring
      _ ≤ c * (m * (K / m) + m) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  · calc m * (c * (K / m + 1)) = c * (m * (K / m) + m) := by ring
      _ ≤ c * K + c * m := by rw [← mul_add]; exact Nat.mul_le_mul_left c (by omega)
      _ < c * K + K := by
        have : c * m ≤ c * (c + 1) := Nat.mul_le_mul_left c (hm.trans c.le_succ)
        omega
      _ = (c + 1) * K := by ring
      _ ≤ (m * (c / m) + m) * K := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

end Nat
