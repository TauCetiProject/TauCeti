/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Basic

import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Carries in addition modulo a natural number

This file records identities for carries in addition modulo a natural number, under
reassociation and under multiplication between two moduli.

## Main results

* `Nat.add_div_eq_div_add_div_add_mod_add_mod_div`: the quotient of a sum is the sum of the
  quotients plus the carry `(i % q + j % q) / q` of the remainders.
* `Nat.div_add_mod_add_div`: the quotient of `i` and the quotient of `i % q + j` add up to the
  quotient of `i + j`.
* `Nat.carry_add_carry`: for `i, j, k < n`, the two ways to associate `i + j + k` produce the same
  total number of carries modulo `n`.
* `Nat.add_eq_mod_add_carry`: for `n = m d` and `p, q < d`, the sum `m p + m q` is its remainder
  modulo `n` plus `n` times the carry of `p + q` modulo `d`. For `m ≠ 0` this carry is also the
  carry of `m p + m q` modulo `n`.
* `Nat.mul_div_add_mul_div_add_carry`: for `n > 0`, `d N = m n` and `i, j < N`, multiplying by `d`
  takes a carry modulo `N` to `m` carries modulo `n`, up to the integer quotients of the scaled
  summands and of the scaled remainder.
-/

public section

namespace Nat

/-- **The carry of a sum.** The quotient of `i + j` by `q` is the sum of the quotients of `i` and
`j` plus the carry `(i % q + j % q) / q` of their remainders. This holds for every `q`, including
`q = 0`. -/
theorem add_div_eq_div_add_div_add_mod_add_mod_div (i j q : ℕ) :
    (i + j) / q = i / q + j / q + (i % q + j % q) / q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  rw [Nat.add_div hq, Nat.add_right_inj]
  split_ifs with h
  · exact (Nat.div_eq_of_lt_le (by simpa using h) (by
      simpa [two_mul] using Nat.add_lt_add (Nat.mod_lt i hq) (Nat.mod_lt j hq))).symm
  · exact (Nat.div_eq_of_lt (not_le.1 h)).symm

/-- **Reduction of one summand.** The quotient of `i` by `q` and the quotient of `i % q + j` add up
to the quotient of `i + j`. This holds for every `q`, including `q = 0`. -/
theorem div_add_mod_add_div (i j q : ℕ) : i / q + (i % q + j) / q = (i + j) / q := by
  rw [add_div_eq_div_add_div_add_mod_add_mod_div i j, add_div_eq_div_add_div_add_mod_add_mod_div,
    Nat.mod_div_self, Nat.mod_mod, Nat.zero_add, Nat.add_assoc]

/-- For `i, j, k < n`, the carries of `(i + j) + k` and of `i + (j + k)` modulo `n` agree in total:
both totals are the quotient of `i + j + k` by `n`. -/
theorem carry_add_carry {n i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) :
    (if n ≤ (i + j) % n + k then 1 else 0) + (if n ≤ i + j then 1 else 0) =
      (if n ≤ j + k then 1 else 0) + (if n ≤ i + (j + k) % n then 1 else 0) := by
  simp only [add_mod_eq_ite, mod_eq_of_lt hi, mod_eq_of_lt hj, mod_eq_of_lt hk]
  split_ifs <;> omega

/-- **Carries under scaling.** For `n = m d` and `p, q < d`, the sum `m p + m q` is its remainder
modulo `n` plus `n` times the carry of `p + q` modulo `d`. For `m ≠ 0` this says that the carry of
`m p + m q` modulo `n` is the carry of `p + q` modulo `d`; for `m = 0` both sides are `0`. -/
theorem add_eq_mod_add_carry {m d n p q : ℕ} (hmd : m * d = n) (hp : p < d)
    (hq : q < d) :
    m * p + m * q = (m * p + m * q) % n + n * if d ≤ p + q then 1 else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : n = 0 := by simpa using hmd.symm
    simp
  have hlt : m * p + m * q < 2 * n := calc
    m * p + m * q = m * (p + q) := (mul_add _ _ _).symm
    _ < m * (2 * d) := Nat.mul_lt_mul_of_pos_left (by omega) hm
    _ = 2 * n := by rw [← hmd]; ring
  have hle (h : d ≤ p + q) : n ≤ m * p + m * q := calc
    n = m * d := hmd.symm
    _ ≤ m * (p + q) := Nat.mul_le_mul_left m h
    _ = m * p + m * q := mul_add _ _ _
  have hlt' (h : p + q < d) : m * p + m * q < n := calc
    m * p + m * q = m * (p + q) := (mul_add _ _ _).symm
    _ < m * d := Nat.mul_lt_mul_of_pos_left h hm
    _ = n := hmd
  generalize m * p + m * q = X at *
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod (hle h), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (hlt' (not_le.1 h))]
    omega

/-- For `n > 0`, `i, j < N` and `d N = m n`, the carry after scaling by `d` modulo `n`, together
with the quotients of the scaled summands, equals `m` times the carry modulo `N` plus the quotient
of the scaled remainder. -/
theorem mul_div_add_mul_div_add_carry {n N d m i j : ℕ} (hn : 0 < n) (hd : d * N = m * n)
    (hi : i < N) (hj : j < N) :
    d * i / n + d * j / n + (if n ≤ d * i % n + d * j % n then 1 else 0) =
      d * ((i + j) % N) / n + m * (if N ≤ i + j then 1 else 0) := by
  rw [← Nat.add_div hn, ← Nat.mul_add]
  split_ifs with h
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
    rw [hr, add_mod_left, mod_eq_of_lt (by omega), Nat.mul_one, Nat.mul_add, hd,
      Nat.add_comm (m * n), add_mul_div_right _ _ hn]
  · rw [mod_eq_of_lt (by omega), Nat.mul_zero, Nat.add_zero]

end Nat
