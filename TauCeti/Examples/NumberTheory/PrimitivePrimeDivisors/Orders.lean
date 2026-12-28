/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.PrimitivePrimeDivisors.Zsigmondy
import TauCeti.Data.ZMod.OrderOf
import TauCeti.GroupTheory.OrderOfElement.NegOne
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.NormNum.Prime

/-!
# Checks for primes of prescribed multiplicative order

These examples test the multiplicative-order corollaries of the Bang–Zsigmondy theorem on small
cases.

* **The two-variable order form.** Modulo `7`, `3 / 2 = 5` has order `6`, and `6 ∣ 7 - 1`. No
  prime has `2` of order `6`, since the orders of `2` modulo `3` and `7` are `2` and `3`, and no
  prime has `3` of order `2`.
* **Base one.** `3` has order `3` modulo `13` and order `4` modulo `5`; `2` has orders `2`, `3`,
  `4` modulo `3`, `7`, `5`. No prime has `7` of order `2`, because `7 + 1 = 8`.
* **Sums of powers.** `5` divides `2 ^ 2 + 1` and no `2 ^ k - 1` with `0 < k < 4`; `7` divides
  `3 ^ 3 + 2 ^ 3 = 35` and no `3 ^ k - 2 ^ k` with `0 < k < 6`, while the other prime factor `5`
  divides `3 ^ 2 - 2 ^ 2`. The exceptions `(2, 1, 3)` and `(3, 1, 1)` have no such prime, and
  `3 ∣ 2 ^ 3 + 1` although `2` has order `2`, not `6`, modulo `3`.
* **The criteria for `q ^ k ± 1`.** In `ℂ`, `i` has order `4`, and `i ^ k = -1` exactly when `k` is
  an odd multiple of `2`; in `ℤ`, `(-1) ^ k = -1` exactly for odd `k`. In `ZMod 8`, `3` has order
  `2` but `3 ≠ -1`, so the criterion needs a domain. Modulo `5`, `2 ^ k + 1` is divisible by `5`
  for `k = 2, 6` and not for `k = 4`; modulo `7`, `2 ^ k - 1` is divisible by `7` exactly when
  `3 ∣ k` and `2 ^ k + 1` never is; and modulo `3` the residue of `3` has order `0`, so
  `3 ∣ 3 ^ k - 1` only for `k = 0`.
-/

open TauCeti

namespace TauCeti.Examples.PrimitivePrimeDivisors.Orders

/-! ### The two-variable order form -/

/-- Modulo `7`, `3 / 2 = 5` has order `6`. -/
example : orderOf ((3 : ZMod 7) * (2 : ZMod 7)⁻¹) = 6 := by
  rw [ZMod.inv_eq_of_mul_eq_one 7 2 4 (by decide), orderOf_eq_iff (by norm_num)]
  decide

/-- The order form at `(3, 2, 6)` supplies a prime of order `6` for `3 / 2`, which is
necessarily congruent to `1` modulo `6`; the prime `7` is one. -/
example : ∃ p : ℕ, p.Prime ∧ ¬p ∣ 3 * 2 ∧ orderOf ((3 : ℕ) * ((2 : ℕ) : ZMod p)⁻¹) = 6 ∧
    6 ∣ p - 1 := by
  obtain ⟨p, hp, hpab, hord⟩ := exists_prime_orderOf_div_eq (a := 3) (b := 2) (n := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨p, hp, hpab, hord, hord ▸ hp.orderOf_ratio_dvd_sub_one hpab⟩

/-- No prime has `2` of order `6`. -/
example : ¬∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = 6 := by
  rw [exists_prime_orderOf_two_eq_iff]
  simp

/-- The orders of `2` modulo the prime factors `3` and `7` of `2 ^ 6 - 1` are `2` and `3`. -/
example : orderOf (2 : ZMod 3) = 2 ∧ orderOf (2 : ZMod 7) = 3 := by
  constructor <;> rw [orderOf_eq_iff (by norm_num)] <;> decide

/-- No prime has `3` of order `2`: `3 ^ 2 - 1 = 8` has only the prime factor `2`. -/
example : ¬∃ p : ℕ, p.Prime ∧ orderOf ((3 : ℕ) : ZMod p) = 2 := by
  rw [exists_prime_orderOf_eq_iff (by norm_num) le_rfl]
  exact fun h => h.1 ⟨rfl, 2, rfl⟩

/-- Modulo `2`, the residue of `3` is `1`, of order `1`. -/
example : orderOf (3 : ZMod 2) = 1 :=
  orderOf_eq_one_iff.2 (by decide)

/-! ### Base one -/

/-- For `a = 3` and `n = 3, 4` the primes `13` and `5` work. -/
example : orderOf (3 : ZMod 13) = 3 ∧ orderOf (3 : ZMod 5) = 4 := by
  constructor <;> rw [orderOf_eq_iff (by norm_num)] <;> decide

/-- For `a = 2` and `n = 2, 3, 4` the primes `3`, `7` and `5` work. -/
example : orderOf (2 : ZMod 3) = 2 ∧ orderOf (2 : ZMod 7) = 3 ∧ orderOf (2 : ZMod 5) = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [orderOf_eq_iff (by norm_num)] <;> decide

/-- For every `n ≥ 3` some prime has `3` of order `n`, and for every `n ≥ 2` other than `6` some
prime has `2` of order `n`; `n = 5` is a case of each. -/
example : (∃ p : ℕ, p.Prime ∧ orderOf ((3 : ℕ) : ZMod p) = 5) ∧
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = 5 :=
  ⟨exists_prime_orderOf_eq le_rfl (by norm_num), exists_prime_orderOf_two_eq (by norm_num)
    (by norm_num)⟩

/-- No prime has `7` of order `2`, because `7 + 1 = 2 ^ 3`. -/
example : ¬∃ p : ℕ, p.Prime ∧ orderOf ((7 : ℕ) : ZMod p) = 2 := by
  rw [exists_prime_orderOf_eq_iff (by norm_num) le_rfl]
  exact fun h => h.1 ⟨rfl, 3, rfl⟩

/-! ### Sums of powers -/

/-- `5` divides `2 ^ 2 + 1` and none of `2 - 1`, `2 ^ 2 - 1`, `2 ^ 3 - 1`: the order of `2`
modulo `5` is `4 = 2 * 2`. -/
example : 5 ∣ 2 ^ 2 + 1 ^ 2 ∧ ∀ k, 0 < k → k < 2 * 2 → ¬5 ∣ 2 ^ k - 1 ^ k := by
  rw [Nat.prime_five.dvd_pow_add_pow_and_not_dvd_iff_orderOf_eq (by norm_num) (by norm_num)]
  refine ⟨by decide, ?_⟩
  simp only [Nat.cast_ofNat, Nat.cast_one, ZMod.inv_one, mul_one]
  rw [orderOf_eq_iff (by norm_num)]
  decide

/-- `3 ^ 3 + 2 ^ 3 = 35 = 5 * 7`: the factor `5` divides `3 ^ 2 - 2 ^ 2`, while `7` divides no
`3 ^ k - 2 ^ k` with `0 < k < 6`, as `3 / 2` has order `6` modulo `7`. -/
example : 5 ∣ 3 ^ 2 - 2 ^ 2 ∧
    7 ∣ 3 ^ 3 + 2 ^ 3 ∧ ∀ k, 0 < k → k < 2 * 3 → ¬7 ∣ 3 ^ k - 2 ^ k := by
  refine ⟨by decide, ?_⟩
  rw [Nat.prime_seven.dvd_pow_add_pow_and_not_dvd_iff_orderOf_eq (by norm_num) (by norm_num)]
  refine ⟨by decide, ?_⟩
  simp only [Nat.cast_ofNat]
  rw [ZMod.inv_eq_of_mul_eq_one 7 2 4 (by decide), orderOf_eq_iff (by norm_num)]
  decide

/-- The exceptions: no prime divides `2 ^ 3 + 1 = 9` and no `2 ^ k - 1` with `0 < k < 6`, and no
prime divides `3 + 1 = 4` but not `3 - 1`. -/
example : (¬∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ 3 + 1 ^ 3 ∧ ∀ k, 0 < k → k < 2 * 3 → ¬p ∣ 2 ^ k - 1 ^ k) ∧
    ¬∃ p : ℕ, p.Prime ∧ p ∣ 3 ^ 1 + 1 ^ 1 ∧ ∀ k, 0 < k → k < 2 * 1 → ¬p ∣ 3 ^ k - 1 ^ k := by
  refine ⟨?_, ?_⟩ <;>
    rw [exists_prime_dvd_pow_add_pow_iff (by norm_num) (by norm_num) (by norm_num)]
  · exact fun h => h.2 ⟨rfl, rfl, rfl⟩
  · exact fun h => h.1 ⟨rfl, 2, rfl⟩

/-- Dividing `a ^ n + b ^ n` does not give order `2 * n`: `3 ∣ 2 ^ 3 + 1`, but `2` has order `2`
modulo `3`, and accordingly `3 ∣ 2 ^ 2 - 1`. -/
example : 3 ∣ 2 ^ 3 + 1 ∧ orderOf (2 : ZMod 3) = 2 ∧ 3 ∣ 2 ^ 2 - 1 := by
  refine ⟨by decide, ?_, by decide⟩
  rw [orderOf_eq_iff (by norm_num)]
  decide

/-! ### The criteria for `q ^ k ± 1` -/

/-- In `ℂ`, `i` has order `4`, and `i ^ k = -1` exactly when `2 ∣ k` and `4 ∤ k`:
`i ^ 2 = i ^ 6 = -1`, while `i ^ 4 = 1`. -/
example : Complex.I ^ 2 = -1 ∧ Complex.I ^ 4 ≠ -1 ∧ Complex.I ^ 6 = -1 := by
  have h : orderOf Complex.I = 2 * 2 := Complex.isPrimitiveRoot_I.eq_orderOf.symm
  have hc := pow_eq_neg_one_iff_of_orderOf_eq_two_mul h two_ne_zero
  exact ⟨(hc 2).2 (by norm_num), fun h4 => ((hc 4).1 h4).2 (by norm_num),
    (hc 6).2 (by norm_num)⟩

/-- In `ℤ`, `-1` has order `2`, and `(-1) ^ k = -1` exactly when `1 ∣ k` and `2 ∤ k`. -/
example (k : ℕ) : (-1 : ℤ) ^ k = -1 ↔ 1 ∣ k ∧ ¬2 * 1 ∣ k :=
  pow_eq_neg_one_iff_of_orderOf_eq_two_mul (by simp [ringChar.eq_zero]) one_ne_zero k

/-- In `ZMod 8`, which is not a domain, `3` has order `2 = 2 * 1`, but the criterion fails at
`k = 1`: `1 ∣ 1` and `2 ∤ 1`, while `3 ^ 1 ≠ -1 = 7`. -/
example : orderOf (3 : ZMod 8) = 2 * 1 ∧ ¬((3 : ZMod 8) ^ 1 = -1 ↔ 1 ∣ 1 ∧ ¬2 * 1 ∣ 1) := by
  refine ⟨?_, by decide⟩
  rw [orderOf_eq_iff (by norm_num)]
  decide

/-- Modulo `5`, where `2` has order `4`, `5 ∣ 2 ^ k + 1` exactly for `k ≡ 2 (mod 4)`: it holds at
`k = 2, 6` (`5` and `65`) and fails at `k = 4` (`17`). -/
example : 5 ∣ 2 ^ 2 + 1 ∧ 5 ∣ 2 ^ 6 + 1 ∧ ¬5 ∣ 2 ^ 4 + 1 := by
  have h : orderOf ((2 : ℕ) : ZMod 5) = 2 * 2 := by
    rw [Nat.cast_ofNat, orderOf_eq_iff (by norm_num)]
    decide
  have hc := Nat.prime_five.dvd_pow_add_one_iff_of_orderOf_natCast_eq_two_mul h two_ne_zero
  exact ⟨(hc 2).2 (by norm_num), (hc 6).2 (by norm_num), fun h4 => ((hc 4).1 h4).2 (by norm_num)⟩

/-- Modulo `7`, where `2` has order `3`, `7 ∣ 2 ^ k - 1` exactly when `3 ∣ k`, and since the
order is odd, `7` never divides `2 ^ k + 1`. -/
example (k : ℕ) : (7 ∣ 2 ^ k - 1 ↔ 3 ∣ k) ∧ ¬7 ∣ 2 ^ k + 1 := by
  have h : orderOf (2 : ZMod 7) = 3 := by
    rw [orderOf_eq_iff (by norm_num)]
    decide
  refine ⟨?_, fun hk => ?_⟩
  · rw [ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd (by norm_num), Nat.cast_ofNat, h]
  · have h0 : ((2 ^ k + 1 : ℕ) : ZMod 7) = 0 := (ZMod.natCast_eq_zero_iff _ 7).2 hk
    push_cast at h0
    exact pow_ne_neg_one_of_odd_orderOf (by decide) (by rw [h]; decide) k
      (eq_neg_of_add_eq_zero_left h0)

/-- Modulo `3`, the residue of `3` is `0`, of order `0`, so `3 ∣ 3 ^ k - 1` only for `k = 0`. -/
example (k : ℕ) : 3 ∣ 3 ^ k - 1 ↔ k = 0 := by
  rw [ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd (by norm_num), ZMod.natCast_self,
    orderOf_zero, zero_dvd_iff]

end TauCeti.Examples.PrimitivePrimeDivisors.Orders
