/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.PrimitivePrimeDivisors.Zsigmondy
import TauCeti.NumberTheory.PrimitivePrimeDivisors.Estimates
import TauCeti.NumberTheory.PrimitivePrimeDivisors.SmallExponents
import Mathlib.Tactic.NormNum.Prime

/-!
# Checks for the Bang–Zsigmondy theorem

These examples test the Bang–Zsigmondy theorem, its two exceptions and the estimate behind it on
small cases. A primitive prime divisor of `a ^ n - b ^ n` is a prime dividing it and none of the
`a ^ k - b ^ k` with `0 < k < n`.

* **The estimate `Φ_n(a, b) > P(n)`.** For `0 < b < a` and a prime `p ∣ n`, the bound
  `p < Φ_n(a, b)` fails only at `(a, b, n, p) = (2, 1, 6, 3)`, where `Φ_6(2, 1) = 3`. The values
  `Φ_3(2, 1) = 7`, `Φ_4(2, 1) = 5`, `Φ_10(2, 1) = 11`, `Φ_12(2, 1) = 13`, `Φ_18(2, 1) = 57`,
  `Φ_6(3, 2) = Φ_6(3, 1) = 7` and `Φ_6(4, 3) = 13` are computed and compared with the largest
  prime factor of the index. The consecutive-base bound `(a ^ p - b ^ p) / (a + b) > p` holds at
  `(2, 1, 5)` and `(3, 2, 3)` and fails at `(2, 1, 3)`, which is how `(2, 1, 6)` escapes. At `n = 2`
  the value `Φ_2(a, b) = a + b` can be a power of two, as `Φ_2(3, 1) = 4` shows.
* **Existence.** The primitive prime divisors of `3 ^ 3 - 1`, `2 ^ 5 - 1`, `3 ^ 6 - 2 ^ 6`,
  `4 ^ 2 - 1` and `3 ^ 2 - 2 ^ 2` are exactly `13`, `31`, `7`, `5` and `5`. The first four are
  checked from the multiplicative order of `a / b` modulo them, and the last directly. Every other
  prime factor divides an earlier term.
* **The exceptions.** `3 ^ 2 - 1 = 8`, `7 ^ 2 - 1 = 48`, `5 ^ 2 - 3 ^ 2 = 16` and
  `2 ^ 6 - 1 = 63` have no primitive prime divisor by the characterization, and the direct
  factorizations of `48` and `63` agree with it.
* **Exponents one and two.** `3 - 2 = 1` has no primitive prime divisor and `5 - 2 = 3` has one;
  `5 ^ 2 - 3 ^ 2` has none because `5 + 3 = 8`, and `5 ^ 2 - 2 ^ 2 = 21` has the primitive prime
  divisor `7`, the odd prime factor of `5 + 2`.
-/

open TauCeti

namespace TauCeti.Examples.PrimitivePrimeDivisors.Zsigmondy

/-! ### The estimate `Φ_n(a, b) > P(n)` -/

/-- The exceptional value `Φ_6(2, 1) = 3`. -/
example : homogeneousCyclotomic 6 (2 : ℤ) 1 = 3 := by
  rw [homogeneousCyclotomic_six]
  norm_num

/-- At `(a, b, n) = (2, 1, 6)` the largest prime factor `3` of `6` is not less than
`Φ_6(2, 1)`. -/
example : ¬(3 : ℤ) < homogeneousCyclotomic 6 (2 : ℤ) 1 := fun h =>
  (Nat.prime_three.natCast_lt_homogeneousCyclotomic_iff (a := 2) (b := 1) (n := 6) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1 (by exact_mod_cast h) ⟨rfl, rfl, rfl, rfl⟩

/-- At `(2, 1, 6)` only the largest prime factor is exceptional: `2 < Φ_6(2, 1)`. -/
example : (2 : ℤ) < homogeneousCyclotomic 6 (2 : ℤ) 1 := by
  exact_mod_cast (Nat.prime_two.natCast_lt_homogeneousCyclotomic_iff (a := 2) (b := 1) (n := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by simp)

example : homogeneousCyclotomic 3 (2 : ℤ) 1 = 7 := by
  rw [homogeneousCyclotomic_three]
  norm_num

/-- `Φ_4(2, 1) = Φ_2(4, 1) = 5`, since `2 ∣ 2`. -/
example : homogeneousCyclotomic 4 (2 : ℤ) 1 = 5 := by
  rw [show 4 = 2 * 2 from rfl,
    homogeneousCyclotomic_mul_prime_of_dvd Nat.prime_two dvd_rfl, homogeneousCyclotomic_two]
  norm_num

/-- `Φ_10(2, 1) = 11`: `Φ_10(2, 1) * Φ_5(2, 1) = Φ_5(4, 1)`, that is `11 * 31 = 341`. -/
example : homogeneousCyclotomic 10 (2 : ℤ) 1 = 11 := by
  have h := homogeneousCyclotomic_mul_prime_mul_homogeneousCyclotomic (R := ℤ) Nat.prime_two
    (n := 5) (by norm_num) 2 1
  rw [homogeneousCyclotomic_prime Nat.prime_five, homogeneousCyclotomic_prime Nat.prime_five] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  omega

/-- `Φ_12(2, 1) = Φ_6(4, 1) = 13`, since `2 ∣ 6`. -/
example : homogeneousCyclotomic 12 (2 : ℤ) 1 = 13 := by
  rw [show 12 = 6 * 2 from rfl,
    homogeneousCyclotomic_mul_prime_of_dvd Nat.prime_two (by norm_num), homogeneousCyclotomic_six]
  norm_num

/-- `Φ_18(2, 1) = Φ_6(8, 1) = 57 = 3 * 19`, since `3 ∣ 6`. -/
example : homogeneousCyclotomic 18 (2 : ℤ) 1 = 57 := by
  rw [show 18 = 6 * 3 from rfl,
    homogeneousCyclotomic_mul_prime_of_dvd Nat.prime_three (by norm_num),
    homogeneousCyclotomic_six]
  norm_num

/-- Away from `(2, 1, 6)`, the largest prime factor of the index is less than `Φ_n(2, 1)`:
`3 < 7` at `n = 3`, `2 < 5` at `n = 4`, `5 < 11` at `n = 10`, `3 < 13` at `n = 12` and
`3 < 57` at `n = 18`. -/
example : (3 : ℤ) < homogeneousCyclotomic 3 (2 : ℤ) 1 ∧
    (2 : ℤ) < homogeneousCyclotomic 4 (2 : ℤ) 1 ∧
    (5 : ℤ) < homogeneousCyclotomic 10 (2 : ℤ) 1 ∧
    (3 : ℤ) < homogeneousCyclotomic 12 (2 : ℤ) 1 ∧
    (3 : ℤ) < homogeneousCyclotomic 18 (2 : ℤ) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (Nat.prime_three.natCast_lt_homogeneousCyclotomic_iff (a := 2) (b := 1)
      (n := 3) dvd_rfl (by norm_num) (by norm_num) (by norm_num)).2 (by simp)
  · exact_mod_cast (Nat.prime_two.natCast_lt_homogeneousCyclotomic_iff (a := 2) (b := 1)
      (n := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by simp)
  · exact_mod_cast (Nat.prime_five.natCast_lt_homogeneousCyclotomic_iff (a := 2) (b := 1)
      (n := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by simp)
  · exact_mod_cast (Nat.prime_three.natCast_lt_homogeneousCyclotomic_iff (a := 2) (b := 1)
      (n := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by simp)
  · exact_mod_cast (Nat.prime_three.natCast_lt_homogeneousCyclotomic_iff (a := 2) (b := 1)
      (n := 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by simp)

/-- At `n = 6` with other bases, `Φ_6(3, 2) = 7`, `Φ_6(3, 1) = 7` and `Φ_6(4, 3) = 13`. -/
example : homogeneousCyclotomic 6 (3 : ℤ) 2 = 7 ∧ homogeneousCyclotomic 6 (3 : ℤ) 1 = 7 ∧
    homogeneousCyclotomic 6 (4 : ℤ) 3 = 13 := by
  simp only [homogeneousCyclotomic_six]
  norm_num

/-- At `n = 6` with the bases `(3, 2)`, `(3, 1)` and `(4, 3)`, the prime factor `3` of `6` is less
than `Φ_6(a, b)`. -/
example : (3 : ℤ) < homogeneousCyclotomic 6 (3 : ℤ) 2 ∧
    (3 : ℤ) < homogeneousCyclotomic 6 (3 : ℤ) 1 ∧
    (3 : ℤ) < homogeneousCyclotomic 6 (4 : ℤ) 3 := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (Nat.prime_three.natCast_lt_homogeneousCyclotomic_iff (a := 3) (b := 2)
      (n := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by simp)
  · exact_mod_cast (Nat.prime_three.natCast_lt_homogeneousCyclotomic_iff (a := 3) (b := 1)
      (n := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by simp)
  · exact_mod_cast (Nat.prime_three.natCast_lt_homogeneousCyclotomic_iff (a := 4) (b := 3)
      (n := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by simp)

/-- The consecutive-base bound fails at `(a, b, p) = (2, 1, 3)`: `(2 ^ 3 - 1) / (2 + 1) = 7 / 3`
is less than `3`. -/
example : ((2 : ℚ) ^ 3 - 1 ^ 3) / (2 + 1) < 3 := by
  norm_num

/-- The consecutive-base bound at `(2, 1, 5)`: `5 < 31 / 3`. -/
example : (5 : ℚ) < ((2 : ℚ) ^ 5 - 1 ^ 5) / (2 + 1) := by
  simpa using lt_pow_sub_pow_div_add_pow (K := ℚ) (a := 2) (b := 1) (n := 5) (k := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The consecutive-base bound at `(3, 2, 3)`: `3 < 19 / 5`. -/
example : (3 : ℚ) < ((3 : ℚ) ^ 3 - 2 ^ 3) / (3 + 2) := by
  simpa using lt_pow_sub_pow_div_add_pow (K := ℚ) (a := 3) (b := 2) (n := 3) (k := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- At `n = 2` the estimate is not enough: `Φ_2(3, 1) = 4 = 2 ^ 2` exceeds `P(2) = 2` but is a
power of the nonprimitive prime `2`. -/
example : (2 : ℤ) < homogeneousCyclotomic 2 (3 : ℤ) 1 ∧
    homogeneousCyclotomic 2 (3 : ℤ) 1 = 2 ^ 2 := by
  rw [homogeneousCyclotomic_two]
  norm_num

/-! ### Existence -/

/-- `13` is the only primitive prime divisor of `3 ^ 3 - 1 = 26 = 2 * 13`: the order of `3`
modulo `13` is `3`, while `2` divides `3 - 1`. -/
example (p : ℕ) : (p.Prime ∧ p ∣ 3 ^ 3 - 1 ^ 3 ∧ ∀ k, 0 < k → k < 3 → ¬p ∣ 3 ^ k - 1 ^ k) ↔
    p = 13 := by
  constructor
  · rintro ⟨hp, hdvd, hprim⟩
    have h : p ∣ 2 * 13 := hdvd
    rcases hp.dvd_mul.1 h with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
      exact absurd (by decide) (hprim 1 (by norm_num) (by norm_num))
    · exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h
  · rintro rfl
    refine ⟨by norm_num, (by norm_num : Nat.Prime 13).primitive_divisor_of_orderOf_eq
      (by norm_num) ?_⟩
    simp only [Nat.cast_ofNat, Nat.cast_one, ZMod.inv_one, mul_one]
    rw [orderOf_eq_iff (by norm_num)]
    decide

/-- `31` is the only primitive prime divisor of `2 ^ 5 - 1 = 31`: the order of `2` modulo `31` is
`5`. -/
example (p : ℕ) : (p.Prime ∧ p ∣ 2 ^ 5 - 1 ^ 5 ∧ ∀ k, 0 < k → k < 5 → ¬p ∣ 2 ^ k - 1 ^ k) ↔
    p = 31 := by
  constructor
  · rintro ⟨hp, hdvd, -⟩
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 hdvd
  · rintro rfl
    refine ⟨by norm_num, (by norm_num : Nat.Prime 31).primitive_divisor_of_orderOf_eq
      (by norm_num) ?_⟩
    simp only [Nat.cast_ofNat, Nat.cast_one, ZMod.inv_one, mul_one]
    rw [orderOf_eq_iff (by norm_num)]
    decide

/-- `7` is the only primitive prime divisor of `3 ^ 6 - 2 ^ 6 = 665 = 5 * 7 * 19`: modulo `7`,
`3 / 2 = 5` has order `6`, while `5 ∣ 3 ^ 2 - 2 ^ 2` and `19 ∣ 3 ^ 3 - 2 ^ 3`. -/
example (p : ℕ) : (p.Prime ∧ p ∣ 3 ^ 6 - 2 ^ 6 ∧ ∀ k, 0 < k → k < 6 → ¬p ∣ 3 ^ k - 2 ^ k) ↔
    p = 7 := by
  constructor
  · rintro ⟨hp, hdvd, hprim⟩
    have h : p ∣ 5 * 7 * 19 := hdvd
    rcases hp.dvd_mul.1 h with h | h
    · rcases hp.dvd_mul.1 h with h | h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h
        exact absurd (by decide) (hprim 2 (by norm_num) (by norm_num))
      · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).1 h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h
      exact absurd (by decide) (hprim 3 (by norm_num) (by norm_num))
  · rintro rfl
    refine ⟨Nat.prime_seven, Nat.prime_seven.primitive_divisor_of_orderOf_eq (by norm_num) ?_⟩
    simp only [Nat.cast_ofNat]
    rw [ZMod.inv_eq_of_mul_eq_one 7 2 4 (by decide), orderOf_eq_iff (by norm_num)]
    decide

/-- `5` is the only primitive prime divisor of `4 ^ 2 - 1 = 15 = 3 * 5`, while `3 ∣ 4 - 1`. -/
example (p : ℕ) : (p.Prime ∧ p ∣ 4 ^ 2 - 1 ^ 2 ∧ ∀ k, 0 < k → k < 2 → ¬p ∣ 4 ^ k - 1 ^ k) ↔
    p = 5 := by
  constructor
  · rintro ⟨hp, hdvd, hprim⟩
    have h : p ∣ 3 * 5 := hdvd
    rcases hp.dvd_mul.1 h with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
      exact absurd (by decide) (hprim 1 (by norm_num) (by norm_num))
    · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h
  · rintro rfl
    refine ⟨Nat.prime_five, Nat.prime_five.primitive_divisor_of_orderOf_eq (by norm_num) ?_⟩
    simp only [Nat.cast_ofNat, Nat.cast_one, ZMod.inv_one, mul_one]
    rw [orderOf_eq_iff (by norm_num)]
    decide

/-- `5` is the only primitive prime divisor of `3 ^ 2 - 2 ^ 2 = 5`. -/
example (p : ℕ) : (p.Prime ∧ p ∣ 3 ^ 2 - 2 ^ 2 ∧ ∀ k, 0 < k → k < 2 → ¬p ∣ 3 ^ k - 2 ^ k) ↔
    p = 5 := by
  constructor
  · rintro ⟨hp, hdvd, -⟩
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 hdvd
  · rintro rfl
    refine ⟨Nat.prime_five, by decide, fun k hk hk2 => ?_⟩
    interval_cases k
    decide

/-- The Bang–Zsigmondy theorem applies to `(3, 2, 6)` and `(4, 1, 2)`: neither of them is
exceptional. -/
example : (∃ p : ℕ, p.Prime ∧ p ∣ 3 ^ 6 - 2 ^ 6 ∧ ∀ k, 0 < k → k < 6 → ¬p ∣ 3 ^ k - 2 ^ k) ∧
    (∃ p : ℕ, p.Prime ∧ p ∣ 4 ^ 2 - 1 ^ 2 ∧ ∀ k, 0 < k → k < 2 → ¬p ∣ 4 ^ k - 1 ^ k) := by
  refine ⟨exists_prime_dvd_pow_sub_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), exists_prime_dvd_pow_sub_pow (by norm_num) (by norm_num)
    (by norm_num) le_rfl ?_ (by norm_num)⟩
  rintro - (⟨_ | k, hk⟩)
  · norm_num at hk
  · rw [pow_succ] at hk
    omega

/-! ### The exceptions -/

/-- The bases `(3, 1)`, `(7, 1)` and `(5, 3)` have `a + b = 4, 8, 8`, so `a ^ 2 - b ^ 2` has no
primitive prime divisor. -/
example : (¬∃ p : ℕ, p.Prime ∧ p ∣ 3 ^ 2 - 1 ^ 2 ∧ ∀ k, 0 < k → k < 2 → ¬p ∣ 3 ^ k - 1 ^ k) ∧
    (¬∃ p : ℕ, p.Prime ∧ p ∣ 7 ^ 2 - 1 ^ 2 ∧ ∀ k, 0 < k → k < 2 → ¬p ∣ 7 ^ k - 1 ^ k) ∧
    (¬∃ p : ℕ, p.Prime ∧ p ∣ 5 ^ 2 - 3 ^ 2 ∧ ∀ k, 0 < k → k < 2 → ¬p ∣ 5 ^ k - 3 ^ k) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [exists_prime_dvd_pow_sub_pow_iff (by norm_num) (by norm_num) (by norm_num) le_rfl]
  · exact fun h => h.1 ⟨rfl, 2, rfl⟩
  · exact fun h => h.1 ⟨rfl, 3, rfl⟩
  · exact fun h => h.1 ⟨rfl, 3, rfl⟩

/-- Directly: `7 ^ 2 - 1 = 48 = 2 ^ 4 * 3`, and both `2` and `3` divide `7 - 1 = 6`. -/
example (p : ℕ) (hp : p.Prime) (hdvd : p ∣ 7 ^ 2 - 1 ^ 2) : p ∣ 7 - 1 := by
  have h : p ∣ 2 ^ 4 * 3 := hdvd
  rcases hp.dvd_mul.1 h with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)
    decide
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
    decide

/-- `(2, 1, 6)` is exceptional, and the characterization says so: `2 ^ 6 - 1` has no primitive
prime divisor. -/
example : ¬∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ 6 - 1 ^ 6 ∧ ∀ k, 0 < k → k < 6 → ¬p ∣ 2 ^ k - 1 ^ k := by
  rw [exists_prime_dvd_pow_sub_pow_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact fun h => h.2 ⟨rfl, rfl, rfl⟩

/-- Directly: `2 ^ 6 - 1 = 63 = 3 ^ 2 * 7`, with `3 ∣ 2 ^ 2 - 1` and `7 ∣ 2 ^ 3 - 1`. -/
example (p : ℕ) (hp : p.Prime) (hdvd : p ∣ 2 ^ 6 - 1 ^ 6) :
    p ∣ 2 ^ 2 - 1 ^ 2 ∨ p ∣ 2 ^ 3 - 1 ^ 3 := by
  have h : p ∣ 3 ^ 2 * 7 := hdvd
  rcases hp.dvd_mul.1 h with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h)
    exact Or.inl (by decide)
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).1 h
    exact Or.inr (by decide)

/-- `(3, 2, 2)` and `(3, 1, 3)` are not exceptional, so the characterization supplies primitive
prime divisors of `3 ^ 2 - 2 ^ 2` and `3 ^ 3 - 1`, found above to be `5` and `13`. -/
example : (∃ p : ℕ, p.Prime ∧ p ∣ 3 ^ 2 - 2 ^ 2 ∧ ∀ k, 0 < k → k < 2 → ¬p ∣ 3 ^ k - 2 ^ k) ∧
    (∃ p : ℕ, p.Prime ∧ p ∣ 3 ^ 3 - 1 ^ 3 ∧ ∀ k, 0 < k → k < 3 → ¬p ∣ 3 ^ k - 1 ^ k) := by
  refine ⟨(exists_prime_dvd_pow_sub_pow_iff (by norm_num) (by norm_num) (by norm_num)
    le_rfl).2 ⟨?_, by norm_num⟩, (exists_prime_dvd_pow_sub_pow_iff (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩⟩
  rintro ⟨-, _ | k, hk⟩
  · norm_num at hk
  · rw [pow_succ] at hk
    omega

/-! ### Exponents one and two -/

/-- `3 - 2 = 1` has no prime divisor, while `5 - 2 = 3` is its own primitive prime divisor. -/
example : (¬∃ p : ℕ, p.Prime ∧ p ∣ 3 - 2 ∧ ∀ k, 0 < k → k < 1 → ¬p ∣ 3 ^ k - 2 ^ k) ∧
    (3 : ℕ).Prime ∧ 3 ∣ 5 - 2 := by
  refine ⟨?_, Nat.prime_three, by decide⟩
  rw [exists_prime_dvd_sub_iff (by norm_num)]
  decide

/-- `5 ^ 2 - 3 ^ 2 = 16` has no primitive prime divisor, because `5 + 3 = 2 ^ 3`. -/
example : ¬∃ p : ℕ, p.Prime ∧ p ∣ 5 ^ 2 - 3 ^ 2 ∧ ∀ k, 0 < k → k < 2 → ¬p ∣ 5 ^ k - 3 ^ k := by
  rw [exists_prime_dvd_sq_sub_sq_iff (by norm_num) (by norm_num)]
  exact fun h => h ⟨3, rfl⟩

/-- `5 ^ 2 - 2 ^ 2 = 21` has the primitive prime divisor `7`, the odd prime factor of `5 + 2`;
the other prime factor `3` divides `5 - 2`. -/
example : (7 : ℕ).Prime ∧ 7 ∣ 5 ^ 2 - 2 ^ 2 ∧ (∀ k, 0 < k → k < 2 → ¬7 ∣ 5 ^ k - 2 ^ k) ∧
    3 ∣ 5 - 2 := by
  refine ⟨Nat.prime_seven, by decide, fun k hk hk2 => ?_, by decide⟩
  interval_cases k
  decide

/-- The criterion through odd prime factors: `5 + 2 = 7` has the odd prime factor `7`, so
`5 ^ 2 - 2 ^ 2` has a primitive prime divisor. -/
example : ∃ p : ℕ, p.Prime ∧ p ∣ 5 ^ 2 - 2 ^ 2 ∧ ∀ k, 0 < k → k < 2 → ¬p ∣ 5 ^ k - 2 ^ k :=
  (exists_prime_dvd_sq_sub_sq_iff_exists_odd_prime_dvd (by norm_num) (by norm_num)).2
    ⟨7, Nat.prime_seven, dvd_rfl, by decide⟩

end TauCeti.Examples.PrimitivePrimeDivisors.Zsigmondy
