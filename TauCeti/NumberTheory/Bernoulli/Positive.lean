/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
import TauCeti.NumberTheory.Bernoulli.Values

/-!
# The positive Bernoulli numbers

Topologists and older books number the nonzero Bernoulli numbers consecutively and drop their signs:
`b_1 = 1/6`, `b_2 = 1/30`, `b_3 = 1/42`, `b_4 = 1/30`, `b_5 = 5/66`. In terms of Mathlib's Bernoulli
numbers `B_n`, this is the sequence `b_k = (-1) ^ (k + 1) B_{2k}` for `k ≥ 1`. This file defines
`b_k` by this formula for all `k`, and translates between the two sequences. The value `b_0 = -1`
has no meaning of its own.

There are thus three conventions, which should not be confused:

* `bernoulli n` is the arithmetic sequence `B_n`, with `B_1 = -1/2`;
* `bernoulli' n` only differs from it at `n = 1`, where it is `1/2`;
* `positiveBernoulli k` is `|B_{2k}|` for `k ≥ 1`, so that `positiveBernoulli 1 = 1/6`.

## Main definitions

* `TauCeti.positiveBernoulli`: the number `b_k = (-1) ^ (k + 1) B_{2k}`.

## Main results

* `TauCeti.positiveBernoulli_pos`, `TauCeti.positiveBernoulli_eq_abs`: `b_k = |B_{2k}| > 0` for
  `k ≠ 0`.
* `TauCeti.bernoulli_two_mul_eq_neg_one_pow_mul_positiveBernoulli`: the inverse conversion
  `B_{2k} = (-1) ^ (k + 1) b_k`.
* `TauCeti.den_positiveBernoulli_div`, `TauCeti.dvd_num_positiveBernoulli_div_iff`: for every
  rational number `c`, the numbers `b_k / c` and `B_{2k} / c` have the same denominator, and
  numerators with the same divisors.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, 2.4.1.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press (1974), Appendix B.
-/

public section

namespace TauCeti

/-- The `k`-th **positive Bernoulli number** `b_k = (-1) ^ (k + 1) B_{2k}`, for `k ≥ 1`. The formula
gives `b_0 = -1`. -/
def positiveBernoulli (k : ℕ) : ℚ :=
  (-1) ^ (k + 1) * bernoulli (2 * k)

theorem positiveBernoulli_def (k : ℕ) :
    positiveBernoulli k = (-1) ^ (k + 1) * bernoulli (2 * k) := by
  rw [positiveBernoulli]

/-- The positive Bernoulli numbers in terms of `bernoulli'`, which agrees with `bernoulli` at even
indices. -/
theorem positiveBernoulli_eq_bernoulli' (k : ℕ) :
    positiveBernoulli k = (-1) ^ (k + 1) * bernoulli' (2 * k) := by
  rw [positiveBernoulli_def, bernoulli_eq_bernoulli'_of_ne_one (by omega)]

/-- The conversion from the positive Bernoulli numbers to the arithmetic ones. -/
theorem bernoulli_two_mul_eq_neg_one_pow_mul_positiveBernoulli (k : ℕ) :
    bernoulli (2 * k) = (-1) ^ (k + 1) * positiveBernoulli k := by
  rw [positiveBernoulli_def, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The number `b_k` is positive for `k ≠ 0`. -/
theorem positiveBernoulli_pos {k : ℕ} (hk : k ≠ 0) : 0 < positiveBernoulli k := by
  rw [positiveBernoulli_def]
  exact neg_one_pow_mul_bernoulli_two_mul_pos hk

/-- For `k ≠ 0`, the number `b_k` is the absolute value of `B_{2k}`. -/
theorem positiveBernoulli_eq_abs {k : ℕ} (hk : k ≠ 0) :
    positiveBernoulli k = |bernoulli (2 * k)| := by
  rw [bernoulli_two_mul_eq_neg_one_pow_mul_positiveBernoulli, abs_mul, abs_neg_one_pow,
    one_mul, abs_of_pos (positiveBernoulli_pos hk)]

theorem positiveBernoulli_ne_zero (k : ℕ) : positiveBernoulli k ≠ 0 := by
  rw [positiveBernoulli_def]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (bernoulli_two_mul_ne_zero k)

/-- The numbers `b_k / c` and `B_{2k} / c` agree up to sign. -/
private theorem positiveBernoulli_div_eq_or (k : ℕ) (c : ℚ) :
    positiveBernoulli k / c = bernoulli (2 * k) / c ∨
      positiveBernoulli k / c = -(bernoulli (2 * k) / c) := by
  rw [positiveBernoulli_def]
  obtain h | h := neg_one_pow_eq_or ℚ (k + 1)
  · simp [h]
  · simp [h, neg_div]

/-- The numbers `b_k / c` and `B_{2k} / c` have the same denominator. -/
theorem den_positiveBernoulli_div (k : ℕ) (c : ℚ) :
    (positiveBernoulli k / c).den = (bernoulli (2 * k) / c).den := by
  obtain h | h := positiveBernoulli_div_eq_or k c <;> simp [h]

/-- The numerators of `b_k / c` and `B_{2k} / c` have the same divisors. -/
theorem dvd_num_positiveBernoulli_div_iff (k : ℕ) (c : ℚ) {d : ℤ} :
    d ∣ (positiveBernoulli k / c).num ↔ d ∣ (bernoulli (2 * k) / c).num := by
  obtain h | h := positiveBernoulli_div_eq_or k c <;> simp [h]

/-- The numbers `b_k` and `B_{2k}` have the same denominator. -/
@[simp]
theorem den_positiveBernoulli (k : ℕ) :
    (positiveBernoulli k).den = (bernoulli (2 * k)).den := by
  simpa using den_positiveBernoulli_div k 1

/-- The numerators of `b_k` and `B_{2k}` have the same divisors. -/
theorem dvd_num_positiveBernoulli_iff (k : ℕ) {d : ℤ} :
    d ∣ (positiveBernoulli k).num ↔ d ∣ (bernoulli (2 * k)).num := by
  simpa using dvd_num_positiveBernoulli_div_iff k 1

/-- The formula for `b_k` gives the value `-1` at `k = 0`. -/
@[simp]
theorem positiveBernoulli_zero : positiveBernoulli 0 = -1 := by
  simp [positiveBernoulli_def]

/-- `b_1 = 1/6`, whereas `bernoulli 1 = -1/2` and `bernoulli' 1 = 1/2`. -/
@[simp]
theorem positiveBernoulli_one : positiveBernoulli 1 = 6⁻¹ := by
  simp [positiveBernoulli_def]

/-- `b_2 = 1/30`, whereas `B_4 = -1/30`. -/
@[simp]
theorem positiveBernoulli_two : positiveBernoulli 2 = 30⁻¹ := by
  norm_num [positiveBernoulli_def]

end TauCeti
