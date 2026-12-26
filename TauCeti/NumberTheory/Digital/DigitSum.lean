/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Digits
public import TauCeti.NumberTheory.CircleMethod.AdditiveCharacter
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Product formulas for the base-`b` sum-of-digits function

Because splitting an integer at position `b ^ j` separates its low and high base-`b` digits
without carries (`Nat.digitSum_add_base_pow_mul`), the generating sum of `Nat.digitSum` over
`[0, b ^ k)` in any commutative semiring factors into a product of `k` one-digit geometric sums:

`∑_{n < b ^ k} z ^ s_b(n) * w ^ n = ∏_{i < k} ∑_{d < b} (z * w ^ b ^ i) ^ d`.

Specialising to `z = e(α)` and `w = e(θ)` gives the twisted exponential sum product formula

`∑_{n < b ^ k} e(α s_b(n) + n θ) = ∏_{i < k} ∑_{d < b} e(d (α + b ^ i θ))`,

and specialising to `b = 2`, `z = -1`, `w = 1` over `ℤ` yields cancellation of the binary
Thue–Morse sum `∑_{n < 2 ^ k} (-1) ^ s_2(n) = 0` over any ring for `1 ≤ k`.

## Main results

* `TauCeti.sum_pow_digitSum_mul_pow_eq_prod`: the algebraic product formula over `[0, b ^ k)` in
  any commutative semiring.
* `TauCeti.sum_expTwoPiI_digitSum_eq_prod`: the exponential sum product formula over `[0, b ^ k)`.
* `TauCeti.sum_neg_one_pow_digitSum_two`: cancellation of the binary Thue–Morse sum
  `∑_{n < 2 ^ k} (-1) ^ s_2(n) = 0` for `1 ≤ k`.

## References

* A. O. Gelfond, *Sur les nombres qui ont des propriétés additives et multiplicatives données*,
  Acta Arith. **13** (1968), 259–265.
* C. Mauduit and J. Rivat, *Sur un problème de Gelfond : la somme des chiffres des nombres
  premiers*, Ann. of Math. (2) **171** (2010), no. 3, 1591–1646.
-/

public section

open Finset

namespace TauCeti

/-- **Algebraic product formula for the base-`b` sum of digits**: in any commutative semiring `R`,
for all `b`, `k`, and `z`, `w : R`,
`∑_{n < b ^ k} z ^ s_b(n) * w ^ n = ∏_{i < k} ∑_{d < b} (z * w ^ b ^ i) ^ d`. -/
theorem sum_pow_digitSum_mul_pow_eq_prod {R : Type*} [CommSemiring R] (b k : ℕ) (z w : R) :
    ∑ n ∈ range (b ^ k), z ^ Nat.digitSum b n * w ^ n =
      ∏ i ∈ range k, ∑ d ∈ range b, (z * w ^ b ^ i) ^ d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, sum_range_mul_eq_sum_sum, prod_range_succ, ← ih, sum_mul_sum, sum_comm]
    refine sum_congr rfl fun m hm ↦ sum_congr rfl fun d hd ↦ ?_
    rw [add_comm (b ^ k * d) m, Nat.digitSum_add_base_pow_mul (mem_range.1 hm),
      Nat.digitSum_of_lt (mem_range.1 hd), pow_add, pow_add, mul_pow, ← pow_mul]
    ring

/-- **Product formula for the twisted sum-of-digits exponential sum**: for all `b`, `k`, and reals
`α`, `θ`,
`∑_{n < b ^ k} e(α s_b(n) + n θ) = ∏_{i < k} ∑_{d < b} e(d (α + b ^ i θ))`. -/
theorem sum_expTwoPiI_digitSum_eq_prod (b k : ℕ) (α θ : ℝ) :
    ∑ n ∈ range (b ^ k), expTwoPiI (α * Nat.digitSum b n + n * θ) =
      ∏ i ∈ range k, ∑ d ∈ range b, expTwoPiI (d * (α + (b : ℝ) ^ i * θ)) := by
  have hlhs : ∑ n ∈ range (b ^ k), expTwoPiI (α * Nat.digitSum b n + n * θ) =
      ∑ n ∈ range (b ^ k), expTwoPiI α ^ Nat.digitSum b n * expTwoPiI θ ^ n := by
    refine sum_congr rfl fun n _ ↦ ?_
    rw [expTwoPiI_add, mul_comm α, expTwoPiI_natCast_mul, expTwoPiI_natCast_mul]
  rw [hlhs, sum_pow_digitSum_mul_pow_eq_prod]
  refine prod_congr rfl fun i _ ↦ sum_congr rfl fun d _ ↦ ?_
  rw [← expTwoPiI_natCast_mul, ← expTwoPiI_add, ← expTwoPiI_natCast_mul]
  congr 1
  push_cast
  ring

/-- Binary Thue–Morse cancellation: over any ring `R`, for `1 ≤ k`,
`∑_{n < 2 ^ k} (-1) ^ s_2(n) = 0`. -/
theorem sum_neg_one_pow_digitSum_two {R : Type*} [Ring R] {k : ℕ} (hk : 1 ≤ k) :
    ∑ n ∈ range (2 ^ k), (-1 : R) ^ Nat.digitSum 2 n = 0 := by
  have hZ : ∑ n ∈ range (2 ^ k), (-1 : ℤ) ^ Nat.digitSum 2 n = 0 := by
    have h := sum_pow_digitSum_mul_pow_eq_prod 2 k (-1 : ℤ) 1
    simp only [one_pow, mul_one] at h
    rw [h]
    exact prod_eq_zero (mem_range.2 hk) (by simp [sum_range_succ])
  simpa using congrArg (Int.cast : ℤ → R) hZ

/-! ### Examples -/

example {k : ℕ} (hk : 1 ≤ k) :
    ∑ n ∈ range (2 ^ k), expTwoPiI ((1 / 2 : ℝ) * Nat.digitSum 2 n + n * 0) = 0 := by
  rw [sum_expTwoPiI_digitSum_eq_prod]
  refine prod_eq_zero (mem_range.2 hk) ?_
  rw [sum_range_succ, sum_range_one, Nat.cast_zero, zero_mul, expTwoPiI_zero, Nat.cast_one,
    one_mul, mul_zero, add_zero, expTwoPiI_def]
  have : (2 * Real.pi * Complex.I * (1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I]
  ring

end TauCeti
