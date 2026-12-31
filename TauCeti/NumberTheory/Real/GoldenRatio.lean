/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import TauCeti.Analysis.Real.Sqrt.DecimalBounds

/-!
# Algebraic and numerical properties of the golden ratio

The golden ratio `φ` and its conjugate `ψ` are the two roots of `X² - X - 1`. This file records
the complex root multiset of this polynomial, which is used to compute with the conjugates of `φ`,
for instance to show that `φ` is a Pisot number and that the Mahler measure of `X² - X - 1` is `φ`.
It also records the identity `φ⁻¹ = φ - 1`, which keeps computations with `φ⁻¹` inside `ℤ[φ]`, the
Fibonacci recurrence for the powers of `φ⁻¹`, the integer and fractional parts of `φ` (so that `φ`
is a fixed point of the Gauss map), the evaluation `TauCeti.goldenEval` of
`ℤ[φ] = QuadraticAlgebra ℤ 1 1` at `φ`, the bounds `φ ^ n ≤ fib (n + 2) ≤ φ ^ (n + 1)` on the
growth of the Fibonacci numbers, the decimal bounds `1.6180339 < φ < 1.618034`, the elementary
bound `log φ < 1 / 2` (`φ² < e`), and the lower bound `1 ≤ |q * φ - p| * |q * ψ - p|` for integers
`p` and `q` that are not both zero, which holds because the product is the nonzero integer
`p ^ 2 - p * q - q ^ 2`. Since `q * ψ - p = q * φ - p - q * √5`, this gives the bound
`1 ≤ x * (x + |q| * √5)` on `x = |q * φ - p|`.

## Main results

* `TauCeti.floor_goldenRatio`, `TauCeti.fract_goldenRatio`, `TauCeti.inv_fract_goldenRatio`:
  `⌊φ⌋ = 1`, `Int.fract φ = φ - 1`, and `φ` is a fixed point of the Gauss map
  `x ↦ (Int.fract x)⁻¹`.
* `TauCeti.aroots_X_sq_sub_X_sub_one`: the complex roots of `X² - X - 1` are `φ` and `ψ`.
* `TauCeti.inv_goldenRatio_eq_goldenRatio_sub_one`, `TauCeti.inv_goldenRatio_sq`,
  `TauCeti.sqrt_one_sub_inv_goldenRatio`: `φ⁻¹ = φ - 1`, `φ⁻¹ ^ 2 = 1 - φ⁻¹` and
  `√(1 - φ⁻¹) = φ⁻¹`.
* `TauCeti.inv_goldenRatio_mem_Ioo`: `φ⁻¹ ∈ (0, 1)`.
* `TauCeti.goldenRatio_add_two`, `TauCeti.goldenRatio_div_goldenRatio_add_two`: `φ + 2 = √5 * φ`
  and `φ / (φ + 2) = (√5)⁻¹`.
* `TauCeti.inv_goldenRatio_pow_add_two_add_pow_add_one`,
  `TauCeti.goldenRatio_sq_mul_inv_goldenRatio_pow_add_two`:
  `φ⁻¹ ^ (n + 2) + φ⁻¹ ^ (n + 1) = φ⁻¹ ^ n` and `φ ^ 2 * φ⁻¹ ^ (n + 2) = φ⁻¹ ^ n`.
* `TauCeti.inv_goldenRatio_pow_lt_pow_of_lt`: the powers of `φ⁻¹` are strictly decreasing.
* `TauCeti.goldenEval_apply`: the evaluation at `φ` sends `a + b ω` to `a + b φ`.
* `Nat.goldenRatio_pow_le_mul_fib_succ`, `Real.goldenRatio_pow_le_fib_add_two`,
  `Real.fib_add_one_le_goldenRatio_pow`: the Fibonacci numbers grow like the powers of `φ`, namely
  `φ ^ n ≤ φ * fib (n + 1)`, `φ ^ n ≤ fib (n + 2)` and `fib (n + 1) ≤ φ ^ n`.
* `TauCeti.goldenRatio_gt_d7`, `TauCeti.goldenRatio_lt_d6`: `1.6180339 < φ < 1.618034`.
* `TauCeti.log_goldenRatio_lt_one_half`: `Real.log Real.goldenRatio < 1 / 2`.
* `TauCeti.one_le_abs_mul_goldenRatio_sub_mul_abs_mul_goldenConj_sub`: for integers `p` and `q`
  that are not both zero, `1 ≤ |q * φ - p| * |q * ψ - p|`.
* `TauCeti.one_le_abs_mul_goldenRatio_sub_mul_add`: for integers `p` and `q` that are not both
  zero, `1 ≤ |q * φ - p| * (|q * φ - p| + |q| * √5)`.
* `TauCeti.le_goldenRatio_mul_of_sq_sub_sqrt_five_mul_add_sq_nonpos`: for `0 ≤ x`, the
  inequality `y ^ 2 - √5 * x * y + x ^ 2 ≤ 0` gives `y ≤ φ * x`.
* `TauCeti.two_mul_cos_pi_div_five_eq_goldenRatio`: `2 * Real.cos (Real.pi / 5) = φ`.
* `TauCeti.two_mul_cos_four_pi_div_five_eq_neg_goldenRatio`,
  `TauCeti.two_mul_cos_two_pi_div_five_eq_neg_goldenConj`: `2 * Real.cos (4 * π / 5) = -φ` and
  `2 * Real.cos (2 * π / 5) = -ψ`.
* `TauCeti.ofReal_goldenRatio`, `TauCeti.ofReal_goldenConj`: the complex images of `φ` and `ψ`
  are `(1 + √5) / 2` and `(1 - √5) / 2`.
-/

public section

open Polynomial
open scoped Real

namespace TauCeti

open scoped goldenRatio

/-- The inverse of the golden ratio is `φ⁻¹ = φ - 1`. -/
theorem inv_goldenRatio_eq_goldenRatio_sub_one : φ⁻¹ = φ - 1 := by
  rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
  ring

/-- The square of the inverse of the golden ratio is `φ⁻¹ ^ 2 = 1 - φ⁻¹`. -/
theorem inv_goldenRatio_sq : φ⁻¹ ^ 2 = 1 - φ⁻¹ := by
  rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq]
  ring

/-- The inverse `φ⁻¹ = (√5 - 1) / 2` of the golden ratio lies in `(0, 1)`. -/
theorem inv_goldenRatio_mem_Ioo : φ⁻¹ ∈ Set.Ioo 0 1 :=
  ⟨inv_pos.2 Real.goldenRatio_pos, inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio⟩

/-- The golden ratio satisfies `φ + 2 = √5 * φ`. -/
theorem goldenRatio_add_two : φ + 2 = √5 * φ := by
  rw [← Real.goldenRatio_sub_goldenConj]
  linear_combination -Real.goldenRatio_sq + Real.goldenRatio_mul_goldenConj

/-- The golden ratio satisfies `φ / (φ + 2) = (√5)⁻¹`. -/
theorem goldenRatio_div_goldenRatio_add_two : φ / (φ + 2) = (√5)⁻¹ := by
  rw [goldenRatio_add_two, div_mul_cancel_right₀ Real.goldenRatio_ne_zero]

/-- The square root of `1 - φ⁻¹` is the inverse `φ⁻¹` of the golden ratio. -/
theorem sqrt_one_sub_inv_goldenRatio : √(1 - φ⁻¹) = φ⁻¹ := by
  rw [← inv_goldenRatio_sq, Real.sqrt_sq inv_goldenRatio_mem_Ioo.1.le]

/-- The powers of `φ⁻¹` satisfy the Fibonacci recurrence:
`φ⁻¹ ^ (n + 2) + φ⁻¹ ^ (n + 1) = φ⁻¹ ^ n`. -/
theorem inv_goldenRatio_pow_add_two_add_pow_add_one (n : ℕ) :
    φ⁻¹ ^ (n + 2) + φ⁻¹ ^ (n + 1) = φ⁻¹ ^ n := by
  rw [Real.inv_goldenRatio]
  linear_combination (-ψ) ^ n * Real.goldenConj_sq

/-- Multiplying by `φ ^ 2` lowers a power of `φ⁻¹` by two: `φ ^ 2 * φ⁻¹ ^ (n + 2) = φ⁻¹ ^ n`. -/
theorem goldenRatio_sq_mul_inv_goldenRatio_pow_add_two (n : ℕ) :
    φ ^ 2 * φ⁻¹ ^ (n + 2) = φ⁻¹ ^ n := by
  rw [inv_pow, inv_pow]
  field_simp [Real.goldenRatio_ne_zero]
  ring

/-- The powers of `φ⁻¹` are strictly decreasing: `φ⁻¹ ^ j < φ⁻¹ ^ i` for `i < j`. -/
theorem inv_goldenRatio_pow_lt_pow_of_lt {i j : ℕ} (h : i < j) : φ⁻¹ ^ j < φ⁻¹ ^ i :=
  pow_lt_pow_right_of_lt_one₀ inv_goldenRatio_mem_Ioo.1 inv_goldenRatio_mem_Ioo.2 h

/-- Evaluation of `ℤ[φ] = QuadraticAlgebra ℤ 1 1`, whose generator `ω` satisfies `ω² = 1 + ω`, at
the golden ratio. -/
noncomputable def goldenEval : QuadraticAlgebra ℤ 1 1 →ₐ[ℤ] ℝ :=
  QuadraticAlgebra.lift ⟨φ, by rw [one_smul, one_smul, ← sq, Real.goldenRatio_sq, add_comm]⟩

@[simp]
theorem goldenEval_apply (z : QuadraticAlgebra ℤ 1 1) : goldenEval z = z.re + z.im * φ := by
  simp [goldenEval, QuadraticAlgebra.lift_apply_apply]

/-- The integer part of the golden ratio is `1`. -/
@[simp]
theorem floor_goldenRatio : ⌊Real.goldenRatio⌋ = 1 :=
  Int.floor_eq_iff.mpr ⟨by simpa using Real.one_lt_goldenRatio.le, by
    norm_num; linarith [Real.goldenRatio_lt_two]⟩

/-- The fractional part of the golden ratio is `φ - 1`. -/
theorem fract_goldenRatio : Int.fract Real.goldenRatio = Real.goldenRatio - 1 := by
  simp [Int.fract]

/-- The golden ratio is a fixed point of the Gauss map `x ↦ (Int.fract x)⁻¹`. -/
theorem inv_fract_goldenRatio : (Int.fract Real.goldenRatio)⁻¹ = Real.goldenRatio := by
  rw [fract_goldenRatio, ← inv_goldenRatio_eq_goldenRatio_sub_one, inv_inv]

/-- The complex roots of `X² - X - 1` are the golden ratio `φ` and its conjugate `ψ`. -/
theorem aroots_X_sq_sub_X_sub_one :
    (X ^ 2 - X - 1 : ℤ[X]).aroots ℂ = {(Real.goldenRatio : ℂ), (Real.goldenConj : ℂ)} := by
  have hP : (X ^ 2 - X - 1 : ℤ[X]) = C 1 * X ^ 2 + C (-1) * X + C (-1) := by
    simp [sub_eq_add_neg]
  rw [hP, aroots_quadratic_eq_pair_iff_of_ne_zero' (by simp), map_neg, map_one, neg_neg, div_one,
    div_one]
  exact ⟨mod_cast Real.goldenRatio_add_goldenConj, mod_cast Real.goldenRatio_mul_goldenConj⟩

/-- The Fibonacci numbers grow at least geometrically with ratio the golden ratio:
`φ ^ n ≤ φ * fib (n + 1)`, that is, `φ ^ (n - 1) ≤ fib (n + 1)` for `n ≥ 1`. -/
theorem _root_.Nat.goldenRatio_pow_le_mul_fib_succ (n : ℕ) : φ ^ n ≤ φ * Nat.fib (n + 1) := by
  cases n with
  | zero => simpa using Real.one_lt_goldenRatio.le
  | succ n =>
    rw [← Real.goldenRatio_mul_fib_succ_add_fib, Nat.fib_add_two]
    push_cast
    nlinarith [Real.one_lt_goldenRatio, (Nat.cast_nonneg (Nat.fib n) : (0 : ℝ) ≤ _)]

/-- The Fibonacci numbers grow at least like the powers of the golden ratio:
`φ ^ n ≤ fib (n + 2)`. -/
theorem _root_.Real.goldenRatio_pow_le_fib_add_two (n : ℕ) : φ ^ n ≤ Nat.fib (n + 2) :=
  le_of_mul_le_mul_left (by simpa [pow_succ'] using (n + 1).goldenRatio_pow_le_mul_fib_succ)
    Real.goldenRatio_pos

/-- The Fibonacci numbers grow at most like the powers of the golden ratio:
`fib (n + 1) ≤ φ ^ n`. -/
theorem _root_.Real.fib_add_one_le_goldenRatio_pow (n : ℕ) : (Nat.fib (n + 1) : ℝ) ≤ φ ^ n := by
  -- `φ fib (n + 1) ≤ φ fib (n + 1) + fib n = φ ^ (n + 1)`.
  refine le_of_mul_le_mul_left ?_ Real.goldenRatio_pos
  rw [← pow_succ', ← Real.goldenRatio_mul_fib_succ_add_fib n]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- The golden ratio is greater than `1.6180339`. -/
theorem goldenRatio_gt_d7 : 1.6180339 < Real.goldenRatio := by
  rw [Real.goldenRatio]
  linarith [sqrt_five_gt_d7]

/-- The golden ratio is less than `1.618034`. -/
theorem goldenRatio_lt_d6 : Real.goldenRatio < 1.618034 := by
  rw [Real.goldenRatio]
  linarith [sqrt_five_lt_d6]

/-- The natural logarithm of the golden ratio is strictly less than `1 / 2`. -/
theorem log_goldenRatio_lt_one_half : Real.log Real.goldenRatio < 1 / 2 := by
  have hφ_sq : Real.goldenRatio ^ 2 < Real.exp 1 := by
    have h21 : Real.goldenRatio ^ 2 < 21 / 8 := by
      have h5 : √(5 : ℝ) < 9 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      rw [Real.goldenRatio_sq, Real.goldenRatio]; linarith
    exact h21.trans (by linarith [Real.exp_one_gt_d9])
  have h := (Real.log_lt_log_iff (pow_pos Real.goldenRatio_pos 2) (Real.exp_pos 1)).mpr hφ_sq
  rw [Real.log_pow, Nat.cast_ofNat, Real.log_exp] at h
  linarith

/-- For integers `p` and `q` that are not both zero, the product of `|q * φ - p|` and
`|q * ψ - p|` is at least `1`, where `ψ` is the conjugate of `φ`. -/
theorem one_le_abs_mul_goldenRatio_sub_mul_abs_mul_goldenConj_sub {p q : ℤ} (h : p ≠ 0 ∨ q ≠ 0) :
    1 ≤ |q * φ - p| * |q * ψ - p| := by
  -- `q * x - p` vanishes for no irrational `x`: this is `p ≠ 0` when `q = 0`
  have hne : ∀ {x : ℝ}, Irrational x → (q : ℝ) * x - p ≠ 0 := fun {x} hx ↦ by
    rcases eq_or_ne q 0 with rfl | hq
    · simpa using h
    · exact sub_ne_zero.mpr ((hx.intCast_mul hq).ne_int p)
  have hprod : ((q : ℝ) * φ - p) * (q * ψ - p) = ((p ^ 2 - p * q - q ^ 2 : ℤ) : ℝ) := by
    push_cast
    linear_combination (q : ℝ) ^ 2 * Real.goldenRatio_mul_goldenConj -
      (p * q : ℝ) * Real.goldenRatio_add_goldenConj
  have h0 : p ^ 2 - p * q - q ^ 2 ≠ 0 := fun h0 ↦
    mul_ne_zero (hne Real.goldenRatio_irrational) (hne Real.goldenConj_irrational)
      (by rw [hprod, h0, Int.cast_zero])
  rw [← abs_mul, hprod, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h0

/-- For integers `p` and `q` that are not both zero, `x = |q * φ - p|` satisfies
`1 ≤ x * (x + |q| * √5)`. This bounds the approximation error `x` from below in terms of `|q|`. -/
theorem one_le_abs_mul_goldenRatio_sub_mul_add {p q : ℤ} (h : p ≠ 0 ∨ q ≠ 0) :
    1 ≤ |q * φ - p| * (|q * φ - p| + |(q : ℝ)| * √5) := by
  have hy : (q : ℝ) * ψ - p = q * φ - p - q * √5 := by
    rw [← Real.goldenRatio_sub_goldenConj]
    ring
  have hle : |(q : ℝ) * ψ - p| ≤ |q * φ - p| + |(q : ℝ)| * √5 :=
    calc |(q : ℝ) * ψ - p| = |q * φ - p - q * √5| := by rw [hy]
      _ ≤ |q * φ - p| + |(q : ℝ) * √5| := abs_sub _ _
      _ = |q * φ - p| + |(q : ℝ)| * √5 := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 5)]
  exact (one_le_abs_mul_goldenRatio_sub_mul_abs_mul_goldenConj_sub h).trans
    (mul_le_mul_of_nonneg_left hle (abs_nonneg _))

/-- For `0 ≤ x`, the inequality `y ^ 2 - √5 * x * y + x ^ 2 ≤ 0` gives `y ≤ φ * x`: the roots of
`t ^ 2 - √5 * t + 1` are `φ` and `φ - 1`. -/
theorem le_goldenRatio_mul_of_sq_sub_sqrt_five_mul_add_sq_nonpos {x y : ℝ} (hx : 0 ≤ x)
    (h : y ^ 2 - √5 * x * y + x ^ 2 ≤ 0) : y ≤ φ * x := by
  have hs2 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac : (y - φ * x) * (y - (φ - 1) * x) = y ^ 2 - √5 * x * y + x ^ 2 := by
    rw [Real.goldenRatio]
    linear_combination (x ^ 2 / 4) * hs2
  by_contra hc
  have h₁ : 0 < y - φ * x := sub_pos.2 (not_le.1 hc)
  have h₂ : 0 < y - (φ - 1) * x := by nlinarith
  nlinarith [mul_pos h₁ h₂]

/-- `2 * cos (π / 5)` equals the golden ratio `φ`. -/
theorem two_mul_cos_pi_div_five_eq_goldenRatio :
    2 * Real.cos (Real.pi / 5) = Real.goldenRatio := by
  rw [Real.goldenRatio]
  norm_num [Real.cos_pi_div_five]
  ring

/-- `2 * cos (4π / 5)` equals `-φ`. -/
theorem two_mul_cos_four_pi_div_five_eq_neg_goldenRatio :
    2 * Real.cos (4 * Real.pi / 5) = -Real.goldenRatio := by
  rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, mul_neg,
    two_mul_cos_pi_div_five_eq_goldenRatio]

/-- `2 * cos (2π / 5)` equals `-ψ`, for the conjugate `ψ` of the golden ratio. -/
theorem two_mul_cos_two_pi_div_five_eq_neg_goldenConj :
    2 * Real.cos (2 * Real.pi / 5) = -Real.goldenConj := by
  rw [mul_div_assoc, Real.cos_two_mul, Real.cos_pi_div_five, Real.goldenConj]
  linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)

/-- The complex image of the golden ratio is `(1 + √5) / 2`. -/
theorem ofReal_goldenRatio : (Real.goldenRatio : ℂ) = (1 + (√5 : ℂ)) / 2 := by
  rw [Real.goldenRatio]
  push_cast
  ring

/-- The complex image of the conjugate of the golden ratio is `(1 - √5) / 2`. -/
theorem ofReal_goldenConj : (Real.goldenConj : ℂ) = (1 - (√5 : ℂ)) / 2 := by
  rw [Real.goldenConj]
  push_cast
  ring

end TauCeti
