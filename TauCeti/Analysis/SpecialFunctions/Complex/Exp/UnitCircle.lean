/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Chords and exponential sums on the unit circle

The chord length specializes logarithmic-series tail bounds to angles.
The exponential sum identity then lets us take real and imaginary parts to obtain cosine and
sine partial sums.

* `Real.norm_exp_mul_I_sub_exp_mul_I_sq`: the squared chord length as a product of two factors.
* `TauCeti.norm_exp_ofReal_mul_I_sub_one_of_mem_Icc` removes the absolute value from
  `Complex.norm_exp_I_mul_ofReal_sub_one` for angles in `[0, 2π]`.
* `Real.sum_range_exp_mul_I_pow_div` rewrites the harmonic-weighted powers as exponentials
  on `Finset.Icc 1 N`, using `Finset.sum_range_eq_add_Ico` and `Complex.exp_natCast_mul`.
* `Real.im_sum_Icc_exp_mul_I_div` and `Real.re_sum_Icc_exp_mul_I_div` project this interval sum
  to the sine and cosine sums using the coordinate formulas for `Complex.exp`.
-/

public section

open Complex in
/-- `|e^{ix} - e^{iy}|² = (1 - e^{i(x - y)}) (1 - e^{i(y - x)})`. -/
theorem Real.norm_exp_mul_I_sub_exp_mul_I_sq (x y : ℝ) :
    (‖Complex.exp (x * I) - Complex.exp (y * I)‖ ^ 2 : ℂ) =
      (1 - Complex.exp ((x - y) * I)) * (1 - Complex.exp ((y - x) * I)) := by
  rw [← mul_conj', map_sub]
  simp only [← exp_conj, map_mul, conj_I, conj_ofReal, sub_mul, Complex.exp_sub,
    mul_neg, Complex.exp_neg]
  have h₁ := Complex.exp_ne_zero (x * I)
  field_simp

namespace TauCeti

open Complex Finset

open scoped Real

/-- For `0 ≤ θ ≤ 2π`, the chord from `1` to `exp (θ i)` has length `2 sin (θ / 2)`. -/
theorem norm_exp_ofReal_mul_I_sub_one_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * π)) :
    ‖exp (θ * I) - 1‖ = 2 * Real.sin (θ / 2) := by
  obtain ⟨hθ₀, hθ₂π⟩ := Set.mem_Icc.mp hθ
  have hs : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_mem_Icc (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)
  rw [mul_comm _ I, norm_exp_I_mul_ofReal_sub_one, Real.norm_of_nonneg (by positivity)]

end TauCeti

open Finset in
/-- For any real angle `θ`, the harmonic-weighted sum of powers of `exp (θ i)` over
`range (N + 1)` equals the sum of `exp (n θ i) / n` over `Icc 1 N`; the term at `0` is zero. -/
theorem Real.sum_range_exp_mul_I_pow_div (θ : ℝ) (N : ℕ) :
    ∑ n ∈ range (N + 1), Complex.exp (θ * Complex.I) ^ n / (n : ℂ) =
      ∑ n ∈ Icc 1 N, Complex.exp (((n : ℝ) * θ) * Complex.I) / (n : ℂ) := by
  rw [sum_range_eq_add_Ico _ N.succ_pos, Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc]
  simp only [Nat.cast_zero, div_zero, zero_add]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← Complex.exp_natCast_mul, ← mul_assoc, Complex.ofReal_natCast]

open Finset in
/-- The imaginary part of the exponential partial sum is the sine partial sum. -/
@[simp↓]
theorem Real.im_sum_Icc_exp_mul_I_div (θ : ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, Complex.exp (((n : ℝ) * θ) * Complex.I) / (n : ℂ)).im =
      ∑ n ∈ Icc 1 N, Real.sin (n * θ) / n := by
  simp only [Complex.im_sum, Complex.div_natCast_im, ← Complex.ofReal_mul,
    Complex.exp_ofReal_mul_I_im]

open Finset in
/-- The real part of the exponential partial sum is the cosine partial sum. -/
@[simp↓]
theorem Real.re_sum_Icc_exp_mul_I_div (θ : ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, Complex.exp (((n : ℝ) * θ) * Complex.I) / (n : ℂ)).re =
      ∑ n ∈ Icc 1 N, Real.cos (n * θ) / n := by
  simp only [Complex.re_sum, Complex.div_natCast_re, ← Complex.ofReal_mul,
    Complex.exp_ofReal_mul_I_re]
