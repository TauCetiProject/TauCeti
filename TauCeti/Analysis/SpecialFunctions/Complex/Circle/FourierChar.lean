/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm

/-!
# Norms of finite exponential sums

This file records two facts on the norms of finite exponential sums of Mathlib's real additive
Fourier character `Real.fourierChar : AddChar ℝ Circle`, the modulus of `1 + e^{2πit}` and the
one-point Cauchy–Schwarz bound:

* `Real.norm_one_add_fourierChar`: `‖1 + Real.fourierChar t‖ = 2 * |cos (π * t)|`.
* `Finset.norm_sum_fourierChar_sq_le_card_mul_sum`:
  `‖∑ n ∈ s, a n * Real.fourierChar (n * t)‖ ^ 2 ≤ s.card * ∑ n ∈ s, ‖a n‖ ^ 2`.
-/

public section

/-- The modulus of `1 + e^{2πit}` is `2 |cos (πt)|`. -/
theorem Real.norm_one_add_fourierChar (t : ℝ) :
    ‖1 + (Real.fourierChar t : ℂ)‖ = 2 * |Real.cos (Real.pi * t)| := by
  have h : 1 + (Real.fourierChar t : ℂ) =
      2 * Complex.exp ((Real.pi * t : ℝ) * .I) * Complex.cos ((Real.pi * t : ℝ) : ℂ) := by
    rw [mul_comm _ Complex.I, ← Complex.one_add_exp_two_mul_I_mul, Real.fourierChar_apply]
    push_cast
    ring_nf
  rw [h, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_two,
    ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]

namespace Finset

/-- One-point Cauchy–Schwarz bound for an exponential sum over any finite set `s : Finset ℤ`:
`‖∑ n ∈ s, a n * Real.fourierChar (n * t)‖ ^ 2 ≤ s.card * ∑ n ∈ s, ‖a n‖ ^ 2`. -/
theorem norm_sum_fourierChar_sq_le_card_mul_sum (s : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) :
    ‖∑ n ∈ s, a n * (Real.fourierChar ((n : ℝ) * t) : ℂ)‖ ^ 2 ≤
      (s.card : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  have htri :
      ‖∑ n ∈ s, a n * (Real.fourierChar ((n : ℝ) * t) : ℂ)‖ ≤ ∑ n ∈ s, ‖a n‖ := by
    refine le_trans (norm_sum_le _ _) ?_
    simp [Circle.norm_coe]
  calc
    ‖∑ n ∈ s, a n * (Real.fourierChar ((n : ℝ) * t) : ℂ)‖ ^ 2
        ≤ (∑ n ∈ s, ‖a n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (s.card : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq (s := s) (f := fun n ↦ ‖a n‖)

end Finset
