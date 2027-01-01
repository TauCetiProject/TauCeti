/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Finite exponential sums of the real Fourier character

This file records two elementary facts about finite exponential sums of Mathlib's real additive
Fourier character `Real.fourierChar : AddChar ℝ Circle`, `e(t) = exp (2πit)`:

* `TauCeti.sum_Ico_fourierChar_mul_two_mul_I_mul_sin`: the geometric sum over an interval of
  integers in cosecant form,
  `(∑_{M ≤ n < M + N} e(n t)) · 2i sin (π t) = e((M + N - 1 / 2) t) - e((M - 1 / 2) t)`;
* `Finset.norm_sum_fourierChar_sq_le_card_mul_sum`: the one-point Cauchy–Schwarz bound
  `‖∑ n ∈ s, a n * Real.fourierChar (n * t)‖ ^ 2 ≤ s.card * ∑ n ∈ s, ‖a n‖ ^ 2`.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- **The geometric sum of `e(n t)` in cosecant form.** For every integer `M`, every `N : ℕ` and
every real `t`,
`(∑_{M ≤ n < M + N} e(n t)) · 2i sin (π t) = e((M + N - 1 / 2) t) - e((M - 1 / 2) t)`.
When `sin (π t) ≠ 0` this evaluates the geometric sum; when `t` is an integer both sides vanish. -/
theorem sum_Ico_fourierChar_mul_two_mul_I_mul_sin (M : ℤ) (N : ℕ) (t : ℝ) :
    (∑ n ∈ Finset.Ico M (M + N), (Real.fourierChar (n * t) : ℂ)) * (2 * I * Real.sin (π * t)) =
      Real.fourierChar ((M + N - 1 / 2) * t) - Real.fourierChar ((M - 1 / 2) * t) := by
  -- `2i sin (π t) = e(t / 2) - e(-t / 2)`, so each term is a difference of two half-integer shifts.
  have hsin : 2 * I * (Real.sin (π * t) : ℂ) =
      (Real.fourierChar (t / 2) : ℂ) - Real.fourierChar (-(t / 2)) := by
    have h (y : ℝ) : (Real.fourierChar (y / 2) : ℂ) = exp (↑(π * y) * I) := by
      rw [Real.fourierChar_apply]
      congr 2
      push_cast
      ring
    rw [h, show -(t / 2) = -t / 2 by ring, h, exp_mul_I, exp_mul_I]
    push_cast
    rw [mul_neg, Complex.cos_neg, Complex.sin_neg]
    ring
  set f : ℤ → ℂ := fun n ↦ Real.fourierChar ((n - 1 / 2) * t) with hf
  have hstep (n : ℤ) :
      (Real.fourierChar (n * t) : ℂ) * (2 * I * Real.sin (π * t)) = f (n + 1) - f n := by
    rw [hsin, mul_sub, ← Circle.coe_mul, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hf]
    congr 3 <;> push_cast <;> ring
  rw [Finset.sum_mul, Finset.sum_congr rfl fun n _ ↦ hstep n,
    Finset.sum_Ico_int_sub_of_le f (by omega), hf]
  simp only [Int.cast_add, Int.cast_natCast]

end TauCeti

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
