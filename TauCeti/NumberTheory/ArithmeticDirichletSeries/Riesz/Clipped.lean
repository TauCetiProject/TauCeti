/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic

/-!
# Corrected first Riesz sums and clipped weights

A first Riesz sum with ramp `max (y / n - 1) 0` is the difference of a truncated
linear sum and the sum with clipped weights `min 1 (y / n)`. A correction linear
in `y` goes into the coefficient of the truncated linear sum. The truncation can
be fixed even while the scale `y` varies.
-/

public section

namespace TauCeti

/-- The first Riesz sum with linear correction `y * c` is the negative of the
clipped sum plus `y` times the discrepancy between `-c` and the truncated sum of `a(n)/n`. -/
theorem rieszSum_add_mul_eq_sub_sum_min (a : ℕ → ℂ) (c : ℂ) {y : ℝ} {N : ℕ} (hyN : ⌊y⌋₊ ≤ N) :
    rieszSum a y + (y : ℂ) * c = (y : ℂ) * (c + ∑ n ∈ Finset.Icc 1 N, a n / n) -
      ∑ n ∈ Finset.Icc 1 N, a n * (min 1 (y / n) : ℝ) := by
  have hsum : rieszSum a y = (y : ℂ) * (∑ n ∈ Finset.Icc 1 N, a n / n) -
      ∑ n ∈ Finset.Icc 1 N, a n * (min 1 (y / n) : ℝ) := by
    rw [rieszSum_eq_sum_max_of_floor_le a hyN, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h : max (y / (n : ℝ) - 1) 0 = y / (n : ℝ) - min 1 (y / (n : ℝ)) := by
      rcases le_total 1 (y / (n : ℝ)) with hn | hn
      · rw [min_eq_left hn, max_eq_left (sub_nonneg.mpr hn)]
      · rw [min_eq_right hn, max_eq_right (sub_nonpos.mpr hn), sub_self]
    rw [h, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  rw [hsum, mul_add]
  abel

end TauCeti
