/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Basic

/-!
# Spacing of the logarithms of positive integers

A pointwise lower bound on spacing gives the logarithmic frequency scale used for mean-square
estimates of Dirichlet polynomials.
-/

public section

namespace Real

/-- The distance from `log n` to the logarithm of any other positive integer is at least
`1 / (n + 1)`, independent of the other index. -/
theorem inv_natCast_add_one_le_abs_log_sub_log {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hne : m ≠ n) : ((n : ℝ) + 1)⁻¹ ≤ |log m - log n| := by
  have hm₀ := Nat.cast_pos (α := ℝ).2 hm
  have hn₀ := Nat.cast_pos (α := ℝ).2 hn
  have hdist : (1 : ℝ) ≤ |(m : ℝ) - n| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      exact (by linarith : 1 ≤ -((m : ℝ) - n)).trans (neg_le_abs _)
    · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      exact (by linarith : 1 ≤ (m : ℝ) - n).trans (le_abs_self _)
  have h := TauCeti.one_le_mul_abs_log_div_of_le_abs_sub hm₀ hn₀ one_pos hdist
  rw [log_div hm₀.ne' hn₀.ne', div_one, add_comm 1] at h
  rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
  simpa only [mul_comm] using h

end Real
