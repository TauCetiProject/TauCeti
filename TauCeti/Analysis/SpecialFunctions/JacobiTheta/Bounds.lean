/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Summable shifted Gaussian bounds

The shifted Gaussian bound `exp(−π(c (k + a)² − 2S|k + a|))` is summable over the integers
for `c > 0` and every real `S`. These bounds control theta series with real characteristics
uniformly on slabs in the imaginary coordinates.

The comparison argument is adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0),
`DLMF/RiemannTheta/Basic/Convergence.lean`.
-/

public section

open scoped Real

namespace TauCeti

/-- The shifted Gaussian `k ↦ exp(−π(c (k + a)² − 2S|k + a|))` is summable over `ℤ` for every
`c > 0` and every real `S`. -/
theorem summable_exp_neg_mul_sq_sub_mul_abs {c : ℝ} (hc : 0 < c) (S a : ℝ) :
    Summable fun k : ℤ ↦ Real.exp (-π * (c * ((k : ℝ) + a) ^ 2 - 2 * S * |(k : ℝ) + a|)) := by
  have hsum := (summable_pow_mul_jacobiTheta₂_term_bound |S| (half_pos hc) 0).mul_left
    (Real.exp (π * c * a ^ 2 + 2 * π * |S| * |a|))
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hsum
  simp only [pow_zero, one_mul, Int.cast_abs, ← Real.exp_add, Real.exp_le_exp]
  have h1 : (k : ℝ) ^ 2 ≤ 2 * ((k : ℝ) + a) ^ 2 + 2 * a ^ 2 := by
    nlinarith [sq_nonneg ((k : ℝ) + 2 * a)]
  have h2 : |(k : ℝ) + a| ≤ |(k : ℝ)| + |a| := abs_add_le _ _
  have h3 : S * |(k : ℝ) + a| ≤ |S| * |(k : ℝ) + a| :=
    mul_le_mul_of_nonneg_right (le_abs_self S) (abs_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_pos Real.pi_pos hc).le,
    mul_le_mul_of_nonneg_left h2 (mul_nonneg Real.pi_pos.le (abs_nonneg S)),
    mul_le_mul_of_nonneg_left h3 Real.pi_pos.le, abs_nonneg a]

end TauCeti
