/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The powers `(1 + exp (-s)) ^ n` past the time `log n`

The sum `∑ k, (n.choose k) * exp (-s) ^ k = (1 + exp (-s)) ^ n` of binomial coefficients with
exponential weights is close to `1` as soon as `s` exceeds `log n` by a large constant: for
`s ≥ log n + b` it is at most `exp (exp (-b))`
(`Real.one_add_exp_neg_pow_le_exp_exp_neg`). Such sums bound the distance to stationarity of
product-like Markov chains, where `s` is proportional to the time.
-/

public section

namespace Real

/-- If `s ≥ log n + b`, then `(1 + exp (-s)) ^ n ≤ exp (exp (-b))`. -/
theorem one_add_exp_neg_pow_le_exp_exp_neg {n : ℕ} {b s : ℝ} (h : log n + b ≤ s) :
    (1 + exp (-s)) ^ n ≤ exp (exp (-b)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (exp_pos (-b)).le
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hle : n * exp (-s) ≤ exp (-b) := by
    calc n * exp (-s) = exp (log n + -s) := by rw [exp_add, exp_log hn']
      _ ≤ exp (-b) := exp_le_exp.2 (by linarith)
  calc (1 + exp (-s)) ^ n ≤ exp (exp (-s)) ^ n := by
        gcongr
        rw [add_comm]
        exact add_one_le_exp _
    _ = exp (n * exp (-s)) := (exp_natCast_mul _ _).symm
    _ ≤ exp (exp (-b)) := exp_le_exp.2 hle

end Real
