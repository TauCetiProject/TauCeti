/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Centered exponential bounds

A quadratic upper bound for `exp (-t) / (1 - t)` near zero
(`Real.exp_neg_div_one_sub_le`), and the bound `2 √(ε (1 - ε)) ≤ exp (-2 (1/2 - ε)²)` for every
real `ε` (`Real.two_mul_sqrt_mul_one_sub_le_exp`), which controls the normalizers of boosting.

The normalizer `e^{-a} (1 - ε) + e^a ε` of one boosting round, with error `ε` and coefficient
`a`, arises from `exp (-y (f + a h))` for labels and predictions `±1`
(`Real.exp_neg_mul_add_mul`). It is at least `2 √(ε (1 - ε))` for every `a`
(`Real.two_mul_sqrt_le_exp_neg_mul_add`), with equality at `a = (1/2) log ((1 - ε) / ε)`, where
more generally `e^{ρ a}` times it is `2 √(ε^(1-ρ) (1 - ε)^(1+ρ))`
(`Real.exp_mul_mul_exp_neg_mul_add`).

The bound `Real.two_mul_sqrt_mul_one_sub_le_exp` and the value of the normalizer at the optimal
coefficient are adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Learning/Algorithms.lean` (`boostingNormalizer_eq`, `boosting_training_error_le`).
-/

public section

namespace Real

/-- A centered exponential quotient is bounded quadratically for `t ≤ 1/2`. -/
theorem exp_neg_div_one_sub_le {t : ℝ} (ht : t ≤ 1 / 2) :
    exp (-t) / (1 - t) ≤ exp (2 * t ^ 2) := by
  have hpos : 0 < 1 - t := by
    linarith
  have hlog := log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [log_inv] at hlog
  have hrem : -log (1 - t) - t ≤ t ^ 2 / (1 - t) := by
    calc
      _ ≤ (1 - t)⁻¹ - 1 - t := by linarith
      _ = _ := by field_simp; ring
  have hbound : -t - log (1 - t) ≤ 2 * t ^ 2 := by
    have hsq : t ^ 2 / (1 - t) ≤ 2 * t ^ 2 := by
      rw [div_le_iff₀ hpos]
      have hhalf : 0 ≤ 1 - 2 * t := by linarith
      nlinarith [mul_nonneg (sq_nonneg t) hhalf]
    linarith
  calc
    exp (-t) / (1 - t) = exp (-t - log (1 - t)) := by
      rw [exp_sub, exp_log hpos]
    _ ≤ exp (2 * t ^ 2) := exp_le_exp.mpr hbound

/-- For every real `ε`, `2 √(ε (1 - ε)) ≤ exp (-2 (1/2 - ε)²)`: the square of the left side is
`1 - 4 (1/2 - ε)²` where it is nonnegative, and `1 + x ≤ exp x`. -/
theorem two_mul_sqrt_mul_one_sub_le_exp (ε : ℝ) :
    2 * √(ε * (1 - ε)) ≤ exp (-(2 * (1 / 2 - ε) ^ 2)) := by
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  have e : -(2 * (1 / 2 - ε) ^ 2) + -(2 * (1 / 2 - ε) ^ 2) = -(4 * (1 / 2 - ε) ^ 2) := by ring
  rw [mul_pow, sq_sqrt', sq (exp _), ← exp_add, e]
  have h1 := add_one_le_exp (-(4 * (1 / 2 - ε) ^ 2))
  rcases le_total (ε * (1 - ε)) 0 with hle | hle
  · rw [max_eq_right hle]
    linarith [exp_pos (-(4 * (1 / 2 - ε) ^ 2))]
  · rw [max_eq_left hle]
    nlinarith

/-! ### The normalizer of one boosting round -/

/-- For labels and predictions `±1`, `exp (-y (f + a h))` is `exp (-y f)` times `e^{-a}` when
`h = y` and times `e^a` otherwise. -/
theorem exp_neg_mul_add_mul {y h : ℝ} (hy : y = 1 ∨ y = -1) (hh : h = 1 ∨ h = -1)
    (f a : ℝ) :
    exp (-(y * (f + a * h))) =
      exp (-(y * f)) * (exp (-a) - (exp (-a) - exp a) * (if h = y then 0 else 1)) := by
  rcases hy with rfl | rfl <;> rcases hh with rfl | rfl <;> norm_num <;> rw [← exp_add] <;>
    ring_nf

/-- For `0 < ε < 1` and `α = (1/2) log ((1 - ε) / ε)`, and every real `ρ`,
`e^{ρ α} (e^{-α} (1 - ε) + e^α ε) = 2 √(ε^(1-ρ) (1 - ε)^(1+ρ))`. -/
theorem exp_mul_mul_exp_neg_mul_add {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (ρ : ℝ) :
    exp (ρ * ((1 / 2) * log ((1 - ε) / ε))) *
        (exp (-((1 / 2) * log ((1 - ε) / ε))) * (1 - ε) +
          exp ((1 / 2) * log ((1 - ε) / ε)) * ε) =
      2 * √(ε ^ (1 - ρ) * (1 - ε) ^ (1 + ρ)) := by
  obtain ⟨a, rfl⟩ : ∃ a, exp a = ε := ⟨log ε, exp_log h0⟩
  obtain ⟨b, hb⟩ : ∃ b, exp b = 1 - exp a := ⟨log (1 - exp a), exp_log (by linarith)⟩
  -- With `ε = e^a` and `1 - ε = e^b`, the coefficient is `(b - a)/2` and both terms of the
  -- normalizer are `e^{(a + b)/2}`.
  rw [← hb, ← exp_sub, log_exp]
  have hs : √(exp a ^ (1 - ρ) * exp b ^ (1 + ρ)) = exp ((a * (1 - ρ) + b * (1 + ρ)) / 2) := by
    rw [← exp_mul, ← exp_mul, ← exp_add, exp_half]
  have e₁ : -(1 / 2 * (b - a)) + b = (a + b) / 2 := by ring
  have e₂ : 1 / 2 * (b - a) + a = (a + b) / 2 := by ring
  have e₃ : ρ * (1 / 2 * (b - a)) + (a + b) / 2 = (a * (1 - ρ) + b * (1 + ρ)) / 2 := by ring
  rw [hs, ← exp_add, ← exp_add, e₁, e₂, ← two_mul, mul_left_comm, ← exp_add, e₃]

/-- AM–GM for the exponential loss of one round: for `0 ≤ ε ≤ 1` and every `a`,
`2 √(ε (1 - ε)) ≤ e^{-a} (1 - ε) + e^a ε`. -/
theorem two_mul_sqrt_le_exp_neg_mul_add {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (a : ℝ) :
    2 * √(ε * (1 - ε)) ≤ exp (-a) * (1 - ε) + exp a * ε := by
  have hu : 0 ≤ exp (-a) * (1 - ε) := mul_nonneg (exp_pos _).le (by linarith)
  have hv : 0 ≤ exp a * ε := mul_nonneg (exp_pos _).le h0
  have h : ε * (1 - ε) = exp (-a) * (1 - ε) * (exp a * ε) := by
    rw [mul_mul_mul_comm, ← exp_add, neg_add_cancel, exp_zero, one_mul, mul_comm]
  refine two_mul_le_add_of_sq_le_mul hu hv ?_
  rw [sq_sqrt (mul_nonneg h0 (by linarith)), h]

end Real
