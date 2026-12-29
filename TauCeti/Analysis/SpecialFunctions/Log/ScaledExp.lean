/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic linearization of a positively scaled exponential inequality

For `a > 0`, an upper bound `a * exp s ≤ R` forces `0 < R` and is equivalent to
`0 < R ∧ log a + s ≤ log R`. Retaining the strict positivity conjunct is essential because
Mathlib's `Real.log` is extended to nonpositive inputs by `log 0 = 0`, whereas `a * exp s > 0`
excludes every `R ≤ 0`.

Above an explicit natural-number cutoff, half the exponential decay absorbs a constant
prefactor and bounds the scaled exponential by a natural power. Similarly, for `x ≥ 1` and `J ≥ 0`,
`e^(-t J)` is at most `e^J / x` once `t + 1 ≥ K log x` with `K J ≥ 1`.

A logarithm in the exponent is itself a scale: `exp (-(log x + c))` is `exp (-c) / x`.

## Main results

* `Real.exp_neg_log_add`: for `0 < x`, `exp (-(log x + c)) = exp (-c) / x`.
* `Real.mul_exp_le_iff_log_add_le_log`: for `0 < a`,
  `a * exp s ≤ R ↔ 0 < R ∧ log a + s ≤ log R`.
* `Real.lt_log_div_of_le_mul_of_lt_mul_exp`: for `0 < μ`, `0 ≤ C` and `0 < δ`, if `μ ≤ C * t` and
  `t < c * exp (-(δ * T))`, then `T < log (c * C / μ) / δ`.
* `Real.exp_neg_mul_le_exp_div`: for `1 ≤ x` and `0 ≤ J`, a logarithmic cutoff
  `K * log x ≤ t + 1` with `1 ≤ K * J` gives `exp (-(t * J)) ≤ exp L / x` for every `L ≥ J`.
-/

public section

namespace Real

/-- For `0 < x`, the exponential decay at `log x + c` is the decay at `c` divided by `x`. -/
theorem exp_neg_log_add {x : ℝ} (hx : 0 < x) (c : ℝ) : exp (-(log x + c)) = exp (-c) / x := by
  rw [neg_add_rev, exp_add, exp_neg (log x), exp_log hx, div_eq_mul_inv]

/-- For `a > 0`, a scaled exponential bound `a * exp s ≤ R` is equivalent to `0 < R` together
with the linearized logarithmic inequality `log a + s ≤ log R`. The positivity conjunct cannot
be omitted because `a * exp s > 0` while `Real.log` is totalized at nonpositive arguments. -/
theorem mul_exp_le_iff_log_add_le_log {a s R : ℝ} (ha : 0 < a) :
    a * exp s ≤ R ↔ 0 < R ∧ log a + s ≤ log R := by
  have heq : exp (log a + s) = a * exp s := by
    rw [exp_add, exp_log ha]
  constructor
  · intro h
    have hR : 0 < R := lt_of_lt_of_le (mul_pos ha (exp_pos s)) h
    exact ⟨hR, (le_log_iff_exp_le hR).mpr (heq.trans_le h)⟩
  · rintro ⟨hR, h⟩
    exact heq.symm.trans_le ((le_log_iff_exp_le hR).mp h)

/-- Let `0 < μ`, `0 ≤ C` and `0 < δ`. If `μ ≤ C * t` and `t < c * exp (-(δ * T))`, then
`T < log (c * C / μ) / δ`: a lower bound for an exponentially small quantity bounds the exponent. -/
theorem lt_log_div_of_le_mul_of_lt_mul_exp {μ C t c δ T : ℝ} (hμ : 0 < μ) (hC : 0 ≤ C)
    (hδ : 0 < δ) (h : μ ≤ C * t) (ht : t < c * exp (-(δ * T))) :
    T < log (c * C / μ) / δ := by
  have hC₀ : 0 < C := hC.lt_of_ne fun h₀ ↦ by simp [← h₀, hμ.not_ge] at h
  have key : exp (δ * T) < c * C / μ := by
    rw [lt_div_iff₀ hμ]
    calc exp (δ * T) * μ ≤ exp (δ * T) * (C * t) := by gcongr
      _ < exp (δ * T) * (C * (c * exp (-(δ * T)))) := by gcongr
      _ = c * C := by rw [exp_neg]; field_simp
  rw [lt_div_iff₀ hδ, mul_comm]
  exact (lt_log_iff_exp_lt ((exp_pos _).trans key)).mpr key

/-- Above the cutoff `⌈2 * log D / a⌉₊`, the scaled exponential is bounded by a power of
any base at least `exp (-(a / 2))`. -/
theorem mul_exp_neg_mul_le_pow_of_ceil_le {D a c : ℝ} {d : ℕ}
    (ha : 0 < a) (hd : ⌈2 * log D / a⌉₊ ≤ d) (hc : exp (-(a / 2)) ≤ c) :
    D * exp (-a * d) ≤ c ^ d := by
  have hlog : 2 * log D / a ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have hD : D ≤ exp (a * d / 2) := le_exp_of_log_le (by
    have := (div_le_iff₀ ha).mp hlog
    nlinarith)
  calc
    D * exp (-a * d) ≤ exp (a * d / 2) * exp (-a * d) :=
      mul_le_mul_of_nonneg_right hD (exp_pos _).le
    _ = exp (d * (-(a / 2))) := by rw [← exp_add]; congr 1; ring
    _ = exp (-(a / 2)) ^ d := exp_natCast_mul _ _
    _ ≤ c ^ d := pow_le_pow_left₀ (exp_pos _).le hc _

/-- For `x ≥ 1` and a rate `J ≥ 0` such that `K J ≥ 1`, the exponential `e^(-t J)` is at most
`e^L / x` for every `L ≥ J`, as soon as `t + 1 ≥ K log x`. -/
theorem exp_neg_mul_le_exp_div {x t J K L : ℝ} (hx : 1 ≤ x) (hJ : 0 ≤ J) (hKJ : 1 ≤ K * J)
    (hJL : J ≤ L) (ht : K * log x ≤ t + 1) : exp (-(t * J)) ≤ exp L / x := by
  have hlog : log x ≤ (t + 1) * J := by
    nlinarith [log_nonneg hx, mul_le_mul_of_nonneg_right ht hJ]
  calc exp (-(t * J)) ≤ exp (L - log x) := exp_le_exp.2 (by linarith)
    _ = exp L / x := by rw [exp_sub, exp_log (zero_lt_one.trans_le hx)]

end Real
