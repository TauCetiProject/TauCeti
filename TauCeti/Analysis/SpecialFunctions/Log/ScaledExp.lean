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
prefactor and bounds the scaled exponential by a natural power.

## Main results

* `Real.mul_exp_le_iff_log_add_le_log`: for `0 < a`,
  `a * exp s ≤ R ↔ 0 < R ∧ log a + s ≤ log R`.
* `Real.lt_log_div_of_le_mul_of_lt_mul_exp`: a number `t` with `t < c * exp (-(δ * T))` and
  `μ ≤ C * t` for some `μ > 0` forces `T < log (c * C / μ) / δ`.
-/

public section

namespace Real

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

/-- If `t` is less than `c * exp (-(δ * T))` but at least `μ / C`, with `μ` and `δ` positive, then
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

end Real
