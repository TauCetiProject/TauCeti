/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometric factors in real powers

A power of a base between `1` and `2 ^ n` is bounded geometrically in `n`, for every real
exponent. A power of `c n / k` with exponent `n / k` splits into a geometric factor and a
power of `n ^ n`. These estimates compare factorial and Gamma growth with geometric bounds.

Conversely, discrete geometric decay `aⁿ` with `0 < a ≤ 1` gives continuous exponential decay:
`aⁿ ≤ a⁻¹ e^(s log a)` for every real `s ≤ n + 1`. In particular, decay by a factor `a < 1` every
`p` steps is geometric decay: `a ^ (n / p) ≤ a⁻¹ ρⁿ` for some `ρ < 1`, where `n / p` is the integer
quotient.

For `1 ≤ Q`, consider the family `cⁱ x ^ (Q⁻ⁱ)` for `i : ℤ`, a geometric factor times an iterated
power or root. If its term of index `0` is at least as large as its two neighbours, then these
neighbours bound all other terms (`Real.zpow_mul_rpow_zpow_neg_le_max`).
-/

public section

namespace Real

/-- A real number between `1` and `2 ^ n`, raised to a real power `t`, is at most
`(2 ^ |t|) ^ n`. -/
theorem rpow_le_two_rpow_abs_pow {c : ℝ} {n : ℕ} (h₁ : 1 ≤ c) (h₂ : c ≤ 2 ^ n) (t : ℝ) :
    c ^ t ≤ ((2 : ℝ) ^ |t|) ^ n := by
  calc c ^ t ≤ c ^ |t| := Real.rpow_le_rpow_of_exponent_le h₁ (le_abs_self t)
    _ ≤ ((2 : ℝ) ^ n) ^ |t| := Real.rpow_le_rpow (by linarith) h₂ (abs_nonneg t)
    _ = ((2 : ℝ) ^ |t|) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]

/-- The power `n / k` of `c n / k`, split into a geometric factor and a power of `n ^ n`. -/
theorem mul_natCast_div_rpow {c k : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (n : ℕ) :
    (c * (n / k)) ^ ((n : ℝ) / k) = ((c / k) ^ (1 / k)) ^ n * ((n : ℝ) ^ n) ^ (1 / k) := by
  have h : c * (n / k) = c / k * n := by ring
  rw [h, mul_rpow (by positivity) (Nat.cast_nonneg n)]
  congr 1
  · rw [← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1
    ring
  · rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring

/-- Discrete decay gives continuous decay: `aⁿ ≤ a⁻¹ e^(s log a)` for `0 < a ≤ 1` and a real
`s ≤ n + 1`. -/
theorem pow_le_inv_mul_exp_log_mul {a s : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {n : ℕ}
    (hs : s ≤ n + 1) : a ^ n ≤ a⁻¹ * exp (log a * s) := by
  rw [← rpow_def_of_pos ha0, ← div_eq_inv_mul, le_div_iff₀ ha0, ← pow_succ, ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_ge ha0 ha1 (by push_cast; exact hs)

/-- Decay by a factor `a < 1` every `p` steps is geometric decay: there is a `ρ < 1` with
`a ^ (n / p) ≤ a⁻¹ * ρ ^ n` for all `n`, where `n / p` is the integer quotient. -/
theorem exists_pow_div_le_inv_mul_pow {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {p : ℕ} (hp : p ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ, a ^ (n / p) ≤ a⁻¹ * ρ ^ n := by
  have hp' : (0 : ℝ) < p := by positivity
  refine ⟨exp (log a / p), exp_pos _,
    exp_lt_one_iff.2 (div_neg_of_neg_of_pos (log_neg ha0 ha1) hp'), fun n ↦ ?_⟩
  have hn : (n : ℝ) / p ≤ (n / p : ℕ) + 1 := by
    rw [div_le_iff₀' hp']
    exact_mod_cast (Nat.lt_mul_div_succ n hp.bot_lt).le
  convert pow_le_inv_mul_exp_log_mul ha0 ha1.le hn using 2
  rw [← exp_natCast_mul]
  congr 1
  ring

/-- If the term of index `0` of the family `i ↦ cⁱ x ^ (Q⁻ⁱ)` is at least as large as the terms of
index `1` and `-1`, then all terms of nonzero index are bounded by the larger of these two. -/
theorem zpow_mul_rpow_zpow_neg_le_max {c x Q : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hQ : 1 ≤ Q)
    (h₁ : c * x ^ Q⁻¹ ≤ x) (h₂ : c⁻¹ * x ^ Q ≤ x) {i : ℤ} (hi : i ≠ 0) :
    c ^ i * x ^ Q ^ (-i) ≤ max (c * x ^ Q⁻¹) (c⁻¹ * x ^ Q) := by
  have hQ₀ := one_pos.trans_le hQ
  rcases hc.eq_or_lt with rfl | hc
  · simp [zero_zpow i hi]
  rcases hx.eq_or_lt with rfl | hx
  · simp [zero_rpow, hQ₀.ne']
  -- The two assumptions imply `c ^ Q ≤ c`, hence `c ≤ 1`.
  have hc₁ : c ≤ 1 := by
    rcases hQ.eq_or_lt with rfl | hQ
    · exact (mul_le_iff_le_one_left hx).1 (by simpa using h₁)
    by_contra! hlt
    have h := (rpow_le_rpow (by positivity) h₁ hQ₀.le).trans ((inv_mul_le_iff₀ hc).1 h₂)
    rw [mul_rpow hc.le (by positivity), rpow_inv_rpow hx.le hQ₀.ne'] at h
    exact (self_lt_rpow_of_one_lt hlt hQ).not_ge (le_of_mul_le_mul_right h hx)
  -- Raise the bound for the index `±(n + 1)` to the power `Q⁻¹` or `Q`.
  have key {d e : ℝ} (hd : 0 < d) (he : 0 < e) (hde : ∀ n : ℕ, d ^ n ≤ (d ^ n) ^ e)
      (h : d * x ^ e ≤ x) (n : ℕ) : d ^ (n + 1) * x ^ e ^ (n + 1) ≤ d * x ^ e := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ih := rpow_le_rpow (by positivity) (ih.trans h) he.le
      rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hx.le, ← pow_succ] at ih
      rw [pow_succ', mul_assoc]
      gcongr
      exact (mul_le_mul_of_nonneg_right (hde _) (by positivity)).trans ih
  obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, i = (n + 1 : ℕ) ∨ i = -(n + 1 : ℕ) :=
    ⟨i.natAbs - 1, by omega⟩
  · refine le_max_of_le_left ?_
    rw [zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow]
    exact key hc (inv_pos.2 hQ₀) (fun n ↦ self_le_rpow_of_le_one (by positivity)
      (pow_le_one₀ hc.le hc₁) (inv_le_one_of_one_le₀ hQ)) h₁ n
  · refine le_max_of_le_right ?_
    rw [neg_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow]
    exact key (inv_pos.2 hc) hQ₀ (fun n ↦ self_le_rpow_of_one_le
      (one_le_pow₀ ((one_le_inv₀ hc).2 hc₁)) hQ) h₂ n

end Real
