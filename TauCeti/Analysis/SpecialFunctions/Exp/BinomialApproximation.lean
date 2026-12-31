/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Error in the binomial approximation to the exponential

For a step size `0 ≤ u < 1`, the error between `exp (-(m * u))` and `(1 - u) ^ m` is at most
`m * u ^ 2 / (1 - u)`. Taking `u = t / m` gives a uniform error estimate for bounded `t ≥ 0`.
Enlarging the rate from `u` to `u / (1 - u)` gives a lower bound without an error term:
`exp (-(m * (u / (1 - u)))) ≤ (1 - u) ^ m` for every real `u < 1`
(`Real.exp_neg_mul_div_one_sub_le_one_sub_pow`). Consequently `(x * (1 - u) ^ m)⁻¹ ≤ exp c` as long
as `m * (u / (1 - u)) ≤ log x + c` (`Real.inv_mul_one_sub_pow_le_exp`).

For every real `u`, near `0` or near `2`, the power `|1 - u| ^ m` is at most
`exp (-(m * u)) + exp (-(m * (2 - u)))` (`Real.abs_one_sub_pow_le_exp_add_exp`).

Two further bounds are relative to `exp (-(m * u))`, so they stay useful when `m * u` is large:
`(1 - m * u ^ 2) * exp (-(m * u)) ≤ (1 - u) ^ m` for every real `u ≤ 1`
(`Real.one_sub_mul_sq_mul_exp_neg_le_one_sub_pow`), and lowering the exponent by `k` costs at most
a factor `exp (k * u)`: `(1 - u) ^ (m - k) ≤ exp (k * u) * exp (-(m * u))` for `0 ≤ u ≤ 1`
(`Real.one_sub_pow_sub_le_exp_mul_exp_neg`).

When `m * u` is small, Taylor polynomials of the exponential enclose `(1 - u) ^ m` between explicit
rational expressions (`Real.one_sub_pow_mem_Icc`), which suits decimal evaluation for large `m`.

The two bounds relative to `exp (-(m * u))` give two bounds for binomial probabilities with small
success probability `u`. The probability `(1 - u) ^ (m - 1) + (m - 1) * u * (1 - u) ^ (m - 2)` of at
most one success in `m - 1` trials is at most
`(exp u + exp (2 * u) * (m * u)) * exp (-(m * u))`
(`Real.one_sub_pow_add_mul_one_sub_pow_le_mul_exp_neg`), and `m * (1 - u) ^ (m - 1)` differs from
`m * exp (-(m * u))` by at most `(2 * (m * u) + (m * u) ^ 2) * exp (-(m * u))`
(`Real.abs_mul_one_sub_pow_sub_mul_exp_neg_le`).
-/

public section

namespace Real

/-- The error in approximating `exp (-(m * u))` by `(1 - u) ^ m` for a nonnegative step
`u < 1` is bounded by `m * u ^ 2 / (1 - u)`. -/
theorem exp_neg_mul_sub_one_sub_pow_le {u : ℝ} (hu : 0 ≤ u) (hu₁ : u < 1) (m : ℕ) :
    exp (-(m * u)) - (1 - u) ^ m ≤ m * u ^ 2 / (1 - u) := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu₁
  have hlog : log (1 - u) ≤ -u := by linarith [log_le_sub_one_of_pos hpos]
  have hgap : -u - log (1 - u) ≤ u ^ 2 / (1 - u) := by
    have h := one_sub_inv_le_log_of_pos hpos
    rw [show 1 - (1 - u)⁻¹ = -u - u ^ 2 / (1 - u) by field_simp; ring] at h
    linarith
  have ha : (m : ℝ) * (-u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (neg_nonpos.2 hu)
  have hba := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)
  calc
    exp (-(m * u)) - (1 - u) ^ m = exp (m * (-u)) - exp (m * log (1 - u)) := by
      rw [mul_neg, exp_natCast_mul m (log _), exp_log hpos]
    _ ≤ m * (-u - log (1 - u)) := by
      rw [mul_sub]
      simpa only [exp_zero, one_mul, abs_of_nonneg (sub_nonneg.mpr hba)] using
        (le_abs_self _).trans (abs_exp_sub_exp_le ha (hba.trans ha))
    _ ≤ m * u ^ 2 / (1 - u) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg m)

/-- For every real `u < 1`, the power `(1 - u) ^ m` is at least `exp (-(m * (u / (1 - u))))`. With
`u = 1 / n` the exponent is `-m / (n - 1)`. -/
theorem exp_neg_mul_div_one_sub_le_one_sub_pow {u : ℝ} (hu : u < 1) (m : ℕ) :
    exp (-(m * (u / (1 - u)))) ≤ (1 - u) ^ m := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu
  rw [← mul_neg, exp_natCast_mul]
  gcongr
  rw [← le_log_iff_exp_le hpos]
  convert one_sub_inv_le_log_of_pos hpos using 1
  field

/-- As long as `m * (u / (1 - u)) ≤ log x + c`, the inverse of `x * (1 - u) ^ m` is at most
`exp c`. With `u = 1 / n` the left side of the hypothesis is `m / (n - 1)`. -/
theorem inv_mul_one_sub_pow_le_exp {x u c : ℝ} {m : ℕ} (hu : u < 1)
    (h : m * (u / (1 - u)) ≤ log x + c) : (x * (1 - u) ^ m)⁻¹ ≤ exp c := by
  have hpow : 0 < (1 - u) ^ m := pow_pos (sub_pos.2 hu) m
  rcases le_or_gt x 0 with hx | hx
  · exact (inv_nonpos.2 (mul_nonpos_of_nonpos_of_nonneg hx hpow.le)).trans (exp_pos c).le
  rw [inv_le_comm₀ (by positivity) (exp_pos c), ← exp_neg]
  calc exp (-c) ≤ exp (log x + -(m * (u / (1 - u)))) := exp_le_exp.2 (by linarith)
    _ = x * exp (-(m * (u / (1 - u)))) := by rw [exp_add, exp_log hx]
    _ ≤ x * (1 - u) ^ m := by
      gcongr
      exact exp_neg_mul_div_one_sub_le_one_sub_pow hu m

/-- A two-sided version of `(1 - u) ^ m ≤ exp (-(m * u))`, valid for every real `u`: the first
exponential bounds `|1 - u| ^ m` for `u ≤ 1`, and the second one for `u ≥ 1`. -/
theorem abs_one_sub_pow_le_exp_add_exp (u : ℝ) (m : ℕ) :
    |1 - u| ^ m ≤ exp (-(m * u)) + exp (-(m * (2 - u))) := by
  -- By symmetry it is enough to bound the power for `v ≤ 1`.
  have key {v : ℝ} (hv : v ≤ 1) : |1 - v| ^ m ≤ exp (-(m * v)) := by
    rw [abs_of_nonneg (sub_nonneg.2 hv), ← mul_neg, exp_natCast_mul]
    exact pow_le_pow_left₀ (sub_nonneg.2 hv) (one_sub_le_exp_neg v) m
  rcases le_total u 1 with h | h
  · exact (key h).trans (le_add_of_nonneg_right (exp_pos _).le)
  · rw [abs_sub_comm, show u - 1 = 1 - (2 - u) by ring]
    exact (key (by linarith)).trans (le_add_of_nonneg_left (exp_pos _).le)

/-- **A Taylor enclosure of `(1 - u) ^ m`.** Let `u < 1`. If `0 ≤ y₀ ≤ m * u` and
`m * (u / (1 - u)) ≤ y₁ ≤ 1`, then `(1 - u) ^ m` lies between `exp (-y₁)` and `exp (-y₀)`, and so
between the cubic Taylor polynomials of these exponentials with the error `y ^ 4 * (5 / 96)` taken
off or added. -/
theorem one_sub_pow_mem_Icc {m : ℕ} {u y₀ y₁ : ℝ} (hu : u < 1) (hy₀ : 0 ≤ y₀) (hy : y₀ ≤ m * u)
    (hy' : m * (u / (1 - u)) ≤ y₁) (hy₁ : y₁ ≤ 1) :
    (1 - u) ^ m ∈ Set.Icc (1 - y₁ + y₁ ^ 2 / 2 - y₁ ^ 3 / 6 - y₁ ^ 4 * (5 / 96))
      (1 - y₀ + y₀ ^ 2 / 2 - y₀ ^ 3 / 6 + y₀ ^ 4 * (5 / 96)) := by
  have hpos : 0 < 1 - u := sub_pos.2 hu
  have hle : u ≤ u / (1 - u) := by
    rw [le_div_iff₀ hpos]
    nlinarith [sq_nonneg u]
  have hy₀₁ : y₀ ≤ y₁ := (hy.trans (by gcongr)).trans hy'
  have taylor {y : ℝ} (h₀ : 0 ≤ y) (h₁ : y ≤ 1) := abs_le.1 (exp_bound (x := -y)
    (by rwa [abs_neg, abs_of_nonneg h₀]) (n := 4) (by norm_num))
  constructor
  · have h := (taylor (hy₀.trans hy₀₁) hy₁).1
    have hexp : exp (-y₁) ≤ (1 - u) ^ m :=
      (exp_le_exp.2 (neg_le_neg hy')).trans (exp_neg_mul_div_one_sub_le_one_sub_pow hu m)
    rw [abs_neg, abs_of_nonneg (hy₀.trans hy₀₁)] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · have h := (taylor hy₀ (hy₀₁.trans hy₁)).2
    have hexp : (1 - u) ^ m ≤ exp (-y₀) := by
      refine (pow_le_pow_left₀ hpos.le (one_sub_le_exp_neg u) m).trans ?_
      rw [← exp_natCast_mul, mul_neg]
      exact exp_le_exp.2 (neg_le_neg hy)
    rw [abs_neg, abs_of_nonneg hy₀] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith

/-- A lower bound for `(1 - u) ^ m` relative to `exp (-(m * u))`: the relative error is at most
`m * u ^ 2`. -/
theorem one_sub_mul_sq_mul_exp_neg_le_one_sub_pow {u : ℝ} (hu : u ≤ 1) (m : ℕ) :
    (1 - m * u ^ 2) * exp (-(m * u)) ≤ (1 - u) ^ m := by
  rcases le_or_gt 1 (m * u ^ 2) with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_nonneg _)).trans
      (pow_nonneg (by linarith) m)
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hsq : u ^ 2 ≤ 1 :=
    (le_mul_of_one_le_left (sq_nonneg u) (Nat.one_le_cast.2 hm)).trans h.le
  have hbase : (1 - u ^ 2) * exp (-u) ≤ 1 - u := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos u)]
    nlinarith [add_one_le_exp u]
  calc
    (1 - m * u ^ 2) * exp (-(m * u)) ≤ (1 - u ^ 2) ^ m * exp (-(m * u)) := by
      gcongr
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -u ^ 2) (by linarith) m
    _ = ((1 - u ^ 2) * exp (-u)) ^ m := by rw [mul_pow, ← exp_natCast_mul, mul_neg]
    _ ≤ (1 - u) ^ m :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (exp_nonneg _)) hbase m

/-- An upper bound for a power of `1 - u` whose exponent is lowered by `k`, with truncated
subtraction, relative to `exp (-(m * u))`. -/
theorem one_sub_pow_sub_le_exp_mul_exp_neg {u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) (m k : ℕ) :
    (1 - u) ^ (m - k) ≤ exp (k * u) * exp (-(m * u)) := by
  have hmk : (m : ℝ) ≤ (m - k : ℕ) + k := by exact_mod_cast le_tsub_add
  calc
    (1 - u) ^ (m - k) ≤ exp (-u) ^ (m - k) :=
      pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg u) _
    _ = exp (-((m - k : ℕ) * u)) := by rw [← exp_natCast_mul, mul_neg]
    _ ≤ exp (k * u) * exp (-(m * u)) := by
      rw [← exp_add, exp_le_exp]
      nlinarith

/-- An upper bound, in terms of `m * u`, for the probability
`(1 - u) ^ (m - 1) + (m - 1) * u * (1 - u) ^ (m - 2)` of at most one success in `m - 1` independent
trials of probability `u`. The exponents are natural numbers, with truncated subtraction. -/
theorem one_sub_pow_add_mul_one_sub_pow_le_mul_exp_neg {u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) (m : ℕ) :
    (1 - u) ^ (m - 1) + ((m : ℝ) - 1) * u * (1 - u) ^ (m - 2) ≤
      (exp u + exp (2 * u) * (m * u)) * exp (-(m * u)) := by
  have h₁ : (1 - u) ^ (m - 1) ≤ exp u * exp (-(m * u)) := by
    simpa using one_sub_pow_sub_le_exp_mul_exp_neg hu hu₁ m 1
  have h₂ : (1 - u) ^ (m - 2) ≤ exp (2 * u) * exp (-(m * u)) := by
    simpa using one_sub_pow_sub_le_exp_mul_exp_neg hu hu₁ m 2
  calc
    _ ≤ exp u * exp (-(m * u)) + m * u * (exp (2 * u) * exp (-(m * u))) := by
      gcongr
      linarith
    _ = _ := by ring

/-- The product `m * (1 - u) ^ (m - 1)` is close to `m * exp (-(m * u))`: the error is at most
`(2 * (m * u) + (m * u) ^ 2) * exp (-(m * u))`. -/
theorem abs_mul_one_sub_pow_sub_mul_exp_neg_le {u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) (m : ℕ) :
    |m * (1 - u) ^ (m - 1) - m * exp (-(m * u))| ≤
      (2 * (m * u) + (m * u) ^ 2) * exp (-(m * u)) := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hexp : exp u ≤ 1 + 2 * u := by
    have h := abs_exp_sub_one_le (x := u) (by rwa [abs_of_nonneg hu])
    rw [abs_of_nonneg hu] at h
    linarith [le_abs_self (exp u - 1)]
  have hup : (1 - u) ^ (m - 1) ≤ (1 + 2 * u) * exp (-(m * u)) :=
    (one_sub_pow_sub_le_exp_mul_exp_neg hu hu₁ m 1).trans <| by
      gcongr
      simpa using hexp
  have hlow : (1 - m * u ^ 2) * exp (-(m * u)) ≤ (1 - u) ^ (m - 1) :=
    (one_sub_mul_sq_mul_exp_neg_le_one_sub_pow hu₁ m).trans
      (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le m 1))
  have hup' := mul_le_mul_of_nonneg_left hup hm
  have hlow' := mul_le_mul_of_nonneg_left hlow hm
  have h₁ : 0 ≤ m * u * exp (-(m * u)) := by positivity
  have h₂ : 0 ≤ (m * u) ^ 2 * exp (-(m * u)) := by positivity
  rw [abs_le]
  constructor <;> linarith

end Real
