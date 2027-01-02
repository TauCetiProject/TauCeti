/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Two-sided bounds for `log (1 + 1 / a)`

For `a > 0` write `y = 1 / (2 a + 1)`. Mathlib's series
`log (1 + a⁻¹) = Σ_{k ≥ 0} 2 y^{2k+1} / (2k + 1)` (`Real.hasSum_log_one_add_inv`) has nonnegative
terms, which gives elementary bounds:

* keeping its first two terms, `2 y + 2 y³ / 3 ≤ log (1 + a⁻¹)`;
* replacing the factors `1 / (2k + 1)` of the terms with `k ≥ n` by `1 / (2n + 1)`, which leaves a
  geometric series,
  `log (1 + a⁻¹) ≤ Σ_{k < n} 2 y^{2k+1} / (2k + 1) + 2 y^{2n+1} / ((2n + 1) (1 - y²))`.

Without any exact term (`n = 0`) the upper bound is
`log (1 + a⁻¹) ≤ 2 y / (1 - y²) = (2a + 1) / (2a (a + 1))`. For a natural number `a` this is the
trapezoidal rule for `∫_a^{a+1} dt / t`, and the lower bound agrees with `log (1 + 1 / a)` up to
`O(a⁻⁵)`. Summed over `a`, they give two-sided bounds of the right order `1 / (2a)` for
`harmonic a - log a - γ`.

With one exact term (`n = 1`) it is the sharper bound
`log (1 + a⁻¹) ≤ 2 y + 2 y³ / (3 (1 - y²))`. Its leading term `2 y = 1 / (a + 1/2)` is the midpoint
rule for `∫_a^{a+1} dt / t`.

## Main results

* `Real.log_one_add_inv_le_sum_range_add`: the upper bound after `n` terms, for `a ≥ 0`.
* `Real.log_one_add_inv_le`: `log (1 + a⁻¹) ≤ (2a + 1) / (2a (a + 1))` for `a ≥ 0`.
* `Real.log_one_add_inv_le_two_div_add`:
  `log (1 + a⁻¹) ≤ 2 / (2a + 1) + 1 / (6a (a + 1) (2a + 1))` for `a ≥ 0`.
* `Real.two_div_add_two_div_le_log_one_add_inv`:
  `2 / (2a + 1) + 2 / (3 (2a + 1)³) ≤ log (1 + a⁻¹)` for `a > 0`.
* `Real.two_mul_sub_one_div_add_one_le_log`: `2 (x - 1) / (x + 1) ≤ log x` for `x ≥ 1`, the
  leading term of the same series written in `x = 1 + a⁻¹`.
-/

public section

namespace Real

/-- The series for `log (1 + 1 / a)` truncated after `n` terms, with a geometric bound on the
remainder: for `a ≥ 0` and `y = 1 / (2a + 1)`, `log (1 + 1 / a)` is at most
`∑_{k < n} 2 y^{2k+1} / (2k + 1) + 2 y^{2n+1} / ((2n + 1) (1 - y²))`. At `a = 0` the left side and
the last term are zero by convention. -/
theorem log_one_add_inv_le_sum_range_add {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    log (1 + a⁻¹) ≤
      ∑ k ∈ Finset.range n, 2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) +
        2 * (1 / (2 * a + 1)) ^ (2 * n + 1) / ((2 * n + 1) * (1 - (1 / (2 * a + 1)) ^ 2)) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using Finset.sum_nonneg fun k _ ↦ by positivity
  set y : ℝ := 1 / (2 * a + 1) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by positivity)]; linarith
  have hy2 : y ^ 2 < 1 := by nlinarith
  have hs := (hasSum_nat_add_iff' n).2 (hasSum_log_one_add_inv ha)
  have hg := (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left
    (2 * (1 / (2 * (n : ℝ) + 1)) * y ^ (2 * n + 1))
  have hle := hasSum_le (fun k : ℕ ↦ ?_) hs hg
  · rw [sub_le_iff_le_add'] at hle
    refine hle.trans_eq ?_
    rw [div_mul_eq_div_div]
    ring
  · rw [← hy]
    calc 2 * (1 / (2 * ((k + n : ℕ) : ℝ) + 1)) * y ^ (2 * (k + n) + 1)
        ≤ 2 * (1 / (2 * (n : ℝ) + 1)) * y ^ (2 * (k + n) + 1) := by
          gcongr
          exact n.le_add_left k
      _ = 2 * (1 / (2 * (n : ℝ) + 1)) * y ^ (2 * n + 1) * (y ^ 2) ^ k := by ring

/-- The denominator `1 - y²` of the geometric bound, for `y = 1 / (2a + 1)`. -/
private lemma one_sub_one_div_two_mul_add_one_sq {a : ℝ} (ha : 0 < a) :
    1 - (1 / (2 * a + 1)) ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2 := by
  field_simp
  ring

/-- The trapezoidal upper bound: for `a ≥ 0`, `log (1 + 1 / a) ≤ (2a + 1) / (2a (a + 1))`. At
`a = 0` both sides are zero by convention. -/
theorem log_one_add_inv_le {a : ℝ} (ha : 0 ≤ a) :
    log (1 + a⁻¹) ≤ (2 * a + 1) / (2 * a * (a + 1)) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  refine (log_one_add_inv_le_sum_range_add ha.le 0).trans_eq ?_
  rw [one_sub_one_div_two_mul_add_one_sq ha]
  norm_num
  field_simp
  norm_num

/-- The midpoint upper bound: for `a ≥ 0`,
`log (1 + 1 / a) ≤ 2 / (2a + 1) + 1 / (6a (a + 1) (2a + 1))`. It keeps the leading term
`2 / (2a + 1)` of the series exactly and bounds the remaining terms by a geometric series. At
`a = 0` it reads `0 ≤ 2`. -/
theorem log_one_add_inv_le_two_div_add {a : ℝ} (ha : 0 ≤ a) :
    log (1 + a⁻¹) ≤ 2 / (2 * a + 1) + 1 / (6 * a * (a + 1) * (2 * a + 1)) := by
  rcases ha.eq_or_lt with rfl | ha
  · norm_num
  refine (log_one_add_inv_le_sum_range_add ha.le 1).trans_eq ?_
  rw [one_sub_one_div_two_mul_add_one_sq ha, Finset.sum_range_one]
  norm_num
  field_simp
  ring

/-- The first two terms of the series for `log (1 + 1 / a)`: for `a > 0`,
`2 / (2a + 1) + 2 / (3 (2a + 1)³) ≤ log (1 + 1 / a)`. -/
theorem two_div_add_two_div_le_log_one_add_inv {a : ℝ} (ha : 0 < a) :
    2 / (2 * a + 1) + 2 / (3 * (2 * a + 1) ^ 3) ≤ log (1 + a⁻¹) := by
  have h := sum_le_hasSum (Finset.range 2) (fun k _ ↦ by positivity) (hasSum_log_one_add_inv ha)
  refine le_of_eq_of_le ?_ h
  have h1 : (2 * a + 1) ≠ 0 := by positivity
  norm_num [Finset.sum_range_succ]
  field_simp

/-- The first term of the logarithmic series: for `x ≥ 1`, `2 (x - 1) / (x + 1) ≤ log x`. -/
theorem two_mul_sub_one_div_add_one_le_log {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ log x := by
  have h := sum_range_le_log_div (x := (x - 1) / (x + 1)) (div_nonneg (by linarith) (by linarith))
    (by rw [div_lt_one (by linarith)]; linarith) 1
  have heq : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by
    field_simp
    ring
  rw [heq, Finset.sum_range_one] at h
  norm_num at h
  rw [mul_div_assoc]
  linarith

end Real
