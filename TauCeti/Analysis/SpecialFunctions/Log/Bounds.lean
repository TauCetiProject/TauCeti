/-
Copyright (c) 2026 Matteo Cipollina, The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Data.Nat.Sqrt

/-!
# Elementary bounds for the real logarithm

From `log x ≤ x - 1` for `x > 0` (`Real.log_le_sub_one_of_pos`) applied at `x = 2`, `x / 2`, and
`η * x`, one obtains `log 4 = 2 log 2 ≤ 2`, `log x / x ≤ 1 / 2` for every real `x ≥ 0` (holding at
`x = 0` via `0 / 0 = 0`), and the scaled tangent-line bound `log x ≤ η * x - log η - 1` for every
`x > 0` and slope `η > 0`. The first compares explicit prime-counting constants involving `log 4`
with rational constants, the second bounds the contribution `log p / p` of a single prime at a
real cutoff `x` when passing between inclusive and strict prime sums, and the third bounds
logarithmic growth linearly with arbitrarily small slope `η`. Conversely, `e < 3` yields
`1 < log x` for every `x ≥ 3` (`Real.one_lt_log_of_three_le`). From `e² < (3 / 2) ^ 5`
(Mathlib's `Real.exp_one_lt_d9`) one obtains `log (3 / 2) > 2 / 5`
(`Real.two_fifths_lt_log_three_halves`), which locates the zero of the unoffset logarithmic
integral below `3 / 2`.

This file also records the explicit decimal lower bound `0.4054 < log (3 / 2)` and the numerical
enclosure `-0.366513 ≤ log (log 2) ≤ -0.366512` for the iterated logarithm at `2`, used in
logarithmic-integral estimates.

Near `1` from below, `|log x| ≤ 2 (1 - x)` for `1 / 2 ≤ x ≤ 1`
(`Real.abs_log_le_two_mul_one_sub`), which turns exponential decay of `1 - x` into exponential
decay of `log x`, as for the modulus `|α|²` of a section tending to one. For every `x ≤ 1` the
truncation `min (-log x) 1` obeys the same bound (`Real.min_neg_log_one_le_two_mul_one_sub`),
which compares the truncated logarithm of `|α|²` with the defect `1 - |α|²`.

`Real.neg_log_le_sqrt_two_div` bounds `-log x` by `sqrt (2 / x)` for every `x ≥ 0`,
including the totalized value at zero. `Real.posLog_le_sqrt_two_mul_abs` bounds
`posLog x` by `sqrt (2 * |x|)` for every real `x`.
Applied to reciprocal distances, these inequalities dominate logarithmic singularities by
inverse-square-root kernels. Their integrals control dyadic averages and the choice of circles
in Hadamard minimum-modulus estimates.

`Real.sq_log_mul_exp_one_le_sixteen_mul_sqrt` squares `e y ≤ exp y` (`Real.exp_one_mul_le_exp`)
at `y = log x / 4`: since `L² e^{−L/2}` peaks at `L = 4` with value `16 / e²`, the square of the
logarithm is at most `16 √x / e²` for `x ≥ 1`. This bounds the prime powers that are not primes
in explicit prime-counting estimates.

In the other direction, a small logarithm bounds a power from above: if `log z ≤ L` and
`n L ≤ ε` with `0 ≤ ε ≤ 1 / 2`, then `z^n ≤ 1 + 2 ε` for every real `z`
(`TauCeti.pow_le_one_add_two_mul_of_log_le`), since `z^n ≤ |z^n| ≤ exp (n log z)`
(`Real.abs_rpow_le_exp_log_mul`) and `exp ε ≤ 1 / (1 - ε) ≤ 1 + 2 ε`. This bounds the powers
`ζ(s)^n` of a zeta function whose logarithm is bounded by an exponentially decaying function of
`s`.

At the stretched-exponential scale `a = x · exp (x ^ ε)`, the logarithm `log (2 a)` is
`log 2 + log x + x ^ ε`, and each term is at most `x ^ (1 + ε)` for `x ≥ 1` and `ε ≥ 0`, so
`log (2 a) ≤ 3 x ^ (1 + ε)` (`Real.log_two_mul_mul_exp_rpow_le`).

## Main results

* `Real.one_lt_log_of_three_le`: `1 < log x` for `3 ≤ x`.
* `Real.log_four_le_two`: `log 4 ≤ 2`.
* `Real.two_fifths_lt_log_three_halves`: `2 / 5 < log (3 / 2)`.
* `Real.log_div_self_le_half`: `log x / x ≤ 1 / 2` for every nonnegative real `x`.
* `Real.log_le_mul_sub_log_sub_one`: `log x ≤ η * x - log η - 1` for `x > 0` and `η > 0`.
* `TauCeti.lt_log_three_halves`: `0.4054 < log (3 / 2)`.
* `TauCeti.le_log_log_two` and `TauCeti.log_log_two_le`: `-0.366513 ≤ log (log 2) ≤ -0.366512`.
* `Real.abs_log_le_two_mul_one_sub`: `|log x| ≤ 2 (1 - x)` for `1 / 2 ≤ x ≤ 1`.
* `Real.min_neg_log_one_le_two_mul_one_sub`: `min (-log x) 1 ≤ 2 (1 - x)` for `x ≤ 1`.
* `Real.neg_log_le_sqrt_two_div`: `-log x ≤ sqrt (2 / x)` for every nonnegative real `x`.
* `Real.posLog_le_sqrt_two_mul_abs`: `posLog x ≤ sqrt (2 * |x|)` for every real `x`.
* `Real.sq_log_mul_exp_one_le_sixteen_mul_sqrt`: `(log x · e)² ≤ 16 √x` for `x ≥ 1`.
* `Real.mul_log_natCast_div_le_log_of_pow_le_mul_pow`: a logarithmic bound from a
  cross-multiplied comparison of natural powers.
* `TauCeti.pow_le_one_add_two_mul_of_log_le`: `z^n ≤ 1 + 2 ε` when `log z ≤ L`, `n L ≤ ε` and
  `0 ≤ ε ≤ 1 / 2`.
* `Real.log_sub_one_div_le_log`: `log a - 1 / m ≤ log m` for `0 ≤ m` and `0 ≤ a ≤ m + 1`.
* `TauCeti.pow_le_of_mul_log_le_log`: a natural power bound from a logarithmic comparison.
* `TauCeti.log_add_sub_log_le_log_one_add`: `log (T + r) - log T ≤ log (1 + r)` for `T ≥ 1` and
  `r ≥ 0`.
* `TauCeti.log_add_sub_log_le_two_mul_log`: `log (T + r) - log T ≤ 2 log r` for `T ≥ 1`, `r ≥ 0`
  and `log r ≥ 1`.
* `Real.log_two_mul_mul_exp_rpow_le`: `log (2 x exp (x ^ ε)) ≤ 3 x ^ (1 + ε)` for `x ≥ 1` and
  `ε ≥ 0`.
* `TauCeti.natSqrt_pred_add_one_lt_div_log`: `Nat.sqrt (n - 1) + 1 < n / (log (n + 1) + 1)` for
  `21 ≤ n`.
-/

public section

namespace Real

/-- For `x ≥ 3`, `1 < log x`. -/
theorem one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < log x :=
  (lt_log_iff_exp_lt (by linarith)).mpr (exp_one_lt_three.trans_le hx)

/-- The natural logarithm of `4` is at most `2`. -/
theorem log_four_le_two : log 4 ≤ 2 := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, log_pow]
  norm_num
  linarith [log_le_sub_one_of_pos zero_lt_two]

/-- `2 / 5 < log (3 / 2)`, from `e² < (3 / 2) ^ 5` and `e < 2.7182818286`. -/
theorem two_fifths_lt_log_three_halves : (2 / 5 : ℝ) < log (3 / 2) := by
  rw [lt_log_iff_exp_lt (by norm_num)]
  refine (pow_lt_pow_iff_left₀ (exp_pos _).le (by norm_num) (by norm_num : (5 : ℕ) ≠ 0)).1 ?_
  rw [← exp_natCast_mul, show ((5 : ℕ) : ℝ) * (2 / 5) = (2 : ℕ) * 1 by norm_num, exp_natCast_mul]
  have h := exp_one_lt_d9
  have h0 := (exp_pos 1).le
  nlinarith

/-- For every nonnegative real `x`, `log x / x ≤ 1 / 2` (holding at `x = 0` via `0 / 0 = 0`). -/
theorem log_div_self_le_half {x : ℝ} (hx : 0 ≤ x) : log x / x ≤ 1 / 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · norm_num
  have h := log_le_sub_one_of_pos (half_pos hx)
  rw [log_div hx.ne' two_ne_zero] at h
  rw [div_le_iff₀ hx]
  linarith [log_le_sub_one_of_pos zero_lt_two]

/-- For `x > 0` and any positive slope `η > 0`, `log x ≤ η * x - log η - 1`. This is the
tangent-line inequality `log (η * x) ≤ η * x - 1` rearranged for `log x`. -/
theorem log_le_mul_sub_log_sub_one {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    log x ≤ η * x - log η - 1 := by
  have h := log_le_sub_one_of_pos (mul_pos hη hx)
  rw [log_mul hη.ne' hx.ne'] at h
  linarith

/-- Near `1` from below the logarithm is controlled by the distance to `1`: for `1 / 2 ≤ x ≤ 1`,
`|log x| ≤ 2 (1 - x)`. -/
theorem abs_log_le_two_mul_one_sub {x : ℝ} (hx : 1 / 2 ≤ x) (hx₁ : x ≤ 1) :
    |log x| ≤ 2 * (1 - x) := by
  have hx₀ : 0 < x := by linarith
  -- `-log x = log x⁻¹ ≤ x⁻¹ - 1 = (1 - x) / x ≤ 2 (1 - x)`.
  have h := log_le_sub_one_of_pos (inv_pos.mpr hx₀)
  rw [log_inv, inv_eq_one_div, div_sub_one hx₀.ne', le_div_iff₀ hx₀] at h
  rw [abs_of_nonpos (log_nonpos hx₀.le hx₁)]
  nlinarith

/-- For every `x ≤ 1`, the truncation of `-log x` at height one is controlled by the distance
to `1`: `min (-log x) 1 ≤ 2 (1 - x)`. For `x ≤ 0` the right side is at least `2`. -/
theorem min_neg_log_one_le_two_mul_one_sub {x : ℝ} (hx₁ : x ≤ 1) :
    min (-log x) 1 ≤ 2 * (1 - x) := by
  rcases le_or_gt x 0 with hx | hx
  · linarith [min_le_right (-log x) 1]
  -- `1 - log x ≤ exp (-log x) = x⁻¹`, so `x (1 - log x) ≤ 1`.
  have hexp : x * (-log x + 1) ≤ 1 := by
    have h := add_one_le_exp (-log x)
    rw [exp_neg, exp_log hx] at h
    calc x * (-log x + 1) ≤ x * x⁻¹ := mul_le_mul_of_nonneg_left h hx.le
      _ = 1 := mul_inv_cancel₀ hx.ne'
  rcases le_total (-log x) 1 with h | h
  · -- `(1 - x) (1 - log x) ≥ -log x` and `1 - log x ≤ 2`.
    rw [min_eq_left h]
    nlinarith [mul_le_mul_of_nonneg_left (show -log x + 1 ≤ 2 by linarith)
      (sub_nonneg.2 hx₁)]
  · rw [min_eq_right h]
    nlinarith

/-- The negative logarithm is bounded by an inverse-square-root majorant on the nonnegative
half-line, including its totalized value at zero. -/
theorem neg_log_le_sqrt_two_div {x : ℝ} (hx : 0 ≤ x) :
    -Real.log x ≤ Real.sqrt (2 / x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  by_cases ht : 0 ≤ -Real.log x
  · have hmain : (-Real.log x) ^ 2 / 2 ≤ Real.exp (-Real.log x) := by
      simpa using Real.pow_div_factorial_le_exp (-Real.log x) ht 2
    have hexp : Real.exp (-Real.log x) = x⁻¹ := by
      simp [Real.exp_neg, Real.exp_log hx]
    have hsq : (-Real.log x) ^ 2 ≤ 2 / x := by
      rw [hexp] at hmain
      rw [div_eq_mul_inv]
      nlinarith [hmain]
    exact (Real.le_sqrt ht (div_nonneg (by norm_num) hx.le)).2 hsq
  · exact (lt_of_not_ge ht).le.trans (Real.sqrt_nonneg _)

/-- The positive logarithm is bounded by a square-root majorant, including zero. -/
theorem posLog_le_sqrt_two_mul_abs (x : ℝ) : Real.posLog x ≤ Real.sqrt (2 * |x|) := by
  rw [Real.posLog_apply]
  refine max_le (Real.sqrt_nonneg _) ?_
  simpa only [Real.log_inv, neg_neg, div_inv_eq_mul, Real.log_abs] using
    (neg_log_le_sqrt_two_div (inv_nonneg.mpr (abs_nonneg x)))

/-- For `x ≥ 1`, `(log x · e)² ≤ 16 √x`: the maximum of `L² e^{−L/2}` is `16/e²`, at `L = 4`. -/
theorem sq_log_mul_exp_one_le_sixteen_mul_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (log x * exp 1) ^ 2 ≤ 16 * √x := by
  have hsqrt : √x = exp (log x / 4) ^ 2 := by
    rw [sqrt_eq_iff_mul_self_eq_of_pos (by positivity), ← pow_add, ← exp_natCast_mul,
      show ((2 + 2 : ℕ) : ℝ) * (log x / 4) = log x by push_cast; ring, exp_log (by linarith)]
  have h := pow_le_pow_left₀ (by have := log_nonneg hx; positivity)
    (exp_one_mul_le_exp (x := log x / 4)) 2
  rw [hsqrt]
  nlinarith

/-- An upper bound on a power of a ratio of natural numbers gives a logarithmic bound
with any nonnegative coefficient at most the exponent, including when the ratio is zero. -/
theorem mul_log_natCast_div_le_log_of_pow_le_mul_pow {p q m N : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (ham : a ≤ m) (hpow : p ^ m ≤ N * q ^ m) :
    a * log ((p : ℝ) / q) ≤ log N := by
  by_cases hq : q = 0
  · simpa [hq] using log_natCast_nonneg N
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hq)
  by_cases h : 1 ≤ (p : ℝ) / q
  · have hratio : ((p : ℝ) / q) ^ m ≤ N := by
      rw [div_pow, div_le_iff₀ (pow_pos hq' _)]
      exact_mod_cast hpow
    calc
      _ ≤ (m : ℝ) * log ((p : ℝ) / q) := mul_le_mul_of_nonneg_right ham (log_nonneg h)
      _ = log (((p : ℝ) / q) ^ m) := (log_pow _ _).symm
      _ ≤ _ := log_le_log (pow_pos (zero_lt_one.trans_le h) _) hratio
  · exact (mul_nonpos_of_nonneg_of_nonpos ha
      (log_nonpos (div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q)) (le_of_not_ge h))).trans
      (log_natCast_nonneg N)

/-- The logarithm grows by at most `1 / m` over a step of length one: for `0 ≤ m` and
`0 ≤ a ≤ m + 1`, `log a - 1 / m ≤ log m`. At `m = 0` this reads `log a ≤ 0`. -/
theorem log_sub_one_div_le_log {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (h : a ≤ m + 1) :
    log a - 1 / m ≤ log m := by
  rcases hm.eq_or_lt with rfl | hm
  · simpa using log_nonpos ha (by linarith)
  rcases ha.eq_or_lt with rfl | ha
  · have h1 := one_sub_inv_le_log_of_pos hm
    rw [log_zero, one_div]
    linarith [inv_pos.2 hm]
  have h1 := log_le_sub_one_of_pos (div_pos ha hm)
  rw [log_div ha.ne' hm.ne'] at h1
  have h2 : a / m - 1 ≤ 1 / m := by
    rw [div_sub_one hm.ne', div_le_div_iff_of_pos_right hm]
    linarith
  linarith

/-- At the stretched-exponential scale `x * exp (x ^ ε)`, for `1 ≤ x` and `0 ≤ ε`, the logarithm of
twice the scale is at most `3 * x ^ (1 + ε)`: each of `log 2`, `log x` and `x ^ ε` is at most
`x ^ (1 + ε)`. -/
theorem log_two_mul_mul_exp_rpow_le {ε x : ℝ} (hε : 0 ≤ ε) (hx : 1 ≤ x) :
    log (2 * (x * exp (x ^ ε))) ≤ 3 * x ^ (1 + ε) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hy := one_le_rpow hx hε
  rw [log_mul two_ne_zero (by positivity), log_mul hx₀.ne' (exp_pos _).ne', log_exp,
    rpow_add hx₀, rpow_one]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    log_le_sub_one_of_pos hx₀,
    le_mul_of_one_le_right (zero_le_one.trans hx) hy,
    le_mul_of_one_le_left (zero_le_one.trans hy) hx,
    one_le_mul_of_one_le_of_one_le hx hy]

end Real

namespace TauCeti

open _root_.Real

/-- Shifting by `r ≥ 0` raises the logarithm of `T ≥ 1` by at most `log (1 + r)`:
`log (T + r) - log T ≤ log (1 + r)`, since `T + r ≤ T (1 + r)`. -/
theorem log_add_sub_log_le_log_one_add {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) :
    log (T + r) - log T ≤ log (1 + r) := by
  have hT0 : 0 < T := one_pos.trans_le hT
  rw [sub_le_iff_le_add, ← log_mul (by positivity) hT0.ne']
  exact log_le_log (by positivity) (by nlinarith)

/-- For `T ≥ 1`, `r ≥ 0` and `log r ≥ 1`,
`log (T + r) - log T ≤ log (1 + r) ≤ log r + log 2 ≤ 2 log r`, as `log 2 < 1`. -/
theorem log_add_sub_log_le_two_mul_log {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) (hlog : 1 ≤ log r) :
    log (T + r) - log T ≤ 2 * log r := by
  have h := log_one_add_le_posLog (x := r)
  rw [posLog_apply, max_eq_right (by linarith)] at h
  linarith [log_add_sub_log_le_log_one_add hT hr, log_lt_sub_one_of_pos two_pos (by norm_num)]

/-- **A power with a small logarithm is at most `1 + 2 ε`.** For every real `z`, if `log z ≤ L`
and `n L ≤ ε` with `0 ≤ ε ≤ 1 / 2`, then `z^n ≤ 1 + 2 ε`. -/
theorem pow_le_one_add_two_mul_of_log_le {z L ε : ℝ} {n : ℕ} (hzL : log z ≤ L) (hL : n * L ≤ ε)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) : z ^ n ≤ 1 + 2 * ε := by
  have h := abs_rpow_le_exp_log_mul z n
  rw [rpow_natCast, mul_comm] at h
  -- `z ^ n ≤ |z ^ n| ≤ exp (n log z) ≤ exp ε ≤ 1 / (1 - ε) ≤ 1 + 2 ε`.
  calc z ^ n ≤ exp (n * log z) := (le_abs_self _).trans h
    _ ≤ exp ε := exp_le_exp.2 ((mul_le_mul_of_nonneg_left hzL (Nat.cast_nonneg n)).trans hL)
    _ ≤ 1 / (1 - ε) := exp_bound_div_one_sub_of_interval hε0 (by linarith)
    _ ≤ 1 + 2 * ε := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg hε0 (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)]

/-- If `1 < b` and `0 < m`, a lower bound `m * log b ≤ log N` implies `b ^ m ≤ N` over the
naturals. The logarithmic bound itself forces `N` to be positive. -/
theorem pow_le_of_mul_log_le_log {b N m : ℕ} (hb : 1 < b) (hm : 0 < m)
    (hN : m * log b ≤ log N) : b ^ m ≤ N := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hpos : 0 < (m : ℝ) * log b := mul_pos (Nat.cast_pos.mpr hm) (log_pos hb')
  have hN' := (log_pos_iff (Nat.cast_nonneg N)).mp (hpos.trans_le hN)
  exact_mod_cast (pow_le_iff_le_log (zero_lt_one.trans hb') (zero_lt_one.trans hN')).mpr hN

/-- Explicit decimal lower bound `0.4054 < log (3 / 2)`. -/
theorem lt_log_three_halves : (0.4054 : ℝ) < log (3 / 2) := by
  rw [lt_log_iff_exp_lt (by norm_num)]
  have hb := exp_bound' (x := (0.4054 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  norm_num at hb ⊢
  linarith

/-- Lower bound `-0.366513 ≤ log (log 2)`. -/
theorem le_log_log_two : (-0.366513 : ℝ) ≤ log (log 2) := by
  rw [le_log_iff_exp_le (log_pos one_lt_two), exp_neg]
  refine (inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 0.6931471803) ?_).trans log_two_gt_d9.le
  refine le_trans ?_ (sum_le_exp_of_nonneg (x := (0.366513 : ℝ)) (by norm_num) 8)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  norm_num

/-- Upper bound `log (log 2) ≤ -0.366512`. -/
theorem log_log_two_le : log (log 2) ≤ -0.366512 := by
  rw [log_le_iff_le_exp (log_pos one_lt_two), exp_neg]
  refine log_two_lt_d9.le.trans (le_inv_of_le_inv₀ (exp_pos _) ?_)
  have hb := exp_bound' (x := (0.366512 : ℝ)) (by norm_num) (by norm_num) (n := 8) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  norm_num at hb
  linarith

private lemma nat_add_one_lt_exp_of_natSqrt_ge_eight {n : ℕ}
    (hr₀ : 8 ≤ Nat.sqrt (n - 1) + 1) :
    (n : ℝ) + 1 < exp ((n : ℝ) / ((Nat.sqrt (n - 1) + 1 : ℕ) : ℝ) - 1) := by
  set r₀ : ℕ := Nat.sqrt (n - 1) + 1
  set y : ℝ := (n : ℝ) / (r₀ : ℝ) - 1
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by positivity
  have hsq1 : (r₀ - 1) ^ 2 + 1 ≤ n := by
    have h7 : 7 ≤ Nat.sqrt (n - 1) := by omega
    have hle : (Nat.sqrt (n - 1)) ^ 2 ≤ n - 1 := by
      simpa [Nat.pow_two] using Nat.sqrt_le (n - 1)
    have hr1 : r₀ - 1 = Nat.sqrt (n - 1) := by simp [r₀]
    have hpos : 0 < n - 1 := by nlinarith
    rw [hr1]
    omega
  have hsq2 : n ≤ r₀ ^ 2 := Nat.le_sqrt_pred_add_one_sq n
  have hy_lower : (r₀ : ℝ) - 3 ≤ y := by
    have hsq : ((r₀ : ℝ) - 1) ^ 2 + 1 ≤ (n : ℝ) := by
      have hsq' : ((r₀ - 1 : ℕ) : ℝ) ^ 2 + 1 ≤ (n : ℝ) := by exact_mod_cast hsq1
      rwa [Nat.cast_sub (by omega : 1 ≤ r₀), Nat.cast_one] at hsq'
    dsimp [y]
    rw [le_sub_iff_add_le, le_div_iff₀ hr₀_pos]
    nlinarith
  have hy5 : (5 : ℝ) ≤ y := by
    have : (8 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
    linarith
  have htay := sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ y) 5
  have hn_upper : (n : ℝ) + 1 ≤ (y + 3) ^ 2 + 1 := by
    have h1 : (n : ℝ) + 1 ≤ (r₀ : ℝ) ^ 2 + 1 := by exact_mod_cast (by omega : n + 1 ≤ r₀ ^ 2 + 1)
    nlinarith
  set t : ℝ := y - 5
  have hy_eq : y = t + 5 := by dsimp [t]; ring
  have hstrict : (y + 3) ^ 2 + 1 < ∑ k ∈ Finset.range 5, y ^ k / (k.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    rw [hy_eq]
    norm_num
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  linarith

private lemma nat_add_one_lt_exp_of_endpoint {r₀ m n : ℕ} (hr₀_pos : 0 < r₀)
    (hm_ge : r₀ ≤ m + 1) (hmn : m ≤ n)
    (hm_nonneg : 0 ≤ (m : ℝ) / (r₀ : ℝ) - 1)
    (hm_poly : (m : ℝ) + 1 < ∑ k ∈ Finset.range 8,
      ((m : ℝ) / (r₀ : ℝ) - 1) ^ k / (k.factorial : ℝ)) :
    (n : ℝ) + 1 < exp ((n : ℝ) / (r₀ : ℝ) - 1) := by
  have hm_exp : (m : ℝ) + 1 < exp ((m : ℝ) / (r₀ : ℝ) - 1) :=
    hm_poly.trans_le (sum_le_exp_of_nonneg hm_nonneg 8)
  have hm_log : log ((m : ℝ) + 1) < (m : ℝ) / (r₀ : ℝ) - 1 :=
    (log_lt_iff_lt_exp (by positivity)).mpr hm_exp
  have hdiv_le : log (((n : ℝ) + 1) / ((m : ℝ) + 1)) ≤
      ((n : ℝ) + 1) / ((m : ℝ) + 1) - 1 :=
    log_le_sub_one_of_pos (by positivity)
  rw [log_div (by positivity) (by positivity)] at hdiv_le
  have hdiff_le : ((n : ℝ) + 1) / ((m : ℝ) + 1) - 1 ≤ ((n : ℝ) - (m : ℝ)) / (r₀ : ℝ) := by
    have heq : ((n : ℝ) + 1) / ((m : ℝ) + 1) - 1 = ((n : ℝ) - (m : ℝ)) / ((m : ℝ) + 1) := by
      field_simp; ring
    rw [heq]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast hmn))
      (by positivity) (by exact_mod_cast hm_ge)
  have hlog_n : log ((n : ℝ) + 1) < (n : ℝ) / (r₀ : ℝ) - 1 := by
    have hr : ((m : ℝ) / (r₀ : ℝ) - 1) + ((n : ℝ) - (m : ℝ)) / (r₀ : ℝ) =
        (n : ℝ) / (r₀ : ℝ) - 1 := by
      ring
    linarith
  exact (log_lt_iff_lt_exp (by positivity)).mp hlog_n

private lemma nat_add_one_lt_exp_of_natSqrt_lt_eight {n : ℕ} (hn : 21 ≤ n)
    (hr₀ : Nat.sqrt (n - 1) + 1 < 8) :
    (n : ℝ) + 1 < exp ((n : ℝ) / ((Nat.sqrt (n - 1) + 1 : ℕ) : ℝ) - 1) := by
  set r₀ : ℕ := Nat.sqrt (n - 1) + 1
  have hsq1 : (r₀ - 1) ^ 2 ≤ n - 1 := by
    have hr1 : r₀ - 1 = Nat.sqrt (n - 1) := by simp [r₀]
    rw [hr1, Nat.pow_two]; exact Nat.sqrt_le (n - 1)
  have hr₀_ge : 5 ≤ r₀ := by
    have : 4 ≤ Nat.sqrt (n - 1) := Nat.le_sqrt.mpr (by omega)
    omega
  rcases (by omega : r₀ = 5 ∨ r₀ = 6 ∨ r₀ = 7) with h5 | h6 | h7
  · rw [h5] at hsq1 ⊢
    exact nat_add_one_lt_exp_of_endpoint (r₀ := 5) (m := 21) (by omega) (by omega) hn
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · rw [h6] at hsq1 ⊢
    exact nat_add_one_lt_exp_of_endpoint (r₀ := 6) (m := 26) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · rw [h7] at hsq1 ⊢
    exact nat_add_one_lt_exp_of_endpoint (r₀ := 7) (m := 37) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- For `21 ≤ n`, `Nat.sqrt (n - 1) + 1 < n / (log (n + 1) + 1)`. -/
theorem natSqrt_pred_add_one_lt_div_log {n : ℕ} (hn : 21 ≤ n) :
    ((Nat.sqrt (n - 1) + 1 : ℕ) : ℝ) < (n : ℝ) / (log ((n : ℝ) + 1) + 1) := by
  set r₀ : ℕ := Nat.sqrt (n - 1) + 1
  have hexp : (n : ℝ) + 1 < exp ((n : ℝ) / (r₀ : ℝ) - 1) := by
    rcases lt_or_ge r₀ 8 with hr₀_lt | hr₀_ge8
    · exact nat_add_one_lt_exp_of_natSqrt_lt_eight hn hr₀_lt
    · exact nat_add_one_lt_exp_of_natSqrt_ge_eight hr₀_ge8
  have hlog_lt : log ((n : ℝ) + 1) < (n : ℝ) / (r₀ : ℝ) - 1 :=
    (log_lt_iff_lt_exp (by positivity)).mpr hexp
  have hlogpos : 0 < log ((n : ℝ) + 1) + 1 := by
    have : (1 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 1 < n + 1)
    linarith [log_pos this]
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by positivity
  rw [lt_div_iff₀ hlogpos]
  have hmul : (r₀ : ℝ) * (log ((n : ℝ) + 1) + 1) < (r₀ : ℝ) * ((n : ℝ) / (r₀ : ℝ)) :=
    mul_lt_mul_of_pos_left (by linarith) hr₀_pos
  rwa [mul_div_cancel₀ _ hr₀_pos.ne'] at hmul

end TauCeti
