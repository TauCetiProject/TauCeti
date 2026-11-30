/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Elementary bounds on `-log (1 - x)`

This file bounds the quadratic remainder `-log (1 - x) - x`, then specializes the estimate to
`x = y ^ (-s)`. The sharp factor `2` in the denominator comes from reading Mathlib's complex
logarithm bound along the reals. It also records the coarser estimates
`-log (1 - x) ≤ x + 2 x ^ 2 ≤ 2 x` for `0 ≤ x ≤ 1/2`, and the real series `∑ xⁿ / n = -log (1 - x)`
together with its exact domain of summability and truncated power-series remainder bounds.

The logarithmic Schwarz bound and its seminormed-ring extensions control products
of two elements in the open unit ball.

## Main results

* `Real.neg_log_one_sub_sub_pos` and `Real.neg_log_one_sub_sub_le`: for nonzero `x < 1` the
  remainder is strictly positive, and for `0 ≤ x < 1` it is at most `x² / (2 (1 - x))`.
* `Real.neg_log_one_sub_rpow_sub_le_div`: for `2 ≤ y` and `0 < s`, it is at most
  `y ^ (-2s) / (2 (1 - 2 ^ (-s)))`.
* `Real.neg_log_one_sub_rpow_sub_le` and `Real.neg_log_one_sub_inv_sub_inv_le`: for `2 ≤ y` and
  `1 ≤ s`, it is at most `y⁻²` (in particular `-log (1 - x⁻¹) - x⁻¹ ≤ (x ^ 2)⁻¹` for `2 ≤ x`).
* `Real.neg_log_one_sub_le_add_two_mul_sq`: for `x ≤ 1/2`, `-log (1 - x)` is at most
  `x + 2 x ^ 2`.
* `Real.neg_log_one_sub_le_two_mul`: for `0 ≤ x ≤ 1/2`, `-log (1 - x)` is at most `2 x`.
* `Real.log_one_sub_neg`: `log (1 - x) < 0` for `0 < x < 1`.
* `Real.neg_log_one_sub_nonneg`: `0 ≤ -log (1 - x)` for `0 ≤ x ≤ 1`.
* `Real.neg_log_one_sub_le_iff`: for `x < 1`, `-log (1 - x) ≤ c ↔ x ≤ 1 - exp (-c)`.
* `Real.hasSum_pow_div_natCast` and `Real.summable_pow_div_natCast_iff`: the series
  `∑ xⁿ / n` sums to `-log (1 - x)` for `|x| < 1` and is summable exactly there.
* `Real.neg_log_one_sub_sub_sum_Icc_nonneg`, `Real.abs_neg_log_one_sub_sub_sum_Icc_le`,
  `Real.neg_log_one_sub_inv_sub_sum_Icc_nonneg`, and `Real.neg_log_one_sub_inv_sub_sum_Icc_le`:
  nonnegativity and geometric upper bounds for the truncated power-series remainder of
  `-log (1 - x)` and `-log (1 - x⁻¹)`.
* `TauCeti.abs_log_mul_one_sub_sub_le`: scaled Taylor remainder bound for `log (c * (1 - u))` when
  `c > 0` and `|u| < 1`.
* `Complex.norm_neg_log_one_sub_sub_le`: for complex `z` with `‖z‖ ≤ 1/2`, the remainder
  `-log (1 - z) - z` has norm at most `‖z‖ ^ 2`.

* `Real.neg_log_one_sub_mul_le_sqrt_mul_sqrt`: for `|a|, |b| < 1`, `-log (1 - a * b)`
  is at most `√(-log (1 - a²)) * √(-log (1 - b²))`.
* `TauCeti.abs_log_norm_one_add_le_neg_log_one_sub_norm` and
  `TauCeti.abs_log_norm_one_add_mul_le_sqrt_mul_sqrt`: bounds for `|log ‖1 + w‖|`
  in a seminormed additive group with a unit-norm `1`, and the product bound for `w = a * b`
  in a seminormed ring with `‖1‖ = 1`.

## References

The shape of `Real.neg_log_one_sub_sub_le` follows the private declaration
`neg_log_one_sub_sub_le` in `CebotarevDensity/Density.lean` of
[CBirkbeck/chebotarev-density](https://github.com/CBirkbeck/chebotarev-density) (Apache-2.0,
C. Birkbeck and R. Brasca), commit `8575c9df1ae0a61120ab5c964c7911414254bec7`. The sharper
constant here comes from Mathlib's `Complex.norm_log_one_sub_inv_sub_self_le`.
-/

public section

namespace Real

/-- The quadratic remainder of `-log (1 - x)` is nonnegative for `x < 1`. -/
theorem neg_log_one_sub_sub_nonneg {x : ℝ} (hx1 : x < 1) :
    0 ≤ -log (1 - x) - x := by
  linarith [log_le_sub_one_of_pos (sub_pos.mpr hx1)]

/-- The quadratic remainder of `-log (1 - x)` is strictly positive for nonzero `x < 1`. -/
theorem neg_log_one_sub_sub_pos {x : ℝ} (hx0 : x ≠ 0) (hx1 : x < 1) :
    0 < -log (1 - x) - x := by
  linarith [log_lt_sub_one_of_pos (sub_pos.mpr hx1) (by simp [hx0])]

/-- The quadratic remainder of `-log (1 - x)` is at most `x² / (2 (1 - x))` for
`0 ≤ x < 1`. This is Mathlib's complex logarithm bound read along the reals. -/
theorem neg_log_one_sub_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -log (1 - x) - x ≤ x ^ 2 / (2 * (1 - x)) := by
  have hpos : (0 : ℝ) < 1 - x := by linarith
  have hnx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, norm_of_nonneg hx0]
  have hz : ‖(x : ℂ)‖ < 1 := by rw [hnx]; exact hx1
  -- `1 - x` is a positive real, so the whole real-to-complex passage is the single conditional
  -- rewrite `Complex.ofReal_log`; `push_cast` and `ring` absorb the remaining coercions, so the
  -- step does not depend on the order in which the casts are unfolded.
  have hcast : Complex.log (1 - (x : ℂ))⁻¹ - (x : ℂ) = ((-log (1 - x) - x : ℝ) : ℂ) := by
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_inv,
      ← Complex.ofReal_log (inv_pos.mpr hpos).le]
    push_cast [log_inv]
    ring
  calc
    -log (1 - x) - x ≤ |(-log (1 - x) - x)| := le_abs_self _
    _ = ‖Complex.log (1 - (x : ℂ))⁻¹ - (x : ℂ)‖ := by
      rw [hcast, Complex.norm_real, norm_eq_abs]
    _ ≤ ‖(x : ℂ)‖ ^ 2 * (1 - ‖(x : ℂ)‖)⁻¹ / 2 :=
      Complex.norm_log_one_sub_inv_sub_self_le hz
    _ = x ^ 2 / (2 * (1 - x)) := by rw [hnx]; field_simp

/-- For `1 < y` and `0 < s`, the quadratic remainder of `-log (1 - y ^ (-s))` is
nonnegative. -/
theorem neg_log_one_sub_rpow_sub_nonneg {y s : ℝ} (hy : 1 < y) (hs : 0 < s) :
    0 ≤ -log (1 - y ^ (-s)) - y ^ (-s) :=
  neg_log_one_sub_sub_nonneg (rpow_lt_one_of_one_lt_of_neg hy (by linarith))

/-- For `2 ≤ y` and `0 < s`, the quadratic remainder of `-log (1 - y ^ (-s))` is bounded by
`y ^ (-2s) / (2 (1 - 2 ^ (-s)))`. -/
theorem neg_log_one_sub_rpow_sub_le_div {y s : ℝ} (hy : 2 ≤ y) (hs : 0 < s) :
    -log (1 - y ^ (-s)) - y ^ (-s) ≤
      y ^ (-(2 * s)) / (2 * (1 - (2 : ℝ) ^ (-s))) := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hxle : y ^ (-s) ≤ (2 : ℝ) ^ (-s) :=
    rpow_le_rpow_of_nonpos two_pos hy (by linarith)
  have h2lt : (2 : ℝ) ^ (-s) < 1 :=
    rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  calc
    -log (1 - y ^ (-s)) - y ^ (-s) ≤
        (y ^ (-s)) ^ 2 / (2 * (1 - y ^ (-s))) :=
      neg_log_one_sub_sub_le (rpow_nonneg hy0.le _) (hxle.trans_lt h2lt)
    _ ≤ (y ^ (-s)) ^ 2 / (2 * (1 - (2 : ℝ) ^ (-s))) := by
      gcongr
    _ = y ^ (-(2 * s)) / (2 * (1 - (2 : ℝ) ^ (-s))) := by
      rw [pow_two, ← rpow_add hy0, ← two_mul, mul_neg]

/-- For `2 ≤ y` and `1 ≤ s`, the quadratic remainder of `-log (1 - y ^ (-s))` is at most
`y⁻²`. -/
theorem neg_log_one_sub_rpow_sub_le {y s : ℝ} (hy : 2 ≤ y) (hs : 1 ≤ s) :
    -log (1 - y ^ (-s)) - y ^ (-s) ≤ y ^ (-(2 : ℝ)) := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hxhalf : y ^ (-s) ≤ 1 / 2 := rpow_neg_le_half hy hs
  calc
    -log (1 - y ^ (-s)) - y ^ (-s) ≤ (y ^ (-s)) ^ 2 / (2 * (1 - y ^ (-s))) :=
      neg_log_one_sub_sub_le (rpow_nonneg hy0.le _) (by linarith)
    _ ≤ (y ^ (-s)) ^ 2 := div_le_self (sq_nonneg _) (by linarith)
    _ = y ^ (-(2 * s)) := by rw [pow_two, ← rpow_add hy0, ← two_mul, mul_neg]
    _ ≤ y ^ (-(2 : ℝ)) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- For `1 < x`, the quadratic remainder `-log (1 - x⁻¹) - x⁻¹` is strictly positive. -/
theorem neg_log_one_sub_inv_sub_inv_pos {x : ℝ} (hx : 1 < x) :
    0 < -log (1 - x⁻¹) - x⁻¹ :=
  neg_log_one_sub_sub_pos (inv_ne_zero (zero_lt_one.trans hx).ne') (inv_lt_one_of_one_lt₀ hx)

/-- For `2 ≤ x`, the quadratic remainder `-log (1 - x⁻¹) - x⁻¹` is at most `(x ^ 2)⁻¹`. -/
theorem neg_log_one_sub_inv_sub_inv_le {x : ℝ} (hx : 2 ≤ x) :
    -log (1 - x⁻¹) - x⁻¹ ≤ (x ^ 2)⁻¹ := by
  have h := neg_log_one_sub_rpow_sub_le hx le_rfl
  rwa [rpow_neg_one, rpow_neg (by linarith), rpow_two] at h

/-- For `x ≤ 1/2`, `-log (1 - x) ≤ x + 2 x ^ 2`. -/
theorem neg_log_one_sub_le_add_two_mul_sq {x : ℝ} (hx : x ≤ 1 / 2) :
    -log (1 - x) ≤ x + 2 * x ^ 2 := by
  have h1 : 0 < 1 - x := by linarith
  -- `-log (1 - x) = log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 = x / (1 - x)`.
  have h := log_le_sub_one_of_pos (inv_pos.2 h1)
  rw [log_inv, inv_eq_one_div, div_sub_one h1.ne'] at h
  refine h.trans ?_
  rw [div_le_iff₀ h1]
  nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1 - 2 * x)]

/-- For `0 ≤ x ≤ 1/2`, `-log (1 - x) ≤ 2 x`, since `x + 2 x ^ 2 ≤ 2 x` there. -/
theorem neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    -log (1 - x) ≤ 2 * x := by
  nlinarith [neg_log_one_sub_le_add_two_mul_sq hx, mul_nonneg hx0 (by linarith : 0 ≤ 1 - 2 * x)]

/-- For `0 < x < 1`, the logarithm `log (1 - x)` is negative. -/
theorem log_one_sub_neg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : log (1 - x) < 0 :=
  log_neg (sub_pos.mpr hx1) (by linarith)

/-- For `0 ≤ x ≤ 1`, `-log (1 - x)` is nonnegative. -/
theorem neg_log_one_sub_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ -log (1 - x) :=
  neg_nonneg.2 (log_nonpos (by linarith) (by linarith))

/-- For `x < 1`, `-log (1 - x) ≤ c` exactly when `x ≤ 1 - exp (-c)`. -/
theorem neg_log_one_sub_le_iff {x c : ℝ} (hx : x < 1) :
    -log (1 - x) ≤ c ↔ x ≤ 1 - exp (-c) := by
  rw [neg_le, le_log_iff_exp_le (by linarith)]
  constructor <;> intro h <;> linarith

/-- The series `∑ xⁿ / n` converges to `-log (1 - x)` for `|x| < 1`. Its zeroth term vanishes
because division by zero is zero. This is the real counterpart of
`Complex.hasSum_taylorSeries_neg_log`. -/
theorem hasSum_pow_div_natCast {x : ℝ} (h : |x| < 1) :
    HasSum (fun n : ℕ => x ^ n / n) (-log (1 - x)) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  simpa using hasSum_pow_div_log_of_abs_lt_one h

/-- The series `∑ xⁿ / n` is summable exactly when `|x| < 1`. For `|x| ≥ 1` its terms dominate
the harmonic series in absolute value. -/
theorem summable_pow_div_natCast_iff {x : ℝ} :
    Summable (fun n : ℕ => x ^ n / n) ↔ |x| < 1 := by
  refine ⟨fun hs => ?_, fun h => (hasSum_pow_div_natCast h).summable⟩
  by_contra hx
  have habs : Summable (fun n : ℕ => |x| ^ n / n) := by
    simpa [abs_div, abs_pow] using hs.abs
  refine not_summable_one_div_natCast (habs.of_nonneg_of_le (fun n => by positivity) fun n => ?_)
  exact div_le_div_of_nonneg_right (one_le_pow₀ (not_lt.mp hx)) n.cast_nonneg

/-- For `0 ≤ x < 1`, the truncated power-series remainder
`-log (1 - x) - ∑_{1 ≤ k ≤ n} x ^ k / k` is nonnegative. -/
theorem neg_log_one_sub_sub_sum_Icc_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    0 ≤ -log (1 - x) - ∑ k ∈ Finset.Icc 1 n, x ^ k / (k : ℝ) := by
  have habs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  rw [← (hasSum_pow_div_natCast habs).tsum_eq, sub_nonneg]
  exact (hasSum_pow_div_natCast habs).summable.sum_le_tsum _ fun _ _ ↦ by positivity

/-- For `|x| ≤ 1 / 2`, the truncated power-series remainder of `-log (1 - x)` has absolute value at
most `2 |x| ^ (n + 1)`. -/
theorem abs_neg_log_one_sub_sub_sum_Icc_le {x : ℝ} (hx : |x| ≤ 1 / 2) (n : ℕ) :
    |-log (1 - x) - ∑ k ∈ Finset.Icc 1 n, x ^ k / (k : ℝ)| ≤ 2 * |x| ^ (n + 1) := by
  have habs : |x| < 1 := hx.trans_lt (by norm_num)
  have hsum : ∑ k ∈ Finset.Icc 1 n, x ^ k / (k : ℝ) =
      ∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm 1 i, Nat.cast_add, Nat.cast_one]
  have h1 : |-log (1 - x) - ∑ k ∈ Finset.Icc 1 n, x ^ k / (k : ℝ)| =
      |(∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1)) + log (1 - x)| := by
    rw [hsum, ← abs_neg]
    exact congrArg abs (by ring)
  have h2 : (1 - |x|)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  calc |-log (1 - x) - ∑ k ∈ Finset.Icc 1 n, x ^ k / (k : ℝ)|
      ≤ |x| ^ (n + 1) / (1 - |x|) := h1 ▸ abs_log_sub_add_sum_range_le habs n
    _ = |x| ^ (n + 1) * (1 - |x|)⁻¹ := div_eq_mul_inv _ _
    _ ≤ |x| ^ (n + 1) * 2 := by gcongr
    _ = 2 * |x| ^ (n + 1) := mul_comm _ _

/-- For `1 < x`, the truncated harmonic power-series remainder
`-log (1 - x⁻¹) - ∑_{1 ≤ k ≤ n} 1 / (k x ^ k)` is nonnegative. -/
theorem neg_log_one_sub_inv_sub_sum_Icc_nonneg {x : ℝ} (hx : 1 < x) (n : ℕ) :
    0 ≤ -log (1 - x⁻¹) - ∑ k ∈ Finset.Icc 1 n, 1 / ((k : ℝ) * x ^ k) := by
  have hsum : ∑ k ∈ Finset.Icc 1 n, 1 / ((k : ℝ) * x ^ k) =
      ∑ k ∈ Finset.Icc 1 n, (x⁻¹) ^ k / (k : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [inv_pow]; ring
  rw [hsum]
  exact neg_log_one_sub_sub_sum_Icc_nonneg (inv_nonneg.mpr (zero_lt_one.trans hx).le)
    (inv_lt_one_of_one_lt₀ hx) n

/-- For `2 ≤ x`, the truncated harmonic power-series remainder
`-log (1 - x⁻¹) - ∑_{1 ≤ k ≤ n} 1 / (k x ^ k)` is at most `2 * (x ^ (n + 1))⁻¹`. -/
theorem neg_log_one_sub_inv_sub_sum_Icc_le {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    -log (1 - x⁻¹) - ∑ k ∈ Finset.Icc 1 n, 1 / ((k : ℝ) * x ^ k) ≤
      2 * (x ^ (n + 1))⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hinv : |x⁻¹| ≤ 1 / 2 := by
    rw [abs_of_pos (inv_pos.mpr hx0), one_div]
    exact inv_anti₀ two_pos hx
  have hsum : ∑ k ∈ Finset.Icc 1 n, 1 / ((k : ℝ) * x ^ k) =
      ∑ k ∈ Finset.Icc 1 n, (x⁻¹) ^ k / (k : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [inv_pow]; ring
  calc -log (1 - x⁻¹) - ∑ k ∈ Finset.Icc 1 n, 1 / ((k : ℝ) * x ^ k)
      ≤ |-log (1 - x⁻¹) - ∑ k ∈ Finset.Icc 1 n, (x⁻¹) ^ k / (k : ℝ)| :=
        hsum ▸ le_abs_self _
    _ ≤ 2 * |x⁻¹| ^ (n + 1) := abs_neg_log_one_sub_sub_sum_Icc_le hinv n
    _ = 2 * (x ^ (n + 1))⁻¹ := by
        rw [abs_of_pos (inv_pos.mpr hx0), inv_pow]

open Filter Finset in
open scoped Topology in
private theorem neg_log_one_sub_mul_le_sqrt_mul_sqrt_of_nonneg {a b : ℝ}
    (ha : 0 ≤ a) (ha₁ : a < 1) (hb : 0 ≤ b) (hb₁ : b < 1) :
    -log (1 - a * b) ≤ √(-log (1 - a ^ 2)) * √(-log (1 - b ^ 2)) := by
  have hab : a * b < 1 := by nlinarith
  have haa : a ^ 2 < 1 := by nlinarith
  have hbb : b ^ 2 < 1 := by nlinarith
  have hseries {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1) :=
    (hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hx).trans_lt hx₁)).tendsto_sum_nat
  have hl := hseries (mul_nonneg ha hb) hab
  have hr := ((continuous_sqrt.continuousAt.tendsto.comp (hseries (sq_nonneg a) haa)).mul
    (continuous_sqrt.continuousAt.tendsto.comp (hseries (sq_nonneg b) hbb)))
  refine le_of_tendsto_of_tendsto' hl hr fun n ↦ ?_
  have hterm (i : ℕ) :
      (a * b) ^ (i + 1) / (i + 1 : ℝ) =
        √((a ^ 2) ^ (i + 1) / (i + 1 : ℝ)) * √((b ^ 2) ^ (i + 1) / (i + 1 : ℝ)) := by
    rw [← sqrt_mul (by positivity)]
    have heq :
        ((a ^ 2) ^ (i + 1) / (i + 1 : ℝ)) * ((b ^ 2) ^ (i + 1) / (i + 1 : ℝ)) =
          ((a * b) ^ (i + 1) / (i + 1 : ℝ)) ^ 2 := by
      ring
    rw [heq, sqrt_sq (by positivity)]
  simp_rw [hterm]
  exact sum_sqrt_mul_sqrt_le _ (fun _ ↦ by positivity) (fun _ ↦ by positivity)

/-- For two real numbers in `(-1, 1)`, the negative logarithm of one minus their product is at
most the geometric mean of the negative logarithms of one minus their respective squares. -/
theorem neg_log_one_sub_mul_le_sqrt_mul_sqrt {a b : ℝ}
    (ha : |a| < 1) (hb : |b| < 1) :
    -log (1 - a * b) ≤ √(-log (1 - a ^ 2)) * √(-log (1 - b ^ 2)) := by
  have hab : |a| * |b| < 1 := by nlinarith [abs_nonneg a, abs_nonneg b]
  calc
    -log (1 - a * b) ≤ -log (1 - |a| * |b|) := by
      apply neg_le_neg
      apply log_le_log (sub_pos.mpr hab)
      rw [← abs_mul]
      linarith [le_abs_self (a * b)]
    _ ≤ _ := by
      simpa only [sq_abs] using neg_log_one_sub_mul_le_sqrt_mul_sqrt_of_nonneg
        (abs_nonneg a) ha (abs_nonneg b) hb

end Real

namespace Complex

/-- For complex `z` with `‖z‖ ≤ 1 / 2`, the quadratic remainder `-log (1 - z) - z` has norm at most
`‖z‖ ^ 2`. -/
theorem norm_neg_log_one_sub_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖-log (1 - z) - z‖ ≤ ‖z‖ ^ 2 := by
  have h := norm_log_one_add_sub_self_le (z := -z) (by simpa using hz.trans_lt one_half_lt_one)
  rw [norm_neg, ← sub_eq_add_neg, ← norm_neg, sub_neg_eq_add, neg_add] at h
  have h2 : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  calc ‖-log (1 - z) - z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := by
        rwa [sub_eq_add_neg]
    _ ≤ ‖z‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖z‖ ^ 2 := by ring

end Complex

namespace TauCeti

open Real in
/-- For `c > 0`, `|u| < 1`, and `n : ℕ`, the Taylor remainder of `log (c * (1 - u))` around `u = 0`
satisfies `|log (c * (1 - u)) - (log c - ∑ i ∈ range n, u ^ (i + 1) / (i + 1))| ≤`
`|u| ^ (n + 1) / (1 - |u|)`. -/
theorem abs_log_mul_one_sub_sub_le {c u : ℝ} (hc : 0 < c) (hu : |u| < 1) (n : ℕ) :
    |log (c * (1 - u)) - (log c - ∑ i ∈ Finset.range n, u ^ (i + 1) / ((i : ℝ) + 1))| ≤
      |u| ^ (n + 1) / (1 - |u|) := by
  have h1u : 0 < 1 - u := sub_pos.mpr (abs_lt.mp hu).2
  rw [log_mul hc.ne' h1u.ne']
  convert abs_log_sub_add_sum_range_le hu n using 2
  ring

/-- For `‖w‖ < 1`, the absolute logarithm `|log ‖1 + w‖|` is at most `-log (1 - ‖w‖)`. -/
theorem abs_log_norm_one_add_le_neg_log_one_sub_norm {R : Type*} [SeminormedAddGroup R]
    [One R] [NormOneClass R] {w : R} (hw : ‖w‖ < 1) :
    |Real.log ‖1 + w‖| ≤ -Real.log (1 - ‖w‖) := by
  have hlo : 1 - ‖w‖ ≤ ‖1 + w‖ := by
    have h := norm_le_add_norm_add (1 : R) w
    rw [norm_one] at h
    linarith
  have hhi : ‖1 + w‖ ≤ (1 - ‖w‖)⁻¹ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, ← one_div, le_div_iff₀ (sub_pos.mpr hw)]
    nlinarith [sq_nonneg ‖w‖]
  have hpos := (sub_pos.mpr hw).trans_le hlo
  rw [abs_le]
  constructor
  · rw [neg_neg]
    exact Real.log_le_log (sub_pos.mpr hw) hlo
  · rw [← Real.log_inv]
    exact Real.log_le_log hpos hhi

/-- For two elements of norm less than one, `|log ‖1 + a * b‖|` is bounded by the geometric
mean of the negative logarithms of one minus their respective squared norms. -/
theorem abs_log_norm_one_add_mul_le_sqrt_mul_sqrt {R : Type*} [SeminormedRing R]
    [NormOneClass R] {a b : R} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    |Real.log ‖1 + a * b‖| ≤
      √(-Real.log (1 - ‖a‖ ^ 2)) * √(-Real.log (1 - ‖b‖ ^ 2)) := by
  have hab : ‖a‖ * ‖b‖ < 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
  refine (abs_log_norm_one_add_le_neg_log_one_sub_norm ((norm_mul_le a b).trans_lt hab)).trans ?_
  calc
    -Real.log (1 - ‖a * b‖) ≤ -Real.log (1 - ‖a‖ * ‖b‖) := by
      exact neg_le_neg (Real.log_le_log (sub_pos.mpr hab) (sub_le_sub_left (norm_mul_le a b) 1))
    _ ≤ _ := Real.neg_log_one_sub_mul_le_sqrt_mul_sqrt
      (by simpa only [abs_of_nonneg (norm_nonneg a)] using ha)
      (by simpa only [abs_of_nonneg (norm_nonneg b)] using hb)

end TauCeti
