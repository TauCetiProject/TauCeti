/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Elementary bounds on `-log (1 - x)`

This file bounds the quadratic remainder `-log (1 - x) - x`, then specializes the estimate to
`x = y ^ (-s)`. The sharp factor `2` in the denominator comes from reading Mathlib's complex
logarithm bound along the reals. It also records the coarser estimates
`-log (1 - x) ≤ x + x ^ 2 ≤ 2 x` for `0 ≤ x ≤ 1/2`, and the real series `∑ xⁿ / n = -log (1 - x)`
together with its exact domain of summability and truncated power-series remainder bounds.

## Main results

* `Real.neg_log_one_sub_sub_pos` and `Real.neg_log_one_sub_sub_le`: for nonzero `x < 1` the
  remainder is strictly positive, and for `0 ≤ x < 1` it is at most `x² / (2 (1 - x))`.
* `Real.prod_inv_one_sub_eq_exp_sum`: write `∏ (1 - f i)⁻¹` as `exp (∑ -log (1 - f i))`.
* `Real.sum_le_log_prod_inv_one_sub`: `∑ f i ≤ log ∏ (1 - f i)⁻¹` over a finset on which `f < 1`.
* `TauCeti.Real.isEquivalent_neg_log_one_sub_sub`: the remainder is asymptotic to `x² / 2` as
  `x → 0`.
* `Real.neg_log_one_sub_rpow_sub_le_div`: for `2 ≤ y` and `0 < s`, it is at most
  `y ^ (-2s) / (2 (1 - 2 ^ (-s)))`.
* `Real.neg_log_one_sub_rpow_sub_le` and `Real.neg_log_one_sub_inv_sub_inv_le`: for `2 ≤ y` and
  `1 ≤ s`, it is at most `y⁻²` (in particular `-log (1 - x⁻¹) - x⁻¹ ≤ (x ^ 2)⁻¹` for `2 ≤ x`).
* `Real.sub_sq_le_log_one_add`: `x - x² ≤ log (1 + x)` for `x ≥ -1/2`.
* `Real.abs_mul_neg_log_one_sub_sub_le`: for `x ≤ 1/2` and `a ≥ 0`, replacing `a x` by
  `-a log (1 - x)` changes the distance to any point by at most `a x ^ 2`.
* `Real.neg_log_one_sub_le_two_mul`: for `0 ≤ x ≤ 1/2`, `-log (1 - x)` is at most `2 x`.
* `Real.log_one_sub_neg`: `log (1 - x) < 0` for `0 < x < 1`.
* `Real.neg_log_one_sub_nonneg`: `0 ≤ -log (1 - x)` for `0 ≤ x ≤ 1`.
* `Real.neg_log_one_sub_le_iff`: for `x < 1`, `-log (1 - x) ≤ c ↔ x ≤ 1 - exp (-c)`.
* `Real.hasSum_pow_div_natCast` and `Real.summable_pow_div_natCast_iff`: the series
  `∑ xⁿ / n` sums to `-log (1 - x)` for `|x| < 1` and is summable exactly there.
* `Real.neg_log_one_sub_mul_add_le`: `x ↦ -log (1 - x) / x - x / 2` is nondecreasing on `(0, 1)`.
* `Real.neg_log_one_sub_mul_le`: for `|x|, |y| < 1` and `ε > 0`,
  `-log (1 - x y) ≤ (ε (-log (1 - x²)) + ε⁻¹ (-log (1 - y²))) / 2`, by the arithmetic-geometric
  mean inequality applied termwise to the series.
* `Real.neg_log_one_sub_sub_sum_Icc_nonneg`, `Real.abs_neg_log_one_sub_sub_sum_Icc_le_div`,
  `Real.abs_neg_log_one_sub_sub_sum_Icc_le`, `Real.neg_log_one_sub_inv_sub_sum_Icc_nonneg`, and
  `Real.neg_log_one_sub_inv_sub_sum_Icc_le`:
  nonnegativity and geometric upper bounds for the truncated power-series remainder of
  `-log (1 - x)` and `-log (1 - x⁻¹)`.
* `Real.div_two_mul_one_sub_add_log_le`: for `ε ≥ 0`,
  `ε (1 - ε) / 2 + log (1 - ε / 2 + 3 ε ^ 2 / 8) ≤ -(ε ^ 2 / 2 - ε ^ 3 / 3) / 2`.
* `Real.isBigO_sum_add_log_one_sub`: the Taylor expansion of `log (1 - r)` with remainder
  `O(r ^ (n + 1))`, along a function `r` that tends to `0`.
* `TauCeti.abs_log_mul_one_sub_sub_le`: scaled Taylor remainder bound for `log (c * (1 - u))` when
  `c > 0` and `|u| < 1`.
* `TauCeti.abs_log_norm_one_add_le`: `|log ‖1 + w‖| ≤ -log (1 - ‖w‖)` for `‖w‖ < 1` in a normed
  ring with `‖1‖ = 1`.
* `Complex.norm_neg_log_one_sub_sub_le`: for complex `z` with `‖z‖ ≤ 1/2`, the remainder
  `-log (1 - z) - z` has norm at most `‖z‖ ^ 2`.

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

/-- For `f i < 1`, the product of the reciprocals of `1 - f i` is the exponential of
the sum of `-log (1 - f i)`. -/
theorem prod_inv_one_sub_eq_exp_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, f i < 1) :
    (∏ i ∈ s, (1 - f i)⁻¹) = exp (∑ i ∈ s, -log (1 - f i)) := by
  rw [exp_sum]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [exp_neg, exp_log (sub_pos.mpr (hf i hi))]

/-- A finite sum of real numbers less than `1` is at most the logarithm of the product of the
factors `(1 - f i)⁻¹`, since `x ≤ -log (1 - x)`. -/
theorem sum_le_log_prod_inv_one_sub {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, f i < 1) : ∑ i ∈ s, f i ≤ log (∏ i ∈ s, (1 - f i)⁻¹) := by
  rw [log_prod fun i hi ↦ (inv_pos.2 (sub_pos.2 (hf i hi))).ne']
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [log_inv]
  exact sub_nonneg.1 (neg_log_one_sub_sub_nonneg (hf i hi))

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

/-- The quadratic lower bound `x - x² ≤ log (1 + x)` for `x ≥ -1/2`. Equivalently,
`-log (1 - x) ≤ x + x²` for `x ≤ 1/2`. -/
theorem sub_sq_le_log_one_add {x : ℝ} (hx : -(1 / 2) ≤ x) : x - x ^ 2 ≤ log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  rcases le_total 0 x with h0 | h0
  · -- Here `log (1 + x) ≥ x / (1 + x)`.
    refine le_trans ?_ (one_sub_inv_le_log_of_pos hpos)
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ hpos]
    nlinarith [pow_nonneg h0 3]
  · have h := neg_log_one_sub_sub_le (x := -x) (by linarith) (by linarith)
    simp only [sub_neg_eq_add, neg_sq] at h
    linarith [div_le_self (sq_nonneg x) (by linarith : 1 ≤ 2 * (1 + x))]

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

/-- For `x ≤ 1/2` and `a ≥ 0`, replacing `a x` by `-a log (1 - x)` changes the distance to `c` by
at most `a x ^ 2`. -/
theorem abs_mul_neg_log_one_sub_sub_le {a x : ℝ} (ha : 0 ≤ a) (hx : x ≤ 1 / 2) (c : ℝ) :
    |a * -log (1 - x) - c| ≤ |a * x - c| + a * x ^ 2 := by
  have h1 := sub_sq_le_log_one_add (x := -x) (by linarith)
  rw [← sub_eq_add_neg, neg_sq] at h1
  have h2 := neg_log_one_sub_sub_nonneg (x := x) (by linarith)
  refine (abs_sub_le _ (a * x) _).trans ?_
  rw [add_comm, ← mul_sub, abs_of_nonneg (mul_nonneg ha h2)]
  linarith [mul_le_mul_of_nonneg_left h1 ha]

/-- For `0 ≤ x ≤ 1/2`, `-log (1 - x) ≤ 2 x`, since `x + x ^ 2 ≤ 2 x` there. -/
theorem neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    -log (1 - x) ≤ 2 * x := by
  have h := sub_sq_le_log_one_add (x := -x) (by linarith)
  rw [← sub_eq_add_neg, neg_sq] at h
  nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ 1 - x)]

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

/-- The function `x ↦ -log (1 - x) / x - x / 2` is nondecreasing on `(0, 1)`: its power series
`1 + ∑ xⁿ / (n + 1)`, over `n ≥ 2`, has nonnegative coefficients. The statement is multiplied by
`x y` and includes `x = 0`. -/
theorem neg_log_one_sub_mul_add_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    -log (1 - x) * y + x * y * (y - x) / 2 ≤ -log (1 - y) * x := by
  have hy0 := hx.trans hxy
  have hsx :=
    (hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hxy.trans_lt hy⟩)).mul_right y
  have hsy := (hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hy⟩)).mul_right x
  refine hasSum_le (fun n ↦ ?_) (hsx.add (hasSum_pi_single 1 (x * y * (y - x) / 2))) hsy
  rcases eq_or_ne n 1 with rfl | hn
  · simp only [Pi.single_eq_same]
    norm_num
    linarith
  · have hpow : x ^ n ≤ y ^ n := by gcongr
    rw [Pi.single_eq_of_ne hn, add_zero, div_mul_eq_mul_div, div_mul_eq_mul_div]
    gcongr ?_ / _
    calc x ^ (n + 1) * y = x ^ n * (x * y) := by ring
      _ ≤ y ^ n * (x * y) := by gcongr
      _ = y ^ (n + 1) * x := by ring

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

/-- **A weighted arithmetic-geometric mean bound for `-log (1 - x y)`.** For `|x|, |y| < 1` and
`ε > 0`, `-log (1 - x y) ≤ (ε (-log (1 - x²)) + ε⁻¹ (-log (1 - y²))) / 2`. -/
theorem neg_log_one_sub_mul_le {x y ε : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hε : 0 < ε) :
    -log (1 - x * y) ≤ (ε * -log (1 - x ^ 2) + ε⁻¹ * -log (1 - y ^ 2)) / 2 := by
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx two_ne_zero
  have hy2 : |y ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg y) hy two_ne_zero
  have hxy : |x * y| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg x) hy.le).trans_lt hx
  have hsum := (((hasSum_pow_div_natCast hx2).mul_left ε).add
    ((hasSum_pow_div_natCast hy2).mul_left ε⁻¹)).div_const 2
  refine hasSum_le (fun n ↦ ?_) (hasSum_pow_div_natCast hxy) hsum
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_div, mul_pow, ← pow_mul, ← pow_mul,
    mul_comm 2 n, pow_mul, pow_mul]
  rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).eq_or_lt with hn | hn
  · simp [← hn]
  rw [div_le_div_iff₀ hn (by positivity)]
  have key : 2 * (x ^ n * y ^ n) ≤ ε * (x ^ n) ^ 2 + ε⁻¹ * (y ^ n) ^ 2 := by
    nlinarith [sq_nonneg (ε * x ^ n - y ^ n), inv_pos.2 hε, mul_inv_cancel₀ hε.ne']
  nlinarith

/-- For `0 ≤ x < 1`, the truncated power-series remainder
`-log (1 - x) - ∑_{1 ≤ k ≤ n} x ^ k / k` is nonnegative. -/
theorem neg_log_one_sub_sub_sum_Icc_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    0 ≤ -log (1 - x) - ∑ k ∈ Finset.Icc 1 n, x ^ k / (k : ℝ) := by
  have habs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  rw [← (hasSum_pow_div_natCast habs).tsum_eq, sub_nonneg]
  exact (hasSum_pow_div_natCast habs).summable.sum_le_tsum _ fun _ _ ↦ by positivity

/-- For `|x| < 1`, the truncated power-series remainder of `-log (1 - x)` has absolute value at most
`|x| ^ (n + 1) / ((n + 1) (1 - |x|))`. The factor `n + 1` is the gain over Mathlib's
`Real.abs_log_sub_add_sum_range_le`. -/
theorem abs_neg_log_one_sub_sub_sum_Icc_le_div {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    |-log (1 - x) - ∑ k ∈ Finset.Icc 1 n, x ^ k / (k : ℝ)| ≤
      |x| ^ (n + 1) / ((n + 1) * (1 - |x|)) := by
  -- This is the bound `Complex.norm_log_one_sub_inv_sub_sum_Icc_le` read along the reals.
  have h := Complex.norm_log_one_sub_inv_sub_sum_Icc_le n (z := (x : ℂ))
    (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have hlog : Complex.log (1 - (x : ℂ))⁻¹ = ((-log (1 - x) : ℝ) : ℂ) := by
    rw [← Real.log_inv, Complex.ofReal_log (inv_nonneg.2 (sub_nonneg.2 (abs_lt.1 hx).2.le)),
      Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]
  have hcast : Complex.log (1 - (x : ℂ))⁻¹ - ∑ j ∈ Finset.Icc 1 n, (x : ℂ) ^ j / j =
      ((-log (1 - x) - ∑ k ∈ Finset.Icc 1 n, x ^ k / (k : ℝ) : ℝ) : ℂ) := by
    rw [hlog]
    push_cast
    ring
  simp only [hcast, Complex.norm_real, Real.norm_eq_abs] at h
  exact h.trans_eq (by rw [div_mul_eq_div_div_swap]; ring)

/-- For `ε ≥ 0`,
`ε (1 - ε) / 2 + log (1 - ε / 2 + 3 ε ^ 2 / 8) ≤ -(ε ^ 2 / 2 - ε ^ 3 / 3) / 2`: the exponent of
the lower Chernoff tail of a sum of squares at the rate `ε / 2`. -/
theorem div_two_mul_one_sub_add_log_le {ε : ℝ} (hε0 : 0 ≤ ε) :
    ε / 2 * (1 - ε) + log (1 - ε / 2 + 3 * ε ^ 2 / 8) ≤ -(ε ^ 2 / 2 - ε ^ 3 / 3) / 2 := by
  rcases le_or_gt ε 1 with hε1 | hε1
  · -- `1 - ε / 2 + 3 ε ^ 2 / 8 = 1 - x` with `0 ≤ x < 1`, and
    -- `log (1 - x) ≤ -x - x ^ 2 / 2 - x ^ 3 / 3`.
    set x := ε / 2 - 3 * ε ^ 2 / 8 with hx
    have hx0 : 0 ≤ x := by nlinarith
    have hx1 : x < 1 := by nlinarith
    have hlog := neg_log_one_sub_sub_sum_Icc_nonneg hx0 hx1 3
    norm_num [Finset.sum_Icc_succ_top] at hlog
    have hq : 1 - ε / 2 + 3 * ε ^ 2 / 8 = 1 - x := by rw [hx]; ring
    rw [hq]
    -- The remaining polynomial inequality is `ε ^ 3 p(ε) ≤ 0` with `p` negative on `[0, 1]`.
    have hp : -1 / 48 + 3 * ε / 128 - 9 * ε ^ 2 / 128 + 9 * ε ^ 3 / 512 ≤ 0 := by
      nlinarith [sq_nonneg (ε - 2 / 9), pow_le_pow_of_le_one hε0 hε1 (by norm_num : 2 ≤ 3)]
    have hpoly : ε / 2 * (1 - ε) + (-x - x ^ 2 / 2 - x ^ 3 / 3) + (ε ^ 2 / 2 - ε ^ 3 / 3) / 2 =
        ε ^ 3 * (-1 / 48 + 3 * ε / 128 - 9 * ε ^ 2 / 128 + 9 * ε ^ 3 / 512) := by
      rw [hx]; ring
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hε0 3) hp]
  · -- For `ε > 1`, `log q ≤ q - 1` bounds the left side by `-ε ^ 2 / 8`.
    have hq : 0 < 1 - ε / 2 + 3 * ε ^ 2 / 8 := by nlinarith
    have := log_le_sub_one_of_pos hq
    have hε8 : (1 : ℝ) / 8 ≤ ε / 6 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hε8 (sq_nonneg ε)]

/-- For `|x| ≤ 1 / 2`, the truncated power-series remainder of `-log (1 - x)` has absolute value at
most `2 |x| ^ (n + 1)`. -/
theorem abs_neg_log_one_sub_sub_sum_Icc_le {x : ℝ} (hx : |x| ≤ 1 / 2) (n : ℕ) :
    |-log (1 - x) - ∑ k ∈ Finset.Icc 1 n, x ^ k / (k : ℝ)| ≤ 2 * |x| ^ (n + 1) := by
  refine (abs_neg_log_one_sub_sub_sum_Icc_le_div (hx.trans_lt (by norm_num)) n).trans ?_
  -- The denominator `(n + 1) (1 - |x|)` is at least `1 / 2`.
  have h : 1 / 2 ≤ ((n : ℝ) + 1) * (1 - |x|) := by
    calc (1 / 2 : ℝ) ≤ 1 - |x| := by linarith
      _ ≤ ((n : ℝ) + 1) * (1 - |x|) :=
        le_mul_of_one_le_left (by linarith) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  rw [div_le_iff₀ (by linarith)]
  calc |x| ^ (n + 1) = 2 * |x| ^ (n + 1) * (1 / 2) := by ring
    _ ≤ 2 * |x| ^ (n + 1) * (((n : ℝ) + 1) * (1 - |x|)) := by gcongr

open Asymptotics Filter Topology in
/-- The Taylor expansion of `log (1 - ·)` at `0`, along a function that tends to `0`. -/
theorem isBigO_sum_add_log_one_sub {α : Type*} {l : Filter α} {r : α → ℝ}
    (hr : Tendsto r l (𝓝 0)) (n : ℕ) :
    (fun a ↦ ∑ i ∈ Finset.range n, r a ^ (i + 1) / (i + 1) + log (1 - r a))
      =O[l] fun a ↦ r a ^ (n + 1) := by
  refine IsBigO.of_bound 2 ?_
  have h : ∀ᶠ a in l, |r a| < 1 / 2 := by
    simpa using hr.abs.eventually_lt_const (show |(0 : ℝ)| < 1 / 2 by norm_num)
  filter_upwards [h] with a ha
  refine (abs_log_sub_add_sum_range_le (by linarith) n).trans ?_
  rw [norm_pow, norm_eq_abs, div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg (abs_nonneg (r a)) (n + 1)]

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

/-- In a normed ring with `‖1‖ = 1`, a perturbation `w` of `1` with `‖w‖ < 1` satisfies
`|log ‖1 + w‖| ≤ -log (1 - ‖w‖)`, since `1 - ‖w‖ ≤ ‖1 + w‖ ≤ 1 + ‖w‖ ≤ (1 - ‖w‖)⁻¹`. -/
theorem abs_log_norm_one_add_le {R : Type*} [SeminormedRing R] [NormOneClass R] {w : R}
    (hw : ‖w‖ < 1) : |Real.log ‖1 + w‖| ≤ -Real.log (1 - ‖w‖) := by
  have h1 : 0 < 1 - ‖w‖ := sub_pos.2 hw
  have hlo : 1 - ‖w‖ ≤ ‖1 + w‖ := by simpa using norm_sub_norm_le (1 : R) (-w)
  have hhi : ‖1 + w‖ ≤ 1 + ‖w‖ := by simpa using norm_add_le (1 : R) w
  have hprod : Real.log ‖1 + w‖ + Real.log (1 - ‖w‖) ≤ 0 := by
    rw [← Real.log_mul (h1.trans_le hlo).ne' h1.ne']
    refine Real.log_nonpos (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_right hhi h1.le]
  rw [abs_le]
  exact ⟨by linarith [Real.log_le_log h1 hlo], by linarith⟩

end TauCeti

namespace TauCeti.Real

open Asymptotics Filter Topology in
/-- The quadratic remainder `-log (1 - x) - x` is asymptotic to `x ^ 2 / 2` as `x → 0`. -/
theorem isEquivalent_neg_log_one_sub_sub :
    (fun x : ℝ ↦ -Real.log (1 - x) - x) ~[𝓝 0] fun x ↦ x ^ 2 / 2 := by
  have hbig : (fun x : ℝ ↦ -Real.log (1 - x) - x - x ^ 2 / 2) =O[𝓝 0] fun x ↦ x ^ 3 := by
    refine .of_bound 2 ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_half_pos] with x hx
    have hx : |x| ≤ 1 / 2 := by simpa using hx
    simpa [Finset.sum_Icc_succ_top, sub_sub] using Real.abs_neg_log_one_sub_sub_sum_Icc_le hx 2
  refine hbig.trans_isLittleO ?_
  simpa [div_eq_inv_mul] using
    (isLittleO_pow_pow (𝕜 := ℝ) (show 2 < 3 by norm_num)).const_mul_right (c := (2 : ℝ)⁻¹) (by simp)

end TauCeti.Real
