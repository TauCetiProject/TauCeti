/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import TauCeti.Basic.ENNReal.Real
import TauCeti.Data.ENNReal.Inv

/-!
# Bounds for `log (1 + 1 / a)`

For `a > 0` write `y = 1 / (2 a + 1)`. Mathlib's series
`log (1 + a⁻¹) = Σ_{k ≥ 0} 2 y^{2k+1} / (2k + 1)` (`Real.hasSum_log_one_add_inv`) has nonnegative
terms, which gives two elementary bounds:

* keeping its first two terms, `2 y + 2 y³ / 3 ≤ log (1 + a⁻¹)`;
* dropping the factors `1 / (2k + 1)`, `log (1 + a⁻¹) ≤ 2 y / (1 - y²) = (2a + 1) / (2a (a + 1))`.

At `a = n` the upper bound is the trapezoidal rule for `∫_n^{n+1} dt / t`, and the lower bound
agrees with `log (1 + 1 / n)` up to `O(n⁻⁵)`. Summed over `n`, they give two-sided bounds of the
right order `1 / (2n)` for `harmonic n - log n - γ`.

The file also bounds the increments of `x ↦ log (1 + x⁻¹)` on `(0, ∞)`, and shows that this function
is uniformly convex at midpoints for the distance `|(1 + x)⁻¹ - (1 + y)⁻¹|`. The square of the same
distance bounds from below the excess of `y / x + x / y` over `2`, also when the two ratios have
weights.

These bounds are also stated in `ℝ≥0∞`. There the function is
`x ↦ (ENNReal.log (1 + x⁻¹)).toENNReal`, with the value `∞` at `0` and `0` at `∞`, and the bound on
the increments is stated without subtraction, between `x` and a point `(1 - t) * x + t * y`.

## Main results

* `Real.log_one_add_inv_le`: `log (1 + a⁻¹) ≤ (2a + 1) / (2a (a + 1))` for `a > 0`.
* `Real.two_div_add_two_div_le_log_one_add_inv`:
  `2 / (2a + 1) + 2 / (3 (2a + 1)³) ≤ log (1 + a⁻¹)` for `a > 0`.
* `Real.two_mul_sub_one_div_add_one_le_log`: `2 (x - 1) / (x + 1) ≤ log x` for `x ≥ 1`, the
  leading term of the same series written in `x = 1 + a⁻¹`.
* `Real.log_one_add_inv_nonneg`: `0 ≤ log (1 + a⁻¹)` for `a ≥ 0`.
* `Real.inv_one_add_le_log_one_add_inv`: `(1 + a)⁻¹ ≤ log (1 + a⁻¹)` for `a > 0`.
* `Real.log_one_add_inv_sub_log_one_add_inv_le`:
  `log (1 + z⁻¹) - log (1 + x⁻¹) ≤ (x - z) / (z (1 + x))` for `x, z > 0`.
* `Real.log_one_add_inv_midpoint_add_le`: uniform convexity of `x ↦ log (1 + x⁻¹)` at midpoints.
* `Real.sq_inv_one_add_sub_inv_one_add`, `Real.sq_inv_one_add_sub_inv_one_add_le_one`: a formula and
  a bound for `((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2`.
* `Real.two_add_sq_inv_one_add_sub_inv_one_add_le`: for `x, y > 0` and `a, b ∈ [0, 1]`,
  `2 + ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2 ≤ y / x * a + x / y * b + (3 * (1 - a) + 3 * (1 - b))`.
* `ENNReal.sq_eNorm_toReal_inv_one_add_sub`: for finite `x` and `y` in `ℝ≥0∞`, the square of the
  distance between `(1 + x)⁻¹` and `(1 + y)⁻¹` is the corresponding real square for `x.toReal` and
  `y.toReal`.
* `ENNReal.two_add_sq_eNorm_toReal_inv_one_add_sub_le`: the lower bound on
  `y / x * a + x / y * b` for `x`, `y`, `a` and `b` in `ℝ≥0∞`, with `x` and `y` positive and
  finite and `a, b ≤ 1`.
* `ENNReal.toENNReal_log_one_add_inv_ofReal`: on positive real numbers, the function
  `x ↦ log (1 + x⁻¹)` on `ℝ≥0∞` is the real one.
* `ENNReal.toENNReal_log_one_add_inv_midpoint_add_le`: uniform convexity of `x ↦ log (1 + x⁻¹)` at
  midpoints, for all `x` and `y` in `ℝ≥0∞`.
* `ENNReal.toENNReal_log_one_add_inv_add_le`: the tangent inequality for `x ↦ log (1 + x⁻¹)` between
  `x` and `(1 - t) * x + t * y`, for all `x` and `y` in `ℝ≥0∞` and `t < 1`.
-/

public section

open scoped ENNReal NNReal

namespace Real

/-- The trapezoidal upper bound: for `a > 0`, `log (1 + 1 / a) ≤ (2a + 1) / (2a (a + 1))`. -/
theorem log_one_add_inv_le {a : ℝ} (ha : 0 < a) :
    log (1 + a⁻¹) ≤ (2 * a + 1) / (2 * a * (a + 1)) := by
  set y : ℝ := 1 / (2 * a + 1) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by positivity)]; linarith
  have hy2 : y ^ 2 < 1 := by nlinarith
  have hg : HasSum (fun k : ℕ ↦ 2 * y * (y ^ 2) ^ k) (2 * y * (1 - y ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left (2 * y)
  have hle := hasSum_le (fun k : ℕ ↦ ?_) (hasSum_log_one_add_inv ha) hg
  · have h1 : (2 * a + 1) ≠ 0 := by positivity
    have h2 : 1 - y ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2 := by
      rw [hy]
      field_simp
      ring
    refine hle.trans_eq ?_
    rw [h2, hy]
    field_simp
    norm_num
  · rw [← hy, pow_succ, pow_mul]
    have hk : 1 / (2 * (k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [k.cast_nonneg (α := ℝ)]
    have : 0 ≤ (y ^ 2) ^ k * y := by positivity
    nlinarith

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

/-- The logarithm `log (1 + 1 / a)` is nonnegative for `a ≥ 0`. -/
theorem log_one_add_inv_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ log (1 + a⁻¹) :=
  log_nonneg (by linarith [inv_nonneg.2 ha])

/-- An elementary lower bound: for `a > 0`, `1 / (1 + a) ≤ log (1 + 1 / a)`. -/
theorem inv_one_add_le_log_one_add_inv {a : ℝ} (ha : 0 < a) : (1 + a)⁻¹ ≤ log (1 + a⁻¹) := by
  refine le_trans (le_of_eq ?_) (one_sub_inv_le_log_of_pos (by positivity))
  field_simp
  ring

/-- An upper bound on the increments of `x ↦ log (1 + 1 / x)`: for `x, z > 0`,
`log (1 + 1 / z) - log (1 + 1 / x) ≤ (x - z) / (z (1 + x))`. -/
theorem log_one_add_inv_sub_log_one_add_inv_le {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    log (1 + z⁻¹) - log (1 + x⁻¹) ≤ (x - z) / (z * (1 + x)) := by
  rw [← log_div (by positivity) (by positivity)]
  refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  field_simp
  ring

/-- The square of the difference of `1 / (1 + x)` and `1 / (1 + y)`, as a single fraction. -/
theorem sq_inv_one_add_sub_inv_one_add {x y : ℝ} (hx : 1 + x ≠ 0) (hy : 1 + y ≠ 0) :
    ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2 = (x - y) ^ 2 / ((1 + x) ^ 2 * (1 + y) ^ 2) := by
  field_simp
  ring

/-- For `x, y ≥ 0`, the square of the difference of `1 / (1 + x)` and `1 / (1 + y)` is at most
`1`. -/
theorem sq_inv_one_add_sub_inv_one_add_le_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2 ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).2 <| abs_sub_le_of_nonneg_of_le
    (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    (by positivity) (inv_le_one_of_one_le₀ (by linarith))

/-- For positive real numbers `x` and `y`, a lower bound on the sum of their two ratios with weights
`a, b ∈ [0, 1]`: up to an error controlled by the deficits `1 - a` and `1 - b`, it exceeds `2` by at
least the square of `1 / (1 + x) - 1 / (1 + y)`. -/
theorem two_add_sq_inv_one_add_sub_inv_one_add_le {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha0 : 0 ≤ a) (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    2 + ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2 ≤ y / x * a + x / y * b + (3 * (1 - a) + 3 * (1 - b)) := by
  have hd_eq := sq_inv_one_add_sub_inv_one_add
    (by positivity : 1 + x ≠ 0) (by positivity : 1 + y ≠ 0)
  have hd1 := sq_inv_one_add_sub_inv_one_add_le_one hx.le hy.le
  set d := ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2
  have h_ratio : y / x + x / y = 2 + (x - y) ^ 2 / (x * y) := by field_simp; ring
  have hd_le : d ≤ (x - y) ^ 2 / (x * y) := by
    have : x * y ≤ (1 + x) ^ 2 * (1 + y) ^ 2 := by gcongr <;> nlinarith
    rw [hd_eq]
    gcongr
  -- bound the two weights below by their minimum
  set m := min a b
  have hma : m ≤ a := min_le_left _ _
  have hmb : m ≤ b := min_le_right _ _
  have : m ≤ 1 := hma.trans ha
  have : 0 ≤ m := le_min ha0 hb0
  have h1 : 1 - m ≤ (1 - a) + (1 - b) := by rcases min_choice a b with h | h <;> linarith
  have h2 : (y / x + x / y) * m ≤ y / x * a + x / y * b := by
    rw [add_mul]
    gcongr
  have h3 : (2 + d) * m ≤ (y / x + x / y) * m := by rw [h_ratio]; gcongr
  nlinarith

/-- Uniform convexity of `x ↦ log (1 + 1 / x)` at midpoints: for `x, y > 0`, the value at the
midpoint is smaller than the mean of the values at `x` and `y` by at least a tenth of the square of
`1 / (1 + x) - 1 / (1 + y)`. -/
theorem log_one_add_inv_midpoint_add_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log (1 + (2⁻¹ * x + 2⁻¹ * y)⁻¹) + 10⁻¹ * ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2
      ≤ 2⁻¹ * log (1 + x⁻¹) + 2⁻¹ * log (1 + y⁻¹) := by
  have hd_eq := sq_inv_one_add_sub_inv_one_add
    (by positivity : 1 + x ≠ 0) (by positivity : 1 + y ≠ 0)
  have hd1 := sq_inv_one_add_sub_inv_one_add_le_one hx.le hy.le
  set d := ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2
  have hd0 : 0 ≤ d := sq_nonneg _
  -- the product of the values at `x` and `y` exceeds the square of the value at the midpoint
  have h_mul : (1 + (2⁻¹ * x + 2⁻¹ * y)⁻¹) ^ 2 * (1 + d / 4) ≤ (1 + x⁻¹) * (1 + y⁻¹) := by
    have h_eq : (1 + x⁻¹) * (1 + y⁻¹) = (1 + (2⁻¹ * x + 2⁻¹ * y)⁻¹) ^ 2 *
        (1 + (x - y) ^ 2 * (x + y + 1) / (x * y * (x + y + 2) ^ 2)) := by
      field_simp
      ring
    rw [h_eq]
    gcongr ?_ * (1 + ?_)
    rw [hd_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : x * y * (x + y + 2) ^ 2 ≤ (x + y + 1) * ((1 + x) ^ 2 * (1 + y) ^ 2 * 4) := by
      have h1 : x * y ≤ (1 + x) * (1 + y) := by nlinarith
      have h2 : x + y + 2 ≤ 2 * ((1 + x) * (1 + y)) := by nlinarith [mul_pos hx hy]
      have h3 : x + y + 2 ≤ 2 * (x + y + 1) := by linarith
      calc x * y * (x + y + 2) ^ 2 = (x * y) * (x + y + 2) * (x + y + 2) := by ring
        _ ≤ ((1 + x) * (1 + y)) * (2 * ((1 + x) * (1 + y))) * (2 * (x + y + 1)) := by gcongr
        _ = _ := by ring
    calc (x - y) ^ 2 * (x * y * (x + y + 2) ^ 2)
        ≤ (x - y) ^ 2 * ((x + y + 1) * ((1 + x) ^ 2 * (1 + y) ^ 2 * 4)) := by gcongr
      _ = _ := by ring
  have h_log : d / 5 ≤ log (1 + d / 4) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
    have : 1 - (1 + d / 4)⁻¹ = d / (4 + d) := by field_simp; ring
    rw [this]
    gcongr
    linarith
  have := log_le_log (by positivity) h_mul
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow] at this
  push_cast at this
  linarith

end Real

/-- For finite `x` and `y` in `ℝ≥0∞`, the square of the distance between `1 / (1 + x)` and
`1 / (1 + y)` is the corresponding real square for `x.toReal` and `y.toReal`. -/
theorem ENNReal.sq_eNorm_toReal_inv_one_add_sub {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) :
    ‖(1 + x)⁻¹.toReal - (1 + y)⁻¹.toReal‖ₑ ^ 2
      = .ofReal (((1 + x.toReal)⁻¹ - (1 + y.toReal)⁻¹) ^ 2) := by
  rw [ENNReal.toReal_inv_one_add hx, ENNReal.toReal_inv_one_add hy, Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- For positive and finite `x` and `y` in `ℝ≥0∞`, a lower bound on the sum of their two ratios with
weights `a, b ≤ 1`: up to an error controlled by the deficits `1 - a` and `1 - b`, it exceeds `2` by
at least the square of the distance between `1 / (1 + x)` and `1 / (1 + y)`. -/
theorem ENNReal.two_add_sq_eNorm_toReal_inv_one_add_sub_le {x y a b : ℝ≥0∞} (hx0 : x ≠ 0)
    (hx : x ≠ ∞) (hy0 : y ≠ 0) (hy : y ≠ ∞) (ha : a ≤ 1) (hb : b ≤ 1) :
    2 + ‖(1 + x)⁻¹.toReal - (1 + y)⁻¹.toReal‖ₑ ^ 2
      ≤ y / x * a + x / y * b + (3 * (1 - a) + 3 * (1 - b)) := by
  rw [ENNReal.sq_eNorm_toReal_inv_one_add_sub hx hy]
  lift a to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top ha
  lift b to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hb
  have ha' : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  have hx_pos := ENNReal.toReal_pos hx0 hx
  have hy_pos := ENNReal.toReal_pos hy0 hy
  have h := ENNReal.ofReal_le_ofReal
    (Real.two_add_sq_inv_one_add_sub_inv_one_add_le hx_pos hy_pos a.coe_nonneg ha' b.coe_nonneg hb')
  have : 0 ≤ 1 - (a : ℝ) := sub_nonneg.2 ha'
  have : 0 ≤ 1 - (b : ℝ) := sub_nonneg.2 hb'
  simpa (disch := first | positivity | assumption) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ENNReal.ofReal_sub, ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal] using h

/-- On positive real numbers, the function `x ↦ log (1 + 1 / x)` from `[0, ∞]` to `[0, ∞]` is the
real one. -/
theorem ENNReal.toENNReal_log_one_add_inv_ofReal {x : ℝ} (hx : 0 < x) :
    (ENNReal.log (1 + (ENNReal.ofReal x)⁻¹)).toENNReal = .ofReal (Real.log (1 + x⁻¹)) := by
  rw [← ENNReal.ofReal_inv_of_pos hx, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.log_ofReal_of_pos (by positivity),
    EReal.real_coe_toENNReal]

/-- The case of `ENNReal.toENNReal_log_one_add_inv_midpoint_add_le` with one point at `∞`, where
`(1 + ∞)⁻¹ = 0`. -/
private theorem ENNReal.inv_mul_sq_eNorm_toReal_inv_one_add_le (x : ℝ≥0∞) :
    10⁻¹ * ‖(1 + x)⁻¹.toReal‖ₑ ^ 2 ≤ 2⁻¹ * (ENNReal.log (1 + x⁻¹)).toENNReal := by
  induction x using ENNReal.cases_top_zero_ofReal with
  | top => simp
  | zero => simp [ENNReal.mul_top]
  | ofReal x hx =>
    rw [ENNReal.toENNReal_log_one_add_inv_ofReal hx,
      ENNReal.toReal_inv_one_add ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx.le,
      Real.eNorm_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    gcongr ?_ * ENNReal.ofReal ?_
    · exact ENNReal.inv_le_inv.2 (by norm_num)
    · refine le_trans (pow_le_of_le_one (by positivity) ?_ two_ne_zero)
        (Real.inv_one_add_le_log_one_add_inv hx)
      exact inv_le_one_of_one_le₀ (by linarith)

/-- Uniform convexity of `x ↦ log (1 + 1 / x)` at midpoints, for `x, y ∈ [0, ∞]`: the value at the
midpoint is smaller than the mean of the values at `x` and `y` by at least a tenth of the square of
the distance between `1 / (1 + x)` and `1 / (1 + y)`. -/
theorem ENNReal.toENNReal_log_one_add_inv_midpoint_add_le (x y : ℝ≥0∞) :
    (ENNReal.log (1 + (2⁻¹ * x + 2⁻¹ * y)⁻¹)).toENNReal
        + 10⁻¹ * ‖(1 + x)⁻¹.toReal - (1 + y)⁻¹.toReal‖ₑ ^ 2
      ≤ 2⁻¹ * (ENNReal.log (1 + x⁻¹)).toENNReal + 2⁻¹ * (ENNReal.log (1 + y⁻¹)).toENNReal := by
  induction x using ENNReal.cases_top_zero_ofReal with
  | top => simpa [ENNReal.mul_top] using ENNReal.inv_mul_sq_eNorm_toReal_inv_one_add_le y
  | zero => simp [ENNReal.mul_top]
  | ofReal x hx =>
    induction y using ENNReal.cases_top_zero_ofReal with
    | top =>
      simpa [ENNReal.mul_top] using ENNReal.inv_mul_sq_eNorm_toReal_inv_one_add_le (.ofReal x)
    | zero => simp [ENNReal.mul_top]
    | ofReal y hy =>
      rw [ENNReal.sq_eNorm_toReal_inv_one_add_sub ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hx.le, ENNReal.toReal_ofReal hy.le]
      have h := ENNReal.ofReal_le_ofReal (Real.log_one_add_inv_midpoint_add_le hx hy)
      have := Real.log_one_add_inv_nonneg hx.le
      have := Real.log_one_add_inv_nonneg hy.le
      have := Real.log_one_add_inv_nonneg (a := 2⁻¹ * x + 2⁻¹ * y) (by positivity)
      simpa (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
        ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_ofNat,
        ← ENNReal.toENNReal_log_one_add_inv_ofReal] using h

/-- The tangent inequality for `x ↦ log (1 + 1 / x)` on `[0, ∞]`, between `x` and
`z = (1 - t) x + t y` with `t < 1`. For finite and positive values it says that
`log (1 + 1 / x) - log (1 + 1 / z)` is at least `t (y - x) / (z (1 + x))`; it is stated here without
subtraction. -/
theorem ENNReal.toENNReal_log_one_add_inv_add_le (x y : ℝ≥0∞) {t : ℝ≥0∞} (ht : t < 1) :
    (ENNReal.log (1 + ((1 - t) * x + t * y)⁻¹)).toENNReal
        + t * (y / (((1 - t) * x + t * y) * (1 + x)))
      ≤ (ENNReal.log (1 + x⁻¹)).toENNReal + t * (x / (((1 - t) * x + t * y) * (1 + x))) := by
  obtain rfl | ht0 := eq_or_ne t 0
  · simp
  induction x using ENNReal.cases_top_zero_ofReal with
  | top => simp [ENNReal.mul_top, (tsub_pos_of_lt ht).ne', ENNReal.div_top]
  | zero => simp
  | ofReal x hx =>
    obtain rfl | hy := eq_or_ne y ∞
    · simp [ENNReal.mul_top, ht0]
    lift y to ℝ≥0 using hy
    lift t to ℝ≥0 using ht.ne_top
    have ht' : (t : ℝ) < 1 := by exact_mod_cast ht
    have : 0 < 1 - (t : ℝ) := sub_pos.2 ht'
    have hz : 0 < (1 - (t : ℝ)) * x + t * y := by positivity
    have h_real : Real.log (1 + ((1 - t) * x + t * y)⁻¹) +
          t * (y / (((1 - t) * x + t * y) * (1 + x)))
        ≤ Real.log (1 + x⁻¹) + t * (x / (((1 - t) * x + t * y) * (1 + x))) := by
      have h_sub := Real.log_one_add_inv_sub_log_one_add_inv_le hx hz
      have h_eq : (x - ((1 - t) * x + t * y)) / (((1 - t) * x + t * y) * (1 + x))
          = t * (x / (((1 - t) * x + t * y) * (1 + x)))
            - t * (y / (((1 - t) * x + t * y) * (1 + x))) := by ring
      linarith
    have h := ENNReal.ofReal_le_ofReal h_real
    have := Real.log_one_add_inv_nonneg hx.le
    have := Real.log_one_add_inv_nonneg hz.le
    simpa (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_sub,
      ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal,
      ← ENNReal.toENNReal_log_one_add_inv_ofReal] using h
