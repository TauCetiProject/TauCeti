/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integral of `√(t² - a²)` beyond the root `a`

For `0 ≤ a ≤ x` the integral `∫ₐˣ √(t² - a²) dt` is the area under the upper branch of the
hyperbola `s² = t² - a²` from its vertex. This file computes it in closed form,
`(x √(x² - a²) - a² arcosh (x / a)) / 2`, bounds it below by `(x - a)² / 2`, shows that it is
strictly increasing in `x ≥ a`, and finds its behaviour at the vertex: since
`√(t² - a²) = √(t - a) √(t + a)` lies between `√(2a) √(t - a)` and `√(x + a) √(t - a)` on
`[a, x]`, and `∫ₐˣ √(t - a) dt = (2 / 3) (x - a)^(3/2)`,
`(∫ₐˣ √(t² - a²) dt) / (x - a)^(3/2) → (2 / 3) √(2a)` as `x ↓ a`.

For `a = 2`, `β > 0` and `x ≥ 2`, multiplying this integral by `β / 2` gives the finite branch
`J_β(x) = (β / 2) ∫₂ˣ √(t² - 4) dt` of the rate function of the largest eigenvalue of the
Gaussian beta ensemble, and its edge behaviour `J_β(x) ~ (2β / 3) (x - 2)^(3/2)` is `β / 2` times
the case `a = 2` of the last limit.

## Main declarations

* `TauCeti.integral_sqrt_sub`: `∫ₐˣ √(t - a) dt = (2 / 3) (x - a)^(3/2)`.
* `TauCeti.integral_sqrt_sq_sub_sq`: the closed form of `∫ₐˣ √(t² - a²) dt`.
* `TauCeti.sq_sub_div_two_le_integral_sqrt_sq_sub_sq`: the lower bound `(x - a)² / 2`.
* `TauCeti.strictMonoOn_integral_sqrt_sq_sub_sq` and `TauCeti.integral_sqrt_sq_sub_sq_pos`: the
  integral is strictly increasing on `[a, ∞)`, hence positive for `x > a`.
* `TauCeti.tendsto_integral_sqrt_sq_sub_sq_div_rpow`: the behaviour at the vertex.
-/

public section

open Filter Topology MeasureTheory Set Real

namespace TauCeti

variable {a x : ℝ}

/-- `∫ₐˣ √(t - a) dt = (2 / 3) (x - a)^(3/2)`. -/
theorem integral_sqrt_sub (a x : ℝ) :
    ∫ t in a..x, √(t - a) = 2 / 3 * (x - a) ^ (3 / 2 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_right (fun t ↦ √t), sub_self]
  simp_rw [sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num [zero_rpow]
  ring

/-- **The integral of `√(t² - a²)`.** For `0 ≤ a ≤ x`,
`∫ₐˣ √(t² - a²) dt = (x √(x² - a²) - a² arcosh (x / a)) / 2`. -/
theorem integral_sqrt_sq_sub_sq (ha : 0 ≤ a) (hx : a ≤ x) :
    ∫ t in a..x, √(t ^ 2 - a ^ 2) =
      (x * √(x ^ 2 - a ^ 2) - a ^ 2 * arcosh (x / a)) / 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · -- For `a = 0` the integrand is `|t| = t` on `[0, x]`.
    have h : ∫ t in (0 : ℝ)..x, √(t ^ 2 - 0 ^ 2) = ∫ t in (0 : ℝ)..x, t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hx] at ht
        simp [sqrt_sq ht.1]
    rw [h, integral_id]
    simp [sqrt_sq hx]
    ring
  have hi : Continuous fun t : ℝ ↦ √(t ^ 2 - a ^ 2) := by fun_prop
  have hF : ∫ t in a..x, √(t ^ 2 - a ^ 2) =
      (fun y ↦ (y * √(y ^ 2 - a ^ 2) - a ^ 2 * arcosh (y / a)) / 2) x -
        (fun y ↦ (y * √(y ^ 2 - a ^ 2) - a ^ 2 * arcosh (y / a)) / 2) a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun y ↦ (y * √(y ^ 2 - a ^ 2) - a ^ 2 * arcosh (y / a)) / 2) hx ?_
      (fun y hy ↦ ?_) (hi.intervalIntegrable _ _)
    · have harcosh : ContinuousOn (fun y ↦ arcosh (y / a)) (Icc a x) :=
        continuousOn_arcosh.comp (continuous_id.div_const a).continuousOn fun y hy ↦
          (one_le_div₀ ha).2 hy.1
      exact ((continuous_id.mul hi).continuousOn.sub (continuousOn_const.mul harcosh)).div_const 2
    · have hay : a < y := hy.1
      have hpos : 0 < y ^ 2 - a ^ 2 := by nlinarith
      have hsq : √(y ^ 2 - a ^ 2) ^ 2 = y ^ 2 - a ^ 2 := sq_sqrt hpos.le
      have h1 : 1 < y / a := (one_lt_div ha).2 hay
      -- The derivative of `arcosh (y / a)` is `1 / √(y² - a²)`.
      have hsqrt : √((y / a) ^ 2 - 1) = √(y ^ 2 - a ^ 2) / a := by
        rw [show (y / a) ^ 2 - 1 = (y ^ 2 - a ^ 2) / a ^ 2 by field_simp,
          sqrt_div' _ (sq_nonneg a), sqrt_sq ha.le]
      have hd := (((hasDerivAt_id y).mul (((hasDerivAt_id y).pow 2).sub_const (a ^ 2) |>.sqrt
        hpos.ne')).sub (((hasDerivAt_arcosh h1).comp y ((hasDerivAt_id y).div_const a)).const_mul
          (a ^ 2))).div_const 2
      convert hd using 1
      · funext z
        simp
      · rw [hsqrt]
        simp only [id, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
        field_simp
        nlinarith [hsq]
  simpa [sub_self, div_self ha.ne'] using hF

/-- **A quadratic lower bound.** For `0 ≤ a ≤ x`, `(x - a)² / 2 ≤ ∫ₐˣ √(t² - a²) dt`, since
`t - a ≤ √(t² - a²)` for `t ≥ a ≥ 0`. -/
theorem sq_sub_div_two_le_integral_sqrt_sq_sub_sq (ha : 0 ≤ a) (hx : a ≤ x) :
    (x - a) ^ 2 / 2 ≤ ∫ t in a..x, √(t ^ 2 - a ^ 2) := by
  have hlin : ∫ t in a..x, (t - a) = (x - a) ^ 2 / 2 := by
    simp [intervalIntegral.integral_comp_sub_right fun t ↦ t]
  rw [← hlin]
  refine intervalIntegral.integral_mono_on hx ((continuous_sub_right a).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
  rw [le_sqrt (sub_nonneg.2 ht.1) (by nlinarith [ht.1])]
  nlinarith [ht.1]

/-- The integral `∫ₐˣ √(t² - a²) dt` is strictly increasing in `x ≥ a`, for `0 ≤ a`. -/
theorem strictMonoOn_integral_sqrt_sq_sub_sq (ha : 0 ≤ a) :
    StrictMonoOn (fun x ↦ ∫ t in a..x, √(t ^ 2 - a ^ 2)) (Ici a) := by
  intro x hx y _ hxy
  have hi : Continuous fun t : ℝ ↦ √(t ^ 2 - a ^ 2) := by fun_prop
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable a x)
    (hi.intervalIntegrable x y), lt_add_iff_pos_right]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi.intervalIntegrable x y)
    (fun t ht ↦ sqrt_pos.2 ?_) hxy
  have hat : a < t := lt_of_le_of_lt hx ht.1
  nlinarith

/-- The integral `∫ₐˣ √(t² - a²) dt` is positive for `0 ≤ a < x`. -/
theorem integral_sqrt_sq_sub_sq_pos (ha : 0 ≤ a) (hx : a < x) :
    0 < ∫ t in a..x, √(t ^ 2 - a ^ 2) := by
  simpa using strictMonoOn_integral_sqrt_sq_sub_sq ha self_mem_Ici hx.le hx

/-- **The behaviour of `∫ₐˣ √(t² - a²) dt` at the vertex.** As `x ↓ a`,
`(∫ₐˣ √(t² - a²) dt) / (x - a)^(3/2) → (2 / 3) √(2a)`: on `[a, x]`, `√(t² - a²)` lies between
`√(2a) √(t - a)` and `√(x + a) √(t - a)`. -/
theorem tendsto_integral_sqrt_sq_sub_sq_div_rpow (a : ℝ) :
    Tendsto (fun x ↦ (∫ t in a..x, √(t ^ 2 - a ^ 2)) / (x - a) ^ (3 / 2 : ℝ)) (𝓝[>] a)
      (𝓝 (2 / 3 * √(2 * a))) := by
  have hi : Continuous fun t : ℝ ↦ √(t ^ 2 - a ^ 2) := by fun_prop
  have hsplit : ∀ t, a ≤ t → √(t ^ 2 - a ^ 2) = √(t - a) * √(t + a) := fun t ht ↦ by
    rw [← sqrt_mul (sub_nonneg.2 ht)]
    ring_nf
  -- The upper comparison function `(2 / 3) √(x + a)` tends to `(2 / 3) √(2a)`.
  have hup : Tendsto (fun x ↦ 2 / 3 * √(x + a)) (𝓝[>] a) (𝓝 (2 / 3 * √(2 * a))) := by
    have : Tendsto (fun x ↦ 2 / 3 * √(x + a)) (𝓝 a) (𝓝 (2 / 3 * √(a + a))) :=
      ((continuous_sqrt.comp (continuous_id.add continuous_const)).const_mul _).tendsto a
    rw [show 2 * a = a + a by ring]
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
    have hpow : 0 < (x - a) ^ (3 / 2 : ℝ) := rpow_pos_of_pos (sub_pos.2 hx) _
    rw [le_div_iff₀ hpow]
    have hlow : ∫ t in a..x, √(2 * a) * √(t - a) ≤ ∫ t in a..x, √(t ^ 2 - a ^ 2) :=
      intervalIntegral.integral_mono_on hx.le
        (Continuous.intervalIntegrable (by fun_prop) _ _) (hi.intervalIntegrable _ _)
        fun t ht ↦ by
          rw [hsplit t ht.1, mul_comm (√(t - a))]
          gcongr
          linarith [ht.1]
    rw [intervalIntegral.integral_const_mul, integral_sqrt_sub a x] at hlow
    linarith
  · filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
    have hpow : 0 < (x - a) ^ (3 / 2 : ℝ) := rpow_pos_of_pos (sub_pos.2 hx) _
    rw [div_le_iff₀ hpow]
    have hhigh : ∫ t in a..x, √(t ^ 2 - a ^ 2) ≤ ∫ t in a..x, √(x + a) * √(t - a) :=
      intervalIntegral.integral_mono_on hx.le (hi.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun t ht ↦ by
          rw [hsplit t ht.1, mul_comm (√(t - a))]
          gcongr
          linarith [ht.2]
    rw [intervalIntegral.integral_const_mul, integral_sqrt_sub a x] at hhigh
    linarith

end TauCeti
