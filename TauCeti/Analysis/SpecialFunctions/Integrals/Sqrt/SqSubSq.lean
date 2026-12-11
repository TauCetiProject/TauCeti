/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The integral of `√(t² - a²)` beyond the root `a`

For `0 ≤ a ≤ x` the integral `∫ₐˣ √(t² - a²) dt` is the area under the upper branch of the
hyperbola `s² = t² - a²` from its vertex. This file computes it in closed form,
`(x √(x² - a²) - a² arcosh (x / a)) / 2`, bounds it below by `(x - a)² / 2`, shows that it is
strictly increasing in `x ≥ a`, and finds its behaviour at the vertex: since
`√(t² - a²) = √(t - a) √(t + a)` lies between `√(2a) √(t - a)` and `√(x + a) √(t - a)` on
`[a, x]`, and `∫ₐˣ √(t - a) dt = (2 / 3) (x - a)^(3/2)` (`TauCeti.integral_sqrt_sub_const`),
`(∫ₐˣ √(t² - a²) dt) / (x - a)^(3/2) → (2 / 3) √(2a)` as `x ↓ a`.

For `a = 2`, `β > 0` and `x ≥ 2`, multiplying this integral by `β / 2` gives the finite branch
`J_β(x) = (β / 2) ∫₂ˣ √(t² - 4) dt` of the rate function of the largest eigenvalue of the
Gaussian beta ensemble, and its edge behaviour `J_β(x) ~ (2β / 3) (x - 2)^(3/2)` is `β / 2` times
the case `a = 2` of the last limit.

## Main declarations

* `TauCeti.integral_sqrt_sq_sub_sq`: the closed form of `∫ₐˣ √(t² - a²) dt`.
* `TauCeti.sq_sub_div_two_le_integral_sqrt_sq_sub_sq`: the lower bound `(x - a)² / 2`.
* `TauCeti.strictMonoOn_integral_sqrt_sq_sub_sq` and `TauCeti.integral_sqrt_sq_sub_sq_pos`: the
  integral is strictly increasing on `[a, ∞)`, hence positive for `x > a`.
* `TauCeti.mul_rpow_le_integral_sqrt_sq_sub_sq` and
  `TauCeti.integral_sqrt_sq_sub_sq_le_mul_rpow`: the bounds
  `(2 / 3) √(2a) (x - a)^(3/2) ≤ ∫ₐˣ √(t² - a²) dt ≤ (2 / 3) √(x + a) (x - a)^(3/2)`.
* `TauCeti.tendsto_integral_sqrt_sq_sub_sq_div_rpow`: the behaviour at the vertex.
-/

public section

open Filter Topology MeasureTheory Set Real

namespace TauCeti

variable {a x : ℝ}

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
      have hdiv : (y / a) ^ 2 - 1 = (y ^ 2 - a ^ 2) / a ^ 2 := by field_simp
      have hsqrt : √((y / a) ^ 2 - 1) = √(y ^ 2 - a ^ 2) / a := by
        rw [hdiv, sqrt_div' _ (sq_nonneg a), sqrt_sq ha.le]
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

/-- **A lower bound at the vertex.** For `a ≤ x`,
`(2 / 3) √(2a) (x - a)^(3/2) ≤ ∫ₐˣ √(t² - a²) dt`, since on `[a, x]`,
`√(t² - a²) = √(t + a) √(t - a) ≥ √(2a) √(t - a)` and
`∫ₐˣ √(t - a) dt = (2 / 3) (x - a)^(3/2)`. -/
theorem mul_rpow_le_integral_sqrt_sq_sub_sq (hx : a ≤ x) :
    2 / 3 * √(2 * a) * (x - a) ^ (3 / 2 : ℝ) ≤ ∫ t in a..x, √(t ^ 2 - a ^ 2) := by
  rw [mul_right_comm, ← integral_sqrt_sub_const, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on hx (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
  rw [← sqrt_mul (sub_nonneg.2 ht.1)]
  exact sqrt_le_sqrt (by nlinarith [sq_nonneg (t - a)])

/-- **An upper bound at the vertex.** `∫ₐˣ √(t² - a²) dt ≤ (2 / 3) √(x + a) (x - a)^(3/2)`: for
`a ≤ x`, on `[a, x]`, `√(t² - a²) = √(t + a) √(t - a) ≤ √(x + a) √(t - a)` and
`∫ₐˣ √(t - a) dt = (2 / 3) (x - a)^(3/2)`; for `x < a` the integral is nonpositive and the real
power `(x - a)^(3/2)` of a negative number is `0`. -/
theorem integral_sqrt_sq_sub_sq_le_mul_rpow (a x : ℝ) :
    ∫ t in a..x, √(t ^ 2 - a ^ 2) ≤ 2 / 3 * √(x + a) * (x - a) ^ (3 / 2 : ℝ) := by
  rcases lt_or_ge x a with hx | hx
  · -- The real power `(x - a)^(3/2) = (x - a) √(x - a)` of a negative number is `0`.
    have hpow : (x - a) ^ (3 / 2 : ℝ) = 0 := by
      rw [rpow_three_div_two_eq_mul_sqrt, sqrt_eq_zero'.2 (sub_neg.2 hx).le, mul_zero]
    simp only [hpow, mul_zero]
    rw [intervalIntegral.integral_symm, neg_nonpos]
    exact intervalIntegral.integral_nonneg hx.le fun _ _ ↦ sqrt_nonneg _
  rw [mul_right_comm, ← integral_sqrt_sub_const, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on hx (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
  rw [← sqrt_mul (sub_nonneg.2 ht.1)]
  exact sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2)])

/-- **The behaviour of `∫ₐˣ √(t² - a²) dt` at the vertex.** As `x ↓ a`,
`(∫ₐˣ √(t² - a²) dt) / (x - a)^(3/2) → (2 / 3) √(2a)`: divide the bounds
`TauCeti.mul_rpow_le_integral_sqrt_sq_sub_sq` and `TauCeti.integral_sqrt_sq_sub_sq_le_mul_rpow`
by `(x - a)^(3/2)` and squeeze. -/
theorem tendsto_integral_sqrt_sq_sub_sq_div_rpow (a : ℝ) :
    Tendsto (fun x ↦ (∫ t in a..x, √(t ^ 2 - a ^ 2)) / (x - a) ^ (3 / 2 : ℝ)) (𝓝[>] a)
      (𝓝 (2 / 3 * √(2 * a))) := by
  -- The upper comparison function `(2 / 3) √(x + a)` tends to `(2 / 3) √(2a)`.
  have hup : Tendsto (fun x ↦ 2 / 3 * √(x + a)) (𝓝[>] a) (𝓝 (2 / 3 * √(2 * a))) := by
    have : Tendsto (fun x ↦ 2 / 3 * √(x + a)) (𝓝 a) (𝓝 (2 / 3 * √(a + a))) :=
      ((continuous_sqrt.comp (continuous_id.add continuous_const)).const_mul _).tendsto a
    rw [two_mul]
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
  · exact (le_div_iff₀ (rpow_pos_of_pos (sub_pos.2 hx) _)).2
      (mul_rpow_le_integral_sqrt_sq_sub_sq hx.le)
  · exact (div_le_iff₀ (rpow_pos_of_pos (sub_pos.2 hx) _)).2
      (integral_sqrt_sq_sub_sq_le_mul_rpow a x)

end TauCeti
