/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere.BoundedSupport

/-!
# Radial integrals in three-dimensional Euclidean space

The unit sphere of `ℝ³` has area `4 π`, so in polar coordinates the integral of a radial function
is `∫ g(‖x‖) dx = 4 π ∫₀^∞ r² g(r) dr`. If `g` vanishes beyond a radius `R` this is an integral
over `(0, R)`, which can be evaluated as an interval integral of real functions.

## Main results

* `TauCeti.lintegral_fun_norm_fin_three`: the formula for measurable `g : ℝ → ℝ≥0∞`.
* `TauCeti.lintegral_fun_norm_fin_three_of_forall_lt_eq_zero`: the formula for `g` vanishing
  beyond `R`, with the interval integral of a real function `q` such that `r² g(r) = q(r)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Real

namespace TauCeti

/-- The unit sphere of `ℝ³`, whose area is three times the volume of the unit ball, has area
`4 π`. -/
private theorem three_mul_volume_ball_fin_three :
    ((3 : ℕ) : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      ENNReal.ofReal (4 * π) := by
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg 3)]
  congr 1
  push_cast
  ring

/-- The integral of a radial function on `ℝ³` is `4 π ∫₀^∞ r² g(r) dr`. -/
theorem lintegral_fun_norm_fin_three {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ =
      ENNReal.ofReal (4 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * g r := by
  rw [lintegral_fun_norm_addHaar hg, finrank_euclideanSpace_fin, three_mul_volume_ball_fin_three]

/-- The integral of a radial function on `ℝ³` whose profile `g` vanishes beyond the radius `R` is
`4 π ∫₀^R q(r) dr`, where `q ≥ 0` is a real function equal to `r² g(r)` on `(0, R]`. This is
`TauCeti.lintegral_fun_norm_addHaar_of_forall_lt_eq_zero` in dimension three. -/
theorem lintegral_fun_norm_fin_three_of_forall_lt_eq_zero {g : ℝ → ℝ≥0∞} {R : ℝ} (hR : 0 ≤ R)
    (hgR : ∀ r, R < r → g r = 0) {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 R)
    (hq0 : ∀ r ∈ Ioc 0 R, 0 ≤ q r)
    (hgq : ∀ r ∈ Ioc 0 R, ENNReal.ofReal (r ^ 2) * g r = ENNReal.ofReal (q r)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ = ENNReal.ofReal (4 * π * ∫ r in 0..R, q r) := by
  rw [lintegral_fun_norm_addHaar_of_forall_lt_eq_zero hR hgR hq hq0
      (by simpa only [finrank_euclideanSpace_fin] using hgq),
    finrank_euclideanSpace_fin, three_mul_volume_ball_fin_three,
    ← ENNReal.ofReal_mul (by positivity)]

end TauCeti
