/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet

/-!
# The integral of `log |cos φ - cos θ|` over a period

For every `φ`, `∫₀^{2π} log |cos φ - cos θ| dθ = -2π log 2`. Off the null set of angles with
`cos θ = cos φ`, the factorization `Real.log_abs_cos_sub_cos_eq` writes the integrand as a sum of
logarithmic distances on the unit circle, minus `log 2`, and the circle averages of these
distances vanish by Mathlib's `circleAverage (log ‖· - a‖) 0 1 = log⁺ ‖a‖`.

## Main results

* `Real.integral_log_abs_cos_sub_cos`: `∫₀^{2π} log |cos φ - cos θ| dθ = -2π log 2`.
-/

public section

open MeasureTheory ComplexConjugate

namespace Real

/-- `∫₀^{2π} log |cos φ - cos θ| dθ = -2π log 2`: the logarithmic potential of the uniform angle
law, read through the cosine. -/
theorem integral_log_abs_cos_sub_cos (φ : ℝ) :
    ∫ θ in 0..2 * π, log |cos φ - cos θ| = -(2 * π) * log 2 := by
  set a : ℂ := circleMap 0 1 φ
  have hia : CircleIntegrable (fun z ↦ log ‖z - a‖) 0 1 := by fun_prop
  have hib : CircleIntegrable (fun z ↦ log ‖z - conj a‖) 0 1 := by fun_prop
  have hI : IntervalIntegrable (fun θ ↦ log ‖circleMap 0 1 θ - a‖ +
      log ‖circleMap 0 1 θ - conj a‖) volume 0 (2 * π) :=
    (circleIntegrable_def _ 0 1).1 (hia.add hib)
  have hsum : circleAverage ((fun z ↦ log ‖z - a‖) + fun z ↦ log ‖z - conj a‖) 0 1 = 0 := by
    simp [circleAverage_add hia hib, circleAverage_log_norm_sub_const_eq_posLog, a]
  have hint : ∫ θ in 0..2 * π, (log ‖circleMap 0 1 θ - a‖ + log ‖circleMap 0 1 θ - conj a‖) =
      0 := by
    rw [circleAverage_def, smul_eq_mul, mul_eq_zero] at hsum
    simpa only [Pi.add_apply] using hsum.resolve_left (inv_ne_zero (by positivity))
  rw [intervalIntegral.integral_congr_ae
      ((ae_cos_ne (cos φ)).mono fun θ hθ _ ↦ log_abs_cos_sub_cos_eq hθ),
    intervalIntegral.integral_sub hI intervalIntegrable_const, intervalIntegral.integral_const,
    hint, smul_eq_mul]
  ring

end Real
