/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Vertical heat flux in Rayleigh–Bénard convection

For stationary, horizontally uniform profiles the Nusselt number is the vertical average
of the heat flux. The conductive contribution depends only on the plate temperatures.
Rescaling the height to one multiplies the average flux by the original height.
-/

public section

open MeasureTheory Set intervalIntegral
open scoped Interval

namespace TauCeti.RayleighBenard

/-- Vertical heat flux for vertical velocity `w` and temperature `T` as functions of height. -/
noncomputable def verticalHeatFlux (w T : ℝ → ℝ) (z : ℝ) : ℝ :=
  w z * T z - deriv T z

/-- Splitting the Nusselt number into convective transport and the plate temperature drop. -/
theorem average_verticalHeatFlux {H : ℝ} {w T : ℝ → ℝ}
    (hc : ContinuousOn T [[0, H]]) (hd : ∀ z ∈ uIoo 0 H, DifferentiableAt ℝ T z)
    (hi : IntervalIntegrable (deriv T) volume 0 H)
    (hw : IntervalIntegrable (fun z => w z * T z) volume 0 H) :
    (⨍ z in (0 : ℝ)..H, verticalHeatFlux w T z) =
      (⨍ z in (0 : ℝ)..H, w z * T z) + (T 0 - T H) / H := by
  unfold verticalHeatFlux
  rw [interval_average_eq_div, interval_average_eq_div, integral_sub hw hi,
    integral_deriv_eq_sub_uIoo hc hd hi, sub_zero, sub_div, sub_eq_add_neg, ← neg_div, neg_sub]

/-- In the unit layer the velocity scales by `H` and the temperature is pulled back.
The resulting Nusselt number is the physical normalization of the original one. -/
theorem average_verticalHeatFlux_rescale (H : ℝ) (w T : ℝ → ℝ) :
    (⨍ z in (0 : ℝ)..1, verticalHeatFlux (fun y => H * w (H * y)) (fun y => T (H * y)) z) =
      H * (⨍ z in (0 : ℝ)..H, verticalHeatFlux w T z) := by
  have h (z : ℝ) :
      verticalHeatFlux (fun y => H * w (H * y)) (fun y => T (H * y)) z =
        H * verticalHeatFlux w T (H * z) := by
    unfold verticalHeatFlux
    rw [deriv_comp_mul_left H T, smul_eq_mul, mul_sub, mul_assoc]
  simp only [h, interval_average_eq, sub_zero, inv_one, one_mul,
    intervalIntegral.integral_const_mul, smul_eq_mul]
  by_cases hH : H = 0
  · simp [hH]
  rw [integral_comp_mul_left (verticalHeatFlux w T) hH, mul_zero, mul_one, smul_eq_mul]

/-- Pure conduction between plates at temperatures one and zero has Nusselt number `1 / H`.
In particular the unit-height value is one. -/
theorem average_verticalHeatFlux_conduction (H : ℝ) :
    (⨍ z in (0 : ℝ)..H, verticalHeatFlux 0 (fun y => 1 - y / H) z) = 1 / H := by
  have h (z : ℝ) : verticalHeatFlux 0 (fun y => 1 - y / H) z = 1 / H := by
    simp [verticalHeatFlux, ((hasDerivAt_id' z).div_const H |>.const_sub 1).deriv]
  simp only [h, interval_average_eq, sub_zero, intervalIntegral.integral_const, smul_eq_mul]
  by_cases hH : H = 0
  · simp [hH]
  exact inv_mul_cancel_left₀ hH _

end TauCeti.RayleighBenard
