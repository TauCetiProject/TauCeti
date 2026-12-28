/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.InformationTheory.DeGrootInfo.Fun
import TauCeti.InformationTheory.DeGrootInfo.IntegralRepresentation

/-!
# Two integral representations by hockey-stick functions

The functions `|1 - t|` of the total variation distance and `t log t + 1 - t` of the
Kullback–Leibler divergence, as averages of the hockey-stick functions `deGrootInfoFun 1 y`. The
curvature measure of the first is `2 δ₁`. That of the second is `dy / y` on `(0, ∞)`. It has
infinite mass near `0`, but the formula holds at the boundary point `t = 0` too.
-/

public section

open InformationTheory MeasureTheory Set

namespace TauCeti

/-- The function `|1 - t|` of the total variation distance is `t - 1` plus twice the hockey-stick
function with weights `(1, 1)`, which is `(1 - t)⁺`. The affine term `t - 1` has integral `0` along
the likelihood ratio of two measures of the same mass. -/
theorem abs_one_sub_eq_add_two_mul_deGrootInfoFun (t : ℝ) :
    |1 - t| = t - 1 + 2 * deGrootInfoFun 1 1 t := by
  rw [deGrootInfoFun_of_le le_rfl, one_mul]
  rcases le_total t 1 with h | h
  · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring

/-- The function `t log t + 1 - t` of the Kullback–Leibler divergence is the average of the
hockey-stick functions with weights `(1, y)` against `dy / y` on `(0, ∞)`. -/
theorem klFun_eq_integral_deGrootInfoFun {t : ℝ} (ht : 0 ≤ t) :
    klFun t =
      ∫ y, deGrootInfoFun 1 y t ∂volume.withDensity fun y ↦ ENNReal.ofReal y⁻¹ := by
  have hS (x : ℝ) (hx : x ∈ interior (Ici (0 : ℝ))) : x ≠ 0 := by
    rw [interior_Ici] at hx
    exact ne_of_gt hx
  have h := convexOn_klFun.eq_add_integral_deGrootInfoFun (by simp) (mem_Ici.2 ht)
    continuous_klFun.continuousWithinAt fun x hx y hy hxy ↦
      convexOn_klFun.withDensity_Ioc_eq_ofReal_rightDeriv_sub
        (fun z hz ↦ hasDerivAt_klFun (hS z hz)) (fun z hz ↦ Real.hasDerivAt_log (hS z hz))
        hx hy hxy
  simpa [klFun_one] using h

end TauCeti
