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
Kullback–Leibler divergence, through averages of the hockey-stick functions `deGrootInfoFun 1 y`.
The first is such an average up to the affine term `t - 1`; its curvature measure is `2 δ₁`. The
second is exactly such an average, because it vanishes at `1` with its derivative; its curvature
measure is `dy / y` on `(0, ∞)`. This has infinite mass near `0`, but the formula holds at the
boundary point `t = 0` too.
-/

public section

open InformationTheory MeasureTheory Set

namespace TauCeti

/-- The function `|1 - t|` of the total variation distance is `t - 1` plus twice the hockey-stick
function with weights `(1, 1)`, which is `(1 - t)⁺`. The affine term `t - 1` has integral `0` along
the likelihood ratio `dμ/dν` of two finite measures of the same mass if `μ ≪ ν`. In general, its
integral is `0` once the mass of the part of `μ` singular to `ν` is added. -/
theorem abs_one_sub_eq_add_two_mul_deGrootInfoFun (t : ℝ) :
    |1 - t| = t - 1 + 2 * deGrootInfoFun 1 1 t := by
  rw [deGrootInfoFun_of_le le_rfl, one_mul]
  have h := abs_add_eq_two_nsmul_posPart (1 - t)
  rw [posPart_def, max_comm, two_nsmul] at h
  linarith

/-- The function `t log t + 1 - t` of the Kullback–Leibler divergence is the average of the
hockey-stick functions with weights `(1, y)` against `dy / y` on `(0, ∞)`. -/
theorem klFun_eq_integral_deGrootInfoFun {t : ℝ} (ht : 0 ≤ t) :
    klFun t =
      ∫ y, deGrootInfoFun 1 y t ∂volume.withDensity fun y ↦ ENNReal.ofReal y⁻¹ := by
  have hS (x : ℝ) (hx : x ∈ interior (Ici (0 : ℝ))) : x ≠ 0 := by
    rw [interior_Ici] at hx
    exact ne_of_gt hx
  have h := convexOn_klFun.eq_add_integral_deGrootInfoFun (by simp) (mem_Ici.2 ht)
    continuous_klFun.continuousWithinAt fun x hx y hy _ ↦
      convexOn_klFun.withDensity_Ioc_eq_ofReal_rightDeriv_sub
        (fun z hz ↦ hasDerivAt_klFun (hS z hz)) (fun z hz ↦ Real.hasDerivAt_log (hS z hz))
        hx hy
  rwa [klFun_one, rightDeriv_klFun_one, zero_mul, zero_add, zero_add] at h

end TauCeti
