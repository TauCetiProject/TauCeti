/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.RingTheory.PowerSeries.ComplexPower

import Mathlib.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Taylor series of a branch of a complex power

A holomorphic logarithm `L` of a function near `a` specifies its power of exponent `r` as
`z ↦ exp (r * L z)`. The Taylor series of this power is the formal complex power of the
original Taylor series, with branch parameter `L a`. This lets coefficient formulas involving
`PowerSeries.formalCpow` be interpreted analytically even on the principal branch cut. For
`L = id` at `0` the series is the rescaled formal exponential
(`TauCeti.taylorSeries_cexp_const_mul_zero`). For the principal branch, the Taylor series of
`z ↦ z ^ r` at `1` is the binomial series (`TauCeti.taylorSeries_cpow_one`), and that of
`z ↦ (1 + a z) ^ r` at `0`, where it is analytic (`TauCeti.analyticAt_one_add_const_mul_cpow_zero`),
is the rescaled binomial series (`TauCeti.taylorSeries_one_add_const_mul_cpow_zero`).
-/

public section

open Complex Filter Topology

namespace TauCeti

/-- The Taylor series of the principal power `z ↦ z ^ r` at `1` is the formal binomial series. -/
@[simp]
theorem taylorSeries_cpow_one (r : ℂ) :
    taylorSeries (fun z : ℂ ↦ z ^ r) 1 = PowerSeries.binomialSeries ℂ r := by
  have h : HasFPowerSeriesAt (fun z : ℂ ↦ z ^ r) (binomialSeries ℂ r) 1 := by
    simpa only [zero_add, add_sub_cancel] using
      (Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := r)).comp_sub 1
  ext n
  rw [h.coeff_taylorSeries, PowerSeries.binomialSeries_coeff]
  simp [binomialSeries, FormalMultilinearSeries.coeff_ofScalars]

/-- The principal power `z ↦ (1 + a z) ^ r` is analytic at `0`. -/
theorem analyticAt_one_add_const_mul_cpow_zero (a r : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (1 + a * z) ^ r) 0 :=
  AnalyticAt.cpow (by fun_prop) analyticAt_const (by simp)

/-- The Taylor series at `0` of the principal power `z ↦ (1 + a z) ^ r` is the formal binomial
series rescaled by `a`. -/
@[simp]
theorem taylorSeries_one_add_const_mul_cpow_zero (a r : ℂ) :
    taylorSeries (fun z : ℂ ↦ (1 + a * z) ^ r) 0 =
      PowerSeries.rescale a (PowerSeries.binomialSeries ℂ r) := by
  have hφ : taylorSeries (fun z : ℂ ↦ 1 + a * z) 0 - PowerSeries.C 1 = a • PowerSeries.X := by
    rw [taylorSeries_const_add_const_mul_zero, add_sub_cancel_left, PowerSeries.smul_eq_C_mul]
  have h := taylorSeries_comp (a := 0) (φ := fun z : ℂ ↦ 1 + a * z) (F := fun z ↦ z ^ r)
    (analyticAt_id.cpow analyticAt_const (by simp)) (by fun_prop)
  simpa only [mul_zero, add_zero, taylorSeries_cpow_one, hφ, ← PowerSeries.rescale_eq_subst,
    Function.comp_def] using h

/-- The Taylor series at `0` of `z ↦ exp (r * z)` is the exponential series rescaled by `r`. -/
@[simp]
theorem taylorSeries_cexp_const_mul_zero (r : ℂ) :
    taylorSeries (fun z ↦ exp (r * z)) 0 = PowerSeries.rescale r (PowerSeries.exp ℂ) := by
  ext n
  rw [AnalyticAt.coeff_taylorSeries_eq_iteratedDeriv_div (by fun_prop),
    iteratedDeriv_cexp_const_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

/-- If `L` is analytic at `a`, the Taylor series of `exp (r * L)` is the formal power of the
Taylor series of `exp ∘ L` on the branch determined by `L a`. -/
theorem taylorSeries_cexp_const_mul {L : ℂ → ℂ} {a : ℂ} (hL : AnalyticAt ℂ L a) (r : ℂ) :
    taylorSeries (fun z ↦ exp (r * L z)) a =
      (taylorSeries (exp ∘ L) a).formalCpow (L a) r := by
  let u := (fun _ : ℂ ↦ exp (-L a)) * (exp ∘ L)
  have hu : AnalyticAt ℂ u a := analyticAt_const.mul hL.cexp
  have hua : u a = 1 := by simp [u, ← exp_add]
  have hp : AnalyticAt ℂ (fun z : ℂ ↦ z ^ r) (u a) := by
    rw [hua]
    exact analyticAt_id.cpow analyticAt_const one_mem_slitPlane
  -- The normalized logarithm stays in the strip where the principal power is valid.
  have him : Tendsto (fun z ↦ (L z - L a).im) (𝓝 a) (𝓝 0) := by
    simpa using (hL.continuousAt.sub (continuousAt_const (y := L a))).im.tendsto
  have heq : (fun z ↦ exp (r * L z)) =ᶠ[𝓝 a]
      (fun _ : ℂ ↦ exp (r * L a)) * ((fun z : ℂ ↦ z ^ r) ∘ u) := by
    filter_upwards [him.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)]
      with z hz
    have huz : u z = exp (L z - L a) := by simp [u, sub_eq_neg_add, exp_add]
    simp only [Pi.mul_apply, Function.comp_apply, huz, exp_cpow hz.1 hz.2.le, ← exp_add,
      ← mul_add, add_sub_cancel]
  have hseries := taylorSeries_comp hp hu
  rw [hua, taylorSeries_cpow_one, map_one] at hseries
  rw [taylorSeries_congr heq, taylorSeries_mul analyticAt_const (hp.comp hu), hseries]
  simp only [PowerSeries.formalCpow_def, PowerSeries.binomialPow_def, u,
    taylorSeries_mul analyticAt_const hL.cexp, taylorSeries_const]

end TauCeti
