/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule.StepHalving
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Convergence of composite quadrature rules

For an integrand continuous between the endpoints, the trapezoidal, midpoint and Simpson
rules converge to the oriented interval integral. Neither differentiability nor an ordering
of the endpoints is required.

The trapezoidal rule differs from the left Riemann sum in
`TauCeti.intervalIntegral.tendsto_riemannSum` by half the mesh width times the endpoint
increment. The step-halving identities then give the other two limits.
-/

public section

open Filter Set TauCeti
open scoped Topology

namespace ContinuousOn

variable {f : ℝ → ℝ} {a b : ℝ}

/-- The composite trapezoidal rule converges to the interval integral of a continuous function. -/
theorem tendsto_trapezoidal_integral (hf : ContinuousOn f (uIcc a b)) :
    Tendsto (fun n ↦ trapezoidal_integral f n a b) atTop (𝓝 (∫ x in a..b, f x)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hmesh := (tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp (tendsto_add_atTop_nat 1)
  have h := (TauCeti.intervalIntegral.tendsto_riemannSum hf).add
    (hmesh.mul_const ((f b - f a) / 2))
  rw [zero_mul, add_zero] at h
  refine h.congr fun n ↦ ?_
  let d := (b - a) / (n + 1 : ℝ)
  have hend : a + ↑(n + 1) * d = b := by
    simp only [d, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have htrap := trapezoidal_integral_eq_mul_sum_range_sub f (n + 1) a d
  rw [Finset.sum_range_succ, hend] at htrap
  have hnode (k : ℕ) : AffineMap.lineMap a b ((k : ℝ) / (n + 1 : ℝ)) = a + k * d := by
    rw [AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul, d]
    ring
  rw [htrap]
  simp only [hnode, Function.comp_apply, Nat.cast_add, Nat.cast_one, smul_eq_mul, d]
  ring

/-- The composite midpoint rule converges to the interval integral of a continuous function. -/
theorem tendsto_midpointRule (hf : ContinuousOn f (uIcc a b)) :
    Tendsto (fun n ↦ midpointRule f n a b) atTop (𝓝 (∫ x in a..b, f x)) := by
  have h := hf.tendsto_trapezoidal_integral
  have hd : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by simp only [id_eq]; omega) tendsto_id
  have hm := ((h.comp hd).const_mul 2).sub h
  rw [two_mul, add_sub_cancel_right] at hm
  refine hm.congr fun n ↦ ?_
  simp only [Function.comp_apply, trapezoidal_two_mul_eq_add_midpointRule_div_two]
  ring

/-- The composite Simpson rule converges to the interval integral of a continuous function. -/
theorem tendsto_simpsonRule (hf : ContinuousOn f (uIcc a b)) :
    Tendsto (fun n ↦ simpsonRule f n a b) atTop (𝓝 (∫ x in a..b, f x)) := by
  have h := ((hf.tendsto_midpointRule.const_mul 2).add hf.tendsto_trapezoidal_integral).div_const 3
  have hlim (x : ℝ) : (2 * x + x) / 3 = x := by ring
  rw [hlim] at h
  exact h.congr fun n ↦
    (simpsonRule_eq_two_mul_midpointRule_add_trapezoidal_div_three f n a b).symm

end ContinuousOn
