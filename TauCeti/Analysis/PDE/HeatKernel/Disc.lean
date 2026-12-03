/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The mass of the planar heat kernel in a disc

In a plane, the heat kernel `K_t(x) = exp(-‖x‖² / (4t)) / (4πt)` has mass
`1 - exp(-ρ² / (4t))` in the closed disc of radius `ρ ≥ 0` about the origin
(`TauCeti.setIntegral_closedBall_heatKernel_of_finrank_eq_two`). In polar coordinates the mass is
`2π ∫₀^ρ r K_t(r) dr`, and `r ↦ -exp(-r² / (4t))` is an antiderivative of `4πt` times the
integrand `r K_t(r)` (with `K_t(r)` the value of the kernel at radius `r`).
-/

public section

namespace TauCeti

open MeasureTheory Metric Real Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In the plane, the heat kernel `K_t` has mass `1 - exp (-ρ² / (4t))` in the closed disc of
radius `ρ ≥ 0` about the origin. -/
theorem setIntegral_closedBall_heatKernel_of_finrank_eq_two (hE : Module.finrank ℝ E = 2)
    {t ρ : ℝ} (ht : 0 < t) (hρ : 0 ≤ ρ) :
    ∫ x in closedBall (0 : E) ρ, heatKernel t x = 1 - exp (-ρ ^ 2 / (4 * t)) := by
  have := Module.nontrivial_of_finrank_eq_succ hE
  set g : ℝ → ℝ := fun r ↦ exp (-r ^ 2 / (4 * t)) / (4 * π * t)
  have hind : (closedBall (0 : E) ρ).indicator (heatKernel t) =
      fun x ↦ (Iic ρ).indicator g ‖x‖ := by
    funext x
    by_cases hx : ‖x‖ ≤ ρ
    · rw [indicator_of_mem (by simpa using hx), indicator_of_mem (mem_Iic.2 hx),
        heatKernel_apply_of_finrank_eq_two hE]
    · rw [indicator_of_notMem (by simpa using hx), indicator_of_notMem (by simpa using hx)]
  -- `r g(r)` is the derivative of `-exp (-r² / (4t)) / (2π)`.
  have hderiv (r : ℝ) :
      HasDerivAt (fun r ↦ -exp (-r ^ 2 / (4 * t)) / (2 * π)) (r * g r) r := by
    convert (((hasDerivAt_pow 2 r).fun_neg.div_const (4 * t)).exp.fun_neg.div_const (2 * π))
      using 1
    simp only [g]
    field_simp
    ring
  have hradial : ∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • (Iic ρ).indicator g r =
      ∫ r in (0 : ℝ)..ρ, r * g r := by
    simp_rw [Nat.reduceSub, pow_one, smul_eq_mul, ← indicator_mul_right _ (fun r : ℝ ↦ r) g]
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, intervalIntegral.integral_of_le hρ]
  rw [← integral_indicator measurableSet_closedBall, hind, integral_fun_norm_addHaar, hE,
    hradial, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      ((by fun_prop : Continuous fun r ↦ r * g r).intervalIntegrable _ _),
    volume_real_ball_of_finrank_eq_two hE 0 zero_le_one]
  norm_num
  field_simp
  ring

end TauCeti
