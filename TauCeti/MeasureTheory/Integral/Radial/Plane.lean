/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Radial integrals over discs in the plane

In a two-dimensional real inner product space with its Lebesgue measure, the integral of a radial
function `y ↦ V(‖y‖²)` over the closed disc of radius `r` about the origin is
`π ∫₀^{r²} V`: polar coordinates give `2π ∫₀^r s V(s²) ds`, and the substitution `τ = s²` turns
this into `π ∫₀^{r²} V`. The parametrization by `‖y‖²` is the one used for radial vorticities and
circular flows.

The integral of `|w| ^ n` over the disc of radius `r` about the origin of `ℂ` is
`2 * π * r ^ (n + 2) / (n + 2)`, evaluated from the formula for a power of the norm on a
finite-dimensional real normed space (`TauCeti.setLIntegral_closedBall_enorm_sub_rpow`).

## Main results

* `TauCeti.setIntegral_closedBall_comp_norm_sq_of_finrank_eq_two`: the integral of `V(‖y‖²)` over
  a disc is `π ∫₀^{r²} V`.
* `TauCeti.Complex.setLIntegral_ball_enorm_pow`: the integral of `|w| ^ n` over a disc in `ℂ`.
-/

public section

open MeasureTheory Metric Module Real Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Integration of a radial function over a disc.** In a two-dimensional real inner product
space, `∫_{‖y‖ ≤ r} V(‖y‖²) dy = π ∫₀^{r²} V` for every continuous `V` and `r ≥ 0`. -/
theorem setIntegral_closedBall_comp_norm_sq_of_finrank_eq_two (hE : finrank ℝ E = 2)
    {V : ℝ → ℝ} (hV : Continuous V) {r : ℝ} (hr : 0 ≤ r) :
    ∫ y in closedBall (0 : E) r, V (‖y‖ ^ 2) = π * ∫ τ in (0 : ℝ)..r ^ 2, V τ := by
  have : Nontrivial E := nontrivial_of_finrank_eq_succ hE
  have hind : (closedBall (0 : E) r).indicator (fun y ↦ V (‖y‖ ^ 2)) =
      fun y ↦ (Iic r).indicator (fun s ↦ V (s ^ 2)) ‖y‖ := by
    ext y
    by_cases hy : ‖y‖ ≤ r <;> simp [indicator, hy]
  -- the substitution `τ = s²`
  have hsub : ∫ s in (0 : ℝ)..r, V (s ^ 2) * (2 * s) = ∫ τ in (0 : ℝ)..r ^ 2, V τ := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := r) (f := fun s ↦ s ^ 2)
      (f' := fun s ↦ 2 * s) (g := V) (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
      (by fun_prop) hV
    simpa using h
  -- the radial integral of polar coordinates, truncated at `r`
  have hIoi : ∫ s in Ioi (0 : ℝ), s ^ (finrank ℝ E - 1) • (Iic r).indicator (fun s ↦ V (s ^ 2)) s =
      ∫ s in (0 : ℝ)..r, V (s ^ 2) * (2 * s) / 2 := by
    have hpt : (fun s : ℝ ↦ s ^ (finrank ℝ E - 1) • (Iic r).indicator (fun s ↦ V (s ^ 2)) s) =
        (Iic r).indicator fun s ↦ V (s ^ 2) * (2 * s) / 2 := by
      ext s
      by_cases hs : s ≤ r <;> simp [indicator, hs, hE]
      ring
    rw [hpt, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      intervalIntegral.integral_of_le hr]
  rw [← integral_indicator measurableSet_closedBall, hind, integral_fun_norm_addHaar,
    hIoi, intervalIntegral.integral_div, hsub, hE,
    volume_real_ball_of_finrank_eq_two hE 0 zero_le_one]
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring

namespace Complex

/-- The integral of `|w| ^ n` over the disc of radius `r` about the origin is
`2 * π * r ^ (n + 2) / (n + 2)`. -/
theorem setLIntegral_ball_enorm_pow (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ w in ball (0 : ℂ) r, ‖w‖ₑ ^ n =
      ENNReal.ofReal (2 * Real.pi * r ^ (n + 2) / (n + 2)) := by
  have hn : -(Module.finrank ℝ ℂ : ℝ) < n := by
    rw [Complex.finrank_real_complex]
    exact (neg_lt_zero.2 (by norm_num)).trans_le n.cast_nonneg
  have h := setLIntegral_closedBall_enorm_sub_rpow (mu := (volume : Measure ℂ)) hn hr 0
  simp only [zero_sub, eNorm_neg, ENNReal.rpow_natCast, Complex.finrank_real_complex] at h
  have hpow : r ^ (((2 : ℕ) : ℝ) + n) = r ^ (n + 2) := by
    rw [← Nat.cast_add, Real.rpow_natCast, add_comm]
  rw [← Measure.restrict_closedBall_eq_restrict_ball, h, hpow,
    Complex.volume_real_ball 0 zero_le_one]
  congr 1
  push_cast
  ring

end Complex

end TauCeti
