/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.RadialFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Integral.Circle.Reciprocal
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# The Cauchy integral of a radial density

Let `f : ℂ → V` be radial (`Function.IsRadial`), that is, `f z` depends only on `‖z‖`. Then the
Cauchy integral of `f` at a point `a` sees only the mass of `f` in the disc through `a`:

`∫ (a - z)⁻¹ • f z dz = a⁻¹ • ∫_{‖z‖ < ‖a‖} f z dz`

(`TauCeti.integral_sub_inv_smul_eq_inv_smul_setIntegral_ball`). This is the planar form of
Newton's theorem that a spherical shell exerts no force inside it and attracts outside it as if its
mass were at the centre: the circle average of `(a - z)⁻¹` over the circle `‖z‖ = r` is `a⁻¹` when
`r < ‖a‖` and `0` when `r > ‖a‖` (`TauCeti.integral_neg_pi_pi_circleMap_sub_inv`), and polar
coordinates reduce the integral to these circle averages. For the indicator of a disc this is
`TauCeti.integral_sub_inv_ball_zero`.

The formula computes the velocity of a radial vorticity in the plane, by the Biot–Savart law.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press
  (2002), §2.2.1.
-/

public section

open MeasureTheory Metric Set
open scoped Real

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **The Cauchy integral of a radial density.** If `f` is radial and
`z ↦ (a - z)⁻¹ • f z` is integrable, then `∫ (a - z)⁻¹ • f z = a⁻¹ • ∫_{‖z‖ < ‖a‖} f z`: the part
of `f` outside the circle through `a` contributes nothing. -/
theorem integral_sub_inv_smul_eq_inv_smul_setIntegral_ball {f : ℂ → V}
    (hf : f.IsRadial) {a : ℂ}
    (hint : Integrable fun z ↦ (a - z)⁻¹ • f z) :
    ∫ z, (a - z)⁻¹ • f z = a⁻¹ • ∫ z in ball (0 : ℂ) ‖a‖, f z := by
  by_cases hV : CompleteSpace V
  swap
  · simp [integral_of_not_completeSpace hV]
  -- The radial profile of `f`.
  set g : ℝ → V := fun r ↦ f r
  have hfg (z : ℂ) : f z = g ‖z‖ := (Function.isRadial_def f).1 hf (by simp)
  -- In polar coordinates, the circle of radius `r` contributes `2π r a⁻¹ g(r)` when `r < ‖a‖`
  -- and nothing when `r > ‖a‖`.
  have heq : (fun r : ℝ ↦ r • ∫ θ in -π..π, (a - circleMap 0 r θ)⁻¹ • f (circleMap 0 r θ))
      =ᵐ[volume.restrict (Ioi 0)] (Iio ‖a‖).indicator fun r ↦ a⁻¹ • (2 * π * r) • g r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (volume.ae_ne ‖a‖)] with r hr hne
    have hcirc (θ : ℝ) : f (circleMap 0 r θ) = g r := by
      rw [hfg, norm_circleMap_zero, abs_of_pos hr]
    simp_rw [hcirc]
    rw [intervalIntegral.integral_smul_const,
      integral_neg_pi_pi_circleMap_sub_inv hr (Ne.symm hne)]
    by_cases h : r < ‖a‖
    · rw [ite_eq_left h, indicator_of_mem h, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul,
        smul_smul]
      congr 1
      push_cast
      ring
    · rw [ite_eq_right h, indicator_of_notMem h, zero_smul, smul_zero]
  -- The integral over the disc in polar coordinates.
  have hball : ∫ z in ball (0 : ℂ) ‖a‖, f z = ∫ r in Ioo 0 ‖a‖, (2 * π * r) • g r := by
    have hind : (ball (0 : ℂ) ‖a‖).indicator f = fun z ↦ (Iio ‖a‖).indicator g ‖z‖ := by
      ext z
      by_cases h : ‖z‖ < ‖a‖
      · rw [indicator_of_mem (mem_ball_zero_iff.2 h), indicator_of_mem h, hfg]
      · rw [indicator_of_notMem (mt mem_ball_zero_iff.1 h), indicator_of_notMem h]
    rw [← integral_indicator measurableSet_ball, hind, integral_fun_norm_complex,
      ← integral_smul, ← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    by_cases h : r < ‖a‖ <;> simp [h, smul_smul, mul_assoc]
  rw [hint.integral_eq_integral_circleMap 0, integral_congr_ae heq,
    setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_smul, hball]

end TauCeti
