/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import TauCeti.Analysis.MellinTransform.FractionalIntegral
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Rpow

/-!
# Integration by parts for the Riemann–Liouville integral

For positive order and absolutely continuous real data, integration by parts separates
the contribution of the initial value from the integral of the derivative.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The fractional integral of an absolutely continuous function: for `α > 0` and real `g`
absolutely continuous between `0` and `y`,
`I^α g(y) = g(0) y^α / Γ(α + 1) + I^(α + 1) g'(y)`. -/
theorem fractionalIntegral_eq_of_absolutelyContinuousOnInterval {α y : ℝ} (hα : 0 < α)
    {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 y) :
    fractionalIntegral α g y =
      g 0 * (Real.Gamma (α + 1))⁻¹ * y ^ α + fractionalIntegral (α + 1) (deriv g) y := by
  -- integrate by parts against `U t = -(y - t)^α / α`, whose derivative is `(y - t)^(α - 1)`
  set U : ℝ → ℝ := fun t ↦ -((y - t) ^ α / α) with hU
  have hUd (t : ℝ) (ht : t ≠ y) : HasDerivAt U ((y - t) ^ (α - 1)) t := by
    convert ((((hasDerivAt_id t).const_sub y).rpow_const (p := α)
      (Or.inl (sub_ne_zero.2 ht.symm))).div_const α).neg using 1
    · ext x
      simp [hU]
    · simp only [id_eq]
      field_simp
  have hUac : AbsolutelyContinuousOnInterval U 0 y := by
    have hp := Real.absolutelyContinuousOnInterval_rpow_const
      (a := -1 * 0 + y) (b := -1 * y + y) (.inl hα.le)
    refine (hp.comp_mul_add.const_mul (-α⁻¹)).congr fun t _ ↦ ?_
    dsimp [hU]
    rw [neg_one_mul, add_comm, ← sub_eq_add_neg]
    ring
  have hIBP := hg.integral_mul_deriv_eq_deriv_mul hUac
  have h1 : ∫ t in (0 : ℝ)..y, g t * deriv U t = ∫ t in (0 : ℝ)..y, (y - t) ^ (α - 1) • g t :=
    intervalIntegral.integral_congr_ae (((countable_singleton y).ae_notMem volume).mono
      fun t ht _ ↦ by rw [(hUd t ht).deriv, smul_eq_mul, mul_comm])
  have h2 : ∫ t in (0 : ℝ)..y, deriv g t * U t =
      -α⁻¹ * ∫ t in (0 : ℝ)..y, (y - t) ^ (α + 1 - 1) • deriv g t := by
    rw [← intervalIntegral.integral_const_mul, add_sub_cancel_right]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hU, smul_eq_mul]
    ring
  rw [h1, h2] at hIBP
  simp only [hU, sub_self, sub_zero, Real.zero_rpow hα.ne', zero_div, neg_zero, mul_zero,
    zero_sub] at hIBP
  rw [fractionalIntegral_def, fractionalIntegral_def, hIBP, Real.Gamma_add_one hα.ne']
  simp only [smul_eq_mul]
  ring

end TauCeti
