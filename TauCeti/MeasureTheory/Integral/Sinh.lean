/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Primitives

/-!
# Integrals involving the hyperbolic sine

The hyperbolic cosecant `(sinh x)⁻¹` is integrable on every half-line `(a, ∞)` with `a > 0`
(`TauCeti.integrableOn_Ioi_inv_sinh`), with the elementary integral
`∫ₐ^∞ dx / sinh x = -log (tanh (a / 2))` (`TauCeti.integral_Ioi_inv_sinh`): on `(0, ∞)`,
`log (tanh (x / 2))` is a primitive of `(sinh x)⁻¹` that tends to `0` at infinity. Rescaled to the
kernel `(2 sinh (x / 2))⁻¹` (`TauCeti.integral_Ioi_inv_two_mul_sinh_half`), it evaluates the tail
of the archimedean integral over all places in explicit formulae for discriminant bounds.

The factor `1 - (cosh x)⁻¹` cancels the singularity at zero. By
`TauCeti.integral_Ioi_one_sub_inv_cosh_div_sinh`, the integral over `(a, ∞)` is
`log (1 + (cosh a)⁻¹)` for every real `a`, giving `log 2` at `a = 0`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The hyperbolic cosecant is integrable on every half-line `(a, ∞)` with `a > 0`. -/
theorem integrableOn_Ioi_inv_sinh {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x ↦ (Real.sinh x)⁻¹) (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ hx ↦ Real.hasDerivAt_log_tanh_half (ha.trans_le hx).ne')
    (fun _ hx ↦ (inv_pos.2 (Real.sinh_pos_iff.2 (ha.trans hx))).le) Real.tendsto_log_tanh_half_atTop

/-- `∫ₐ^∞ dx / sinh x = -log (tanh (a / 2))` for `a > 0`. -/
theorem integral_Ioi_inv_sinh {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi a, (Real.sinh x)⁻¹ = -Real.log (Real.tanh (a / 2)) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun _ hx ↦ Real.hasDerivAt_log_tanh_half (ha.trans_le hx).ne')
    (fun _ hx ↦ (inv_pos.2 (Real.sinh_pos_iff.2 (ha.trans hx))).le)
    Real.tendsto_log_tanh_half_atTop, zero_sub]

/-- The kernel `(2 sinh (x / 2))⁻¹` of the explicit formula for discriminants is integrable on
every half-line `(a, ∞)` with `a > 0`. -/
theorem integrableOn_Ioi_inv_two_mul_sinh_half {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x ↦ (2 * Real.sinh (x / 2))⁻¹) (Ioi a) := by
  simp only [mul_inv, div_eq_mul_inv]
  exact ((integrableOn_Ioi_comp_mul_right_iff _ a (inv_pos.2 two_pos)).2
    (integrableOn_Ioi_inv_sinh (by positivity))).const_mul 2⁻¹

/-- `∫ₐ^∞ dx / (2 sinh (x / 2)) = -log (tanh (a / 4))` for `a > 0`. -/
theorem integral_Ioi_inv_two_mul_sinh_half {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi a, (2 * Real.sinh (x / 2))⁻¹ = -Real.log (Real.tanh (a / 4)) := by
  simp_rw [mul_inv, div_eq_mul_inv, integral_const_mul,
    integral_comp_mul_right_Ioi (fun y ↦ (Real.sinh y)⁻¹) a (inv_pos.2 two_pos),
    integral_Ioi_inv_sinh (by positivity : 0 < a * 2⁻¹), inv_inv, smul_eq_mul]
  ring_nf

open Filter Real Topology in
/-- For any real lower endpoint `a`, the integral of `(1 - (cosh x)⁻¹) / sinh x` over
`(a, ∞)` is `log (1 + (cosh a)⁻¹)`. The numerator cancels the singularity at zero. -/
theorem integral_Ioi_one_sub_inv_cosh_div_sinh (a : ℝ) :
    (∫ x in Ioi a, (1 - (cosh x)⁻¹) / sinh x) = log (1 + (cosh a)⁻¹) := by
  have hd (x : ℝ) :
      HasDerivAt (fun t ↦ -log (1 + (cosh t)⁻¹)) ((1 - (cosh x)⁻¹) / sinh x) x := by
    have hc : 0 < 1 + (cosh x)⁻¹ := by positivity
    refine (((hasDerivAt_inv_cosh x).const_add 1).log hc.ne').neg.congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh]
    by_cases hx : x = 0
    · simp [hx]
    field_simp [sinh_ne_zero.mpr hx]
    nlinarith [cosh_sq_sub_sinh_sq x]
  have ht : Tendsto (fun t ↦ -log (1 + (cosh t)⁻¹)) atTop (𝓝 0) := by
    simpa using ((tendsto_cosh_atTop.inv_tendsto_atTop.const_add 1).log
      (by norm_num : (1 : ℝ) + 0 ≠ 0)).neg
  have hp : IntegrableOn (fun x ↦ (1 - (cosh x)⁻¹) / sinh x) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hd x)
      (fun x hx ↦ div_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_cosh x)))
        (sinh_pos_iff.mpr hx).le) ht
  -- Oddness gives integrability on the other half-line.
  have hn : IntegrableOn (fun x ↦ (1 - (cosh x)⁻¹) / sinh x) (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    rw [← neg_zero] at hp
    simpa [div_neg] using (hp.comp_neg_Iio (c := 0)).neg
  have hi := hn.union hp
  rw [Iic_union_Ioi, integrableOn_univ] at hi
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hd x) hi.integrableOn ht, zero_sub,
    neg_neg]

end TauCeti
