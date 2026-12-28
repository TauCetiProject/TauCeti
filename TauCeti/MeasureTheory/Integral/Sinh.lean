/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The hyperbolic cosecant is integrable on every half-line `(a, ∞)` with `a > 0`. -/
theorem integrableOn_Ioi_inv_sinh {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x ↦ (Real.sinh x)⁻¹) (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ hx ↦ Real.hasDerivAt_log_tanh_half (ha.trans_le hx).ne')
    (fun _ hx ↦ (inv_pos.2 (Real.sinh_pos_iff.2 (ha.trans hx))).le) Real.tendsto_log_tanh_half

/-- `∫ₐ^∞ dx / sinh x = -log (tanh (a / 2))` for `a > 0`. -/
theorem integral_Ioi_inv_sinh {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi a, (Real.sinh x)⁻¹ = -Real.log (Real.tanh (a / 2)) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun _ hx ↦ Real.hasDerivAt_log_tanh_half (ha.trans_le hx).ne')
    (fun _ hx ↦ (inv_pos.2 (Real.sinh_pos_iff.2 (ha.trans hx))).le) Real.tendsto_log_tanh_half,
    zero_sub]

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

end TauCeti
