/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.E2.QExpansion
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform

/-!
# The width-one cusp germ of the weight-two Eisenstein series

The native germ is the width-one cusp function of `E₂`. Holomorphy, periodicity and
boundedness give analyticity at zero, and the limit at infinity gives its value one there.
On the unit disc its Fourier expansion is `1 - 24 ∑ₙ₌₁ σ₁(n) qⁿ`.
-/

public noncomputable section

open UpperHalfPlane ModularForm
open scoped BigOperators Manifold Topology

namespace TauCeti.EisensteinSeries

/-- The canonical width-one cusp function of E₂ is analytic at zero. -/
theorem analyticAt_cuspFunction_E2_zero :
    AnalyticAt ℂ (_root_.UpperHalfPlane.cuspFunction 1 _root_.EisensteinSeries.E2) 0 :=
  _root_.UpperHalfPlane.analyticAt_cuspFunction_zero zero_lt_one
    _root_.EisensteinSeries.E2_periodic _root_.E2_mdifferentiable
    _root_.EisensteinSeries.isBoundedAtImInfty_E2

/-- The canonical width-one cusp function of E₂ has constant coefficient one. -/
@[simp] theorem cuspFunction_E2_zero :
    _root_.UpperHalfPlane.cuspFunction 1 _root_.EisensteinSeries.E2 0 = 1 := by
  rw [
    _root_.UpperHalfPlane.cuspFunction_apply_zero zero_lt_one
      analyticAt_cuspFunction_E2_zero _root_.EisensteinSeries.E2_periodic]
  exact _root_.EisensteinSeries.tendsto_E2_atImInfty.limUnder_eq

/-- The formal E₂ coefficients give the analytic expansion of its width-one cusp function. -/
theorem hasFPowerSeriesOnBall_cuspFunction_E2 :
    HasFPowerSeriesOnBall (cuspFunction 1 _root_.EisensteinSeries.E2)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n formalE2) 0 1 :=
  _root_.UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos
    analyticAt_cuspFunction_E2_zero fun τ ↦ by
      simpa [Function.Periodic.qParam] using hasSum_formalE2 τ

/-- The linear coefficient of the width-one cusp function of E₂ is −24. -/
@[simp] theorem deriv_cuspFunction_E2_zero :
    deriv (cuspFunction 1 _root_.EisensteinSeries.E2) 0 = -24 := by
  rw [hasFPowerSeriesOnBall_cuspFunction_E2.hasFPowerSeriesAt.deriv,
    FormalMultilinearSeries.ofScalars_apply_eq, coeff_succ_formalE2]
  simp

/-- The width-one cusp function of E₂ is analytic inside the unit disc. -/
theorem analyticAt_cuspFunction_E2 {q : ℂ} (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (cuspFunction 1 _root_.EisensteinSeries.E2) q :=
  hasFPowerSeriesOnBall_cuspFunction_E2.analyticAt_of_mem (by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff]
    exact NNReal.coe_lt_one.mp hq)

/-- On the unit disc, the width-one cusp germ of `E₂` equals
`1 - 24 ∑ₙ₌₁ σ₁(n) qⁿ`. -/
theorem cuspFunction_E2_eq_tsum (q : ℂ) (hq : ‖q‖ < 1) :
    _root_.UpperHalfPlane.cuspFunction 1 _root_.EisensteinSeries.E2 q =
      1 - 24 * ∑' n : ℕ+, ArithmeticFunction.sigma 1 n * q ^ (n : ℕ) := by
  by_cases hq0 : q = 0
  · subst q
    simp
  · have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one hq hq0
    rw [_root_.UpperHalfPlane.cuspFunction,
      Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hq0, Function.comp_apply,
      _root_.EisensteinSeries.E2_eq_tsum_cexp]
    apply congrArg (fun z : ℂ => 1 - 24 * z)
    apply tsum_congr
    intro n
    congr 1
    have hqParam := Function.Periodic.qParam_right_inv (h := (1 : ℝ)) one_ne_zero hq0
    rw [_root_.UpperHalfPlane.ofComplex_apply_of_im_pos him]
    simpa [Function.Periodic.qParam] using
      congrArg (fun z : ℂ => z ^ (n : ℕ)) hqParam

end TauCeti.EisensteinSeries
