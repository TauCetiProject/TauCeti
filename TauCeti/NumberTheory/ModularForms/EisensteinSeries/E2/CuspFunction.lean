/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.CuspCoordinate
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform

/-!
# The width-one cusp germ of the weight-two Eisenstein series

The native germ is the width-one cusp function of `E₂`. Holomorphy, periodicity and
boundedness give analyticity at zero, and the limit at infinity gives its value one there.
On the punctured unit disc its Fourier expansion is `1 - 24 ∑ₙ₌₁ σ₁(n) qⁿ`.
-/

public noncomputable section

open UpperHalfPlane ModularForm
open scoped BigOperators Manifold Topology

namespace TauCeti.EisensteinSeries

/-- The native analytic width-one cusp germ of Mathlib's weight-two Eisenstein series. -/
def e2CuspGerm : ℂ → ℂ :=
  _root_.UpperHalfPlane.cuspFunction 1 _root_.EisensteinSeries.E2

/-- The width-one canonical cusp function defining the Eisenstein germ. -/
theorem e2CuspGerm_def :
    e2CuspGerm = _root_.UpperHalfPlane.cuspFunction 1 _root_.EisensteinSeries.E2 := by
  rfl

theorem analyticAt_e2CuspGerm_zero : AnalyticAt ℂ e2CuspGerm 0 := by
  unfold e2CuspGerm _root_.UpperHalfPlane.cuspFunction
  exact TauCeti.UpperHalfPlane.analyticAt_cuspFunction_zero_of_eventually_mdifferentiableAt
    zero_lt_one _root_.EisensteinSeries.E2_periodic
    (Filter.Eventually.of_forall fun z => _root_.E2_mdifferentiable z)
    _root_.EisensteinSeries.isBoundedAtImInfty_E2

@[simp] theorem e2CuspGerm_zero : e2CuspGerm 0 = 1 := by
  rw [e2CuspGerm,
    _root_.UpperHalfPlane.cuspFunction_apply_zero zero_lt_one
      analyticAt_e2CuspGerm_zero _root_.EisensteinSeries.E2_periodic]
  exact _root_.EisensteinSeries.tendsto_E2_atImInfty.limUnder_eq

/-- On the punctured unit disc, the width-one cusp germ of `E₂` equals
`1 - 24 ∑ₙ₌₁ σ₁(n) qⁿ`. -/
theorem e2CuspGerm_eq_tsum (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    e2CuspGerm q = 1 - 24 * ∑' n : ℕ+, ArithmeticFunction.sigma 1 n * q ^ (n : ℕ) := by
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one hq hq0
  rw [e2CuspGerm, _root_.UpperHalfPlane.cuspFunction,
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
