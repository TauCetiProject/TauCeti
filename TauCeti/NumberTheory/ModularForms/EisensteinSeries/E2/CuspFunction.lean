/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform

/-!
# The width-one cusp germ of the weight-two Eisenstein series

The native germ is the width-one cusp function of `E₂`. Holomorphy, periodicity and
boundedness give analyticity at zero, and the limit at infinity gives its value one there.
On the punctured unit disc its Fourier expansion is `1 - 24 ∑ₙ₌₁ σ₁(n) qⁿ`.
Its derivative is continuous at zero, so the multiplication limit theorem shows that its
Euler numerator tends to zero at the cusp.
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

/-- On the punctured unit disc, the width-one cusp germ of `E₂` equals
`1 - 24 ∑ₙ₌₁ σ₁(n) qⁿ`. -/
theorem cuspFunction_E2_eq_tsum (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    _root_.UpperHalfPlane.cuspFunction 1 _root_.EisensteinSeries.E2 q =
      1 - 24 * ∑' n : ℕ+, ArithmeticFunction.sigma 1 n * q ^ (n : ℕ) := by
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one hq hq0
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

/-- The Euler numerator of the actual width-one E₂ cusp germ tends to zero. -/
theorem tendsto_mul_deriv_cuspFunction_E2_zero :
    Filter.Tendsto (fun q : ℂ => q * deriv
      (_root_.UpperHalfPlane.cuspFunction 1 _root_.EisensteinSeries.E2) q)
      (𝓝[≠] 0) (𝓝 (0 : ℂ)) := by
  simpa only [id_eq, zero_mul] using
    (continuousAt_id.tendsto.mul
      analyticAt_cuspFunction_E2_zero.deriv.continuousAt.tendsto).mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 (0 : ℂ))

end TauCeti.EisensteinSeries
