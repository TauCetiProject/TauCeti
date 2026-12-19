/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import TauCeti.Analysis.ODE.Complex.RegularSingularPoint
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Second-order modular equations in a cusp coordinate

This file transports a second-order Serre differential operator to the Euler operator in the
standard cusp coordinate.  It then reuses the regular-singular-point API to obtain the ordinary
and logarithmic Frobenius solutions of the original modular equation.

The coefficient identity is the second-order case of the modular differential equations in
T. Gannon, _The theory of vector-valued modular forms for the modular group_, arXiv:1310.4458,
Section 3.
-/

public noncomputable section

open Complex Filter Function Real UpperHalfPlane
open scoped BigOperators Manifold Topology

namespace TauCeti.ModularCovariantDifferentialEquations

open Derivative

/-- The Euler derivation `q d/dq` in a cusp coordinate. -/
def eulerDeriv (y : ℂ → ℂ) (q : ℂ) : ℂ := q * deriv y q

/-- Derivative of a cusp pullback on the slit punctured unit disc. -/
theorem hasDerivAt_cuspPullback {F : ℍ → ℂ} {q : ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    HasDerivAt ((UpperHalfPlane.cuspFunction 1) F)
      (deriv (F ∘ UpperHalfPlane.ofComplex) ((Function.Periodic.invQParam 1) q) * ((2 * π * I)⁻¹ *
        q⁻¹)) q := by
  have hq0 : q ≠ 0 := slitPlane_ne_zero hq
  have him : 0 < ((Function.Periodic.invQParam 1) q).im :=
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq1 hq0
  have hdiff : DifferentiableAt ℂ (F ∘ UpperHalfPlane.ofComplex) ((Function.Periodic.invQParam 1)
    q) := by
    have hdiff' := UpperHalfPlane.mdifferentiableAt_iff.mp hF
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him] at hdiff'
    exact hdiff'
  have hinv : HasDerivAt (Function.Periodic.invQParam 1) ((2 * π * I)⁻¹ * q⁻¹) q := by
    have hfun : Function.Periodic.invQParam 1 =
        fun z ↦ (2 * π * I)⁻¹ * Complex.log z := by
      funext z
      simp [Function.Periodic.invQParam, div_eq_mul_inv]
    rw [hfun]
    exact (Complex.hasDerivAt_log hq).const_mul ((2 * π * I)⁻¹)
  apply (hdiff.hasDerivAt.comp q hinv).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hq0] with z hz
  simpa only [UpperHalfPlane.cuspFunction, Function.comp_apply] using
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hz F

/-- A holomorphic upper-half-plane function has a differentiable cusp pullback on the slit
punctured unit disc. -/
theorem differentiableAt_cuspPullback {F : ℍ → ℂ} {q : ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) : DifferentiableAt ℂ ((UpperHalfPlane.cuspFunction 1) F)
      q :=
  (hasDerivAt_cuspPullback hF hq hq1).differentiableAt

/-- On the slit punctured unit disc, the Euler derivative of a cusp pullback is the native
normalized derivative at the logarithmic lift. -/
theorem eulerDeriv_cuspPullback {F : ℍ → ℂ} {q : ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    eulerDeriv ((UpperHalfPlane.cuspFunction 1) F) q = D F (UpperHalfPlane.ofComplex
      ((Function.Periodic.invQParam 1) q)) := by
  have hq0 : q ≠ 0 := slitPlane_ne_zero hq
  have him : 0 < ((Function.Periodic.invQParam 1) q).im := by
    exact Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq1 hq0
  have hcusp := hasDerivAt_cuspPullback hF hq hq1
  rw [eulerDeriv, hcusp.deriv, normalizedDerivOfComplex]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
  field_simp [hq0, Complex.two_pi_I_ne_zero]

/-- The second-order native Serre operator on the upper half-plane. -/
def secondOrderSerreOperator (k : ℂ) (B₁ B₀ F : ℍ → ℂ) (τ : ℍ) : ℂ :=
  serreDerivative (k + 2) (serreDerivative k F) τ +
    B₁ τ * serreDerivative k F τ + B₀ τ * F τ

/-- The Serre derivative written in a cusp coordinate with Eisenstein series `e`. -/
def serreEuler (k : ℂ) (e y : ℂ → ℂ) (q : ℂ) : ℂ :=
  eulerDeriv y q - k / 12 * e q * y q

/-- A native Serre derivative pulls back to its Euler-coordinate expression. -/
theorem cuspPullback_serreDerivative (k : ℂ) {F : ℍ → ℂ} {q : ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    (UpperHalfPlane.cuspFunction 1) (serreDerivative k F) q = serreEuler k
      (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) ((UpperHalfPlane.cuspFunction 1) F) q :=
      by
  have hq0 : q ≠ 0 := slitPlane_ne_zero hq
  rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0, serreEuler,
    eulerDeriv_cuspPullback hF hq hq1,
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0,
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0]
  simp only [serreDerivative, div_eq_mul_inv]

private theorem mdifferentiableAt_of_analyticAt_lift {F : ℍ → ℂ} {z : ℂ}
    (hz : 0 < z.im) (hF : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) z) :
    MDiffAt F (UpperHalfPlane.ofComplex z) := by
  apply UpperHalfPlane.mdifferentiableAt_iff.mpr
  simpa only [UpperHalfPlane.ofComplex_apply_of_im_pos hz] using hF.differentiableAt

private theorem analyticAt_invQParam {q : ℂ} (hq : q ∈ slitPlane) :
    AnalyticAt ℂ (Function.Periodic.invQParam 1) q := by
  have hd : DifferentiableOn ℂ Complex.log slitPlane := fun z hz ↦
    (Complex.hasDerivAt_log hz).differentiableAt.differentiableWithinAt
  have ha := (hd.analyticOnNhd isOpen_slitPlane) q hq
  have hfun : Function.Periodic.invQParam 1 = fun z ↦ (2 * π * I)⁻¹ * Complex.log z := by
    funext z
    simp [Function.Periodic.invQParam, div_eq_mul_inv]
  rw [hfun]
  exact analyticAt_const.mul ha

private theorem analyticAt_serreDerivative_lift (k : ℂ) {F : ℍ → ℂ} {z : ℂ}
    (hz : 0 < z.im) (hF : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) z) :
    AnalyticAt ℂ (serreDerivative k F ∘ UpperHalfPlane.ofComplex) z := by
  have he := (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).analyticOnNhd
    UpperHalfPlane.isOpen_upperHalfPlaneSet z hz
  have ha : AnalyticAt ℂ (fun w ↦ (2 * π * I)⁻¹ * deriv (F ∘ UpperHalfPlane.ofComplex) w -
      (k * 12⁻¹) * (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) w *
        (F ∘ UpperHalfPlane.ofComplex) w) z :=
    (analyticAt_const.mul hF.deriv).sub ((analyticAt_const.mul he).mul hF)
  apply ha.congr
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  simp only [Function.comp_apply, serreDerivative, normalizedDerivOfComplex,
    UpperHalfPlane.ofComplex_apply_of_im_pos hw]

private theorem analyticAt_cuspPullback_of_lift {F : ℍ → ℂ} {q : ℂ}
    (hF : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (Function.Periodic.invQParam 1 q))
    (hq : q ∈ slitPlane) : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 F) q := by
  apply (hF.comp (analyticAt_invQParam hq)).congr
  filter_upwards [eventually_ne_nhds (slitPlane_ne_zero hq)] with z hz
  simpa only [Function.comp_apply] using
    (TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hz F).symm

/-- The inner Serre derivative agrees as a germ with the cusp pullback of the native inner
operator. -/
theorem serreEuler_eventuallyEq_cuspPullback (k : ℂ) {F : ℍ → ℂ} {q : ℂ}
    (hF : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (Function.Periodic.invQParam 1 q))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    serreEuler k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) ((UpperHalfPlane.cuspFunction
      1) F) =ᶠ[𝓝 q]
      (UpperHalfPlane.cuspFunction 1) (serreDerivative k F) := by
  filter_upwards [(analyticAt_invQParam hq).differentiableAt.continuousAt.tendsto.eventually
      hF.eventually_analyticAt, isOpen_slitPlane.mem_nhds hq,
    (Metric.isOpen_ball.mem_nhds (show q ∈ Metric.ball (0 : ℂ) 1 by simpa using hq1))]
    with z hFz hz hz1
  exact (cuspPullback_serreDerivative k (mdifferentiableAt_of_analyticAt_lift
    (Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos (by simpa using hz1)
      (slitPlane_ne_zero hz)) hFz) hz (by simpa using hz1)).symm

/-- A monic second-order modular operator in a cusp coordinate. -/
def secondOrderSerreEuler (k : ℂ) (e b₁ b₀ y : ℂ → ℂ) (q : ℂ) : ℂ :=
  serreEuler (k + 2) e (serreEuler k e y) q +
    b₁ q * serreEuler k e y q + b₀ q * y q

/-- The coordinate operator with the actual `E₂` series is the original upper-half-plane
second-order Serre operator at the logarithmic lift. -/
theorem secondOrderSerreEuler_cuspPullback (k : ℂ) {B₁ B₀ F : ℍ → ℂ} {q : ℂ}
    (hF : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (Function.Periodic.invQParam 1 q))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    secondOrderSerreEuler k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2)
      ((UpperHalfPlane.cuspFunction 1) B₁) ((UpperHalfPlane.cuspFunction 1) B₀)
        ((UpperHalfPlane.cuspFunction 1) F) q =
      secondOrderSerreOperator k B₁ B₀ F (UpperHalfPlane.ofComplex ((Function.Periodic.invQParam
        1) q)) := by
  have hq0 : q ≠ 0 := slitPlane_ne_zero hq
  have hinner := serreEuler_eventuallyEq_cuspPullback k hF hq hq1
  have htheta : eulerDeriv (serreEuler k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2)
    ((UpperHalfPlane.cuspFunction 1) F)) q =
      eulerDeriv ((UpperHalfPlane.cuspFunction 1) (serreDerivative k F)) q := by
    simp only [eulerDeriv]
    rw [hinner.deriv_eq]
  have he2 : (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) q =
      EisensteinSeries.E2 (UpperHalfPlane.ofComplex ((Function.Periodic.invQParam 1) q)) := by
    exact TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0 _
  have hB₁ : (UpperHalfPlane.cuspFunction 1) B₁ q = B₁ (UpperHalfPlane.ofComplex
    ((Function.Periodic.invQParam 1) q)) :=
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0 _
  have hB₀ : (UpperHalfPlane.cuspFunction 1) B₀ q = B₀ (UpperHalfPlane.ofComplex
    ((Function.Periodic.invQParam 1) q)) :=
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0 _
  have hFq : (UpperHalfPlane.cuspFunction 1) F q = F (UpperHalfPlane.ofComplex
    ((Function.Periodic.invQParam 1) q)) :=
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0 _
  have hDF : (UpperHalfPlane.cuspFunction 1) (serreDerivative k F) q =
      serreDerivative k F (UpperHalfPlane.ofComplex ((Function.Periodic.invQParam 1) q)) :=
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0 _
  rw [secondOrderSerreEuler, serreEuler, htheta, hinner.self_of_nhds,
    eulerDeriv_cuspPullback (mdifferentiableAt_of_analyticAt_lift
      (Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq1 hq0)
      (analyticAt_serreDerivative_lift k
        (Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq1 hq0) hF)) hq hq1,
    secondOrderSerreOperator, he2, hB₁, hB₀, hFq, hDF]
  simp only [serreDerivative, div_eq_mul_inv]

/-- The coefficient of the first Euler derivative after expanding the second-order Serre
operator. -/
def secondOrderFirstCoeff (k : ℂ) (e b₁ : ℂ → ℂ) (q : ℂ) : ℂ :=
  b₁ q - (k + 1) / 6 * e q

/-- The zeroth-order coefficient after expanding the second-order Serre operator. -/
def secondOrderZeroCoeff (k : ℂ) (e b₁ b₀ : ℂ → ℂ) (q : ℂ) : ℂ :=
  b₀ q - k / 12 * b₁ q * e q + k * (k + 2) / 144 * e q ^ 2 -
    k / 12 * eulerDeriv e q

/-- Expansion of the second-order Serre operator as an Euler differential equation. -/
theorem secondOrderSerreEuler_eq (k : ℂ) {e b₁ b₀ y : ℂ → ℂ} {q : ℂ}
    (he : DifferentiableAt ℂ e q) (hy : DifferentiableAt ℂ y q)
    (hθy : DifferentiableAt ℂ (eulerDeriv y) q) :
    secondOrderSerreEuler k e b₁ b₀ y q =
      eulerDeriv (eulerDeriv y) q + secondOrderFirstCoeff k e b₁ q * eulerDeriv y q +
        secondOrderZeroCoeff k e b₁ b₀ q * y q := by
  have hserre : deriv (serreEuler k e y) q = deriv (eulerDeriv y) q -
      k / 12 * (deriv e q * y q + e q * deriv y q) := by
    unfold serreEuler
    simpa only [Pi.sub_def, Pi.mul_def, mul_add, mul_assoc] using
      (hθy.hasDerivAt.sub
        ((he.hasDerivAt.const_mul (k / 12)).mul hy.hasDerivAt)).deriv
  rw [secondOrderSerreEuler, serreEuler, serreEuler, eulerDeriv, hserre]
  simp only [eulerDeriv, secondOrderFirstCoeff, secondOrderZeroCoeff]
  ring

/-- The Euler equation is exactly the associated ordinary regular-singular equation away from
the cusp. -/
theorem secondOrderSerreEuler_eq_sq_mul_ordinary (k : ℂ) {e b₁ b₀ y : ℂ → ℂ} {q : ℂ}
    (hq : q ≠ 0) (he : DifferentiableAt ℂ e q) (hy : DifferentiableAt ℂ y q)
    (hy' : DifferentiableAt ℂ (deriv y) q) :
    secondOrderSerreEuler k e b₁ b₀ y q = q ^ 2 *
      (deriv (deriv y) q + (1 + secondOrderFirstCoeff k e b₁ q) / q * deriv y q +
        secondOrderZeroCoeff k e b₁ b₀ q / q ^ 2 * y q) := by
  rw [secondOrderSerreEuler_eq k he hy]
  · have hEuler : deriv (eulerDeriv y) q = deriv y q + q * deriv (deriv y) q := by
      unfold eulerDeriv
      simpa only [Pi.mul_def, one_mul] using
        ((hasDerivAt_id' q).mul hy'.hasDerivAt).deriv
    simp only [eulerDeriv, hEuler]
    field_simp [hq]
    ring
  · unfold eulerDeriv
    exact differentiableAt_id.mul hy'

/-- The actual second-order modular indicial polynomial in its roadmap product form. -/
def modularIndicialPolynomial (k b₁₀ b₀₀ ρ : ℂ) : ℂ :=
  (ρ - k / 12) * (ρ - (k + 2) / 12) + b₁₀ * (ρ - k / 12) + b₀₀

/-- The ordinary indicial expression with actual E2 constants equals the modular product. -/
theorem regularSingular_indicial_eq_modular (k b₁₀ b₀₀ ρ : ℂ) :
    ρ * (ρ - 1) + (1 + b₁₀ - (k + 1) / 6) * ρ +
      (b₀₀ - k / 12 * b₁₀ + k * (k + 2) / 144) =
        modularIndicialPolynomial k b₁₀ b₀₀ ρ := by
  rw [modularIndicialPolynomial]
  ring

/-! ### Convergent Frobenius solutions of the native modular equation -/

/-- The coefficient of `y'` in the ordinary regular-singular equation associated to the
second-order modular equation. -/
def modularOrdinaryFirstCoeff (k : ℂ) (B₁ : ℍ → ℂ) (q : ℂ) : ℂ :=
  (1 + secondOrderFirstCoeff k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2)
    ((UpperHalfPlane.cuspFunction 1) B₁) q) / q

/-- The coefficient of `y` in the ordinary regular-singular equation associated to the
second-order modular equation. -/
def modularOrdinaryZeroCoeff (k : ℂ) (B₁ B₀ : ℍ → ℂ) (q : ℂ) : ℂ :=
  secondOrderZeroCoeff k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2)
    ((UpperHalfPlane.cuspFunction 1) B₁) ((UpperHalfPlane.cuspFunction 1) B₀) q / q ^ 2

/-- The Euler derivation evaluated at a point. -/
@[simp] theorem eulerDeriv_apply (y : ℂ → ℂ) (q : ℂ) :
    eulerDeriv y q = q * deriv y q := by rfl

/-- The second-order Serre operator evaluated at an upper-half-plane point. -/
@[simp] theorem secondOrderSerreOperator_apply (k : ℂ) (B₁ B₀ F : ℍ → ℂ) (τ : ℍ) :
    secondOrderSerreOperator k B₁ B₀ F τ =
      serreDerivative (k + 2) (serreDerivative k F) τ +
        B₁ τ * serreDerivative k F τ + B₀ τ * F τ := by rfl

/-- The Serre derivative in the Euler coordinate evaluated at a point. -/
@[simp] theorem serreEuler_apply (k : ℂ) (e y : ℂ → ℂ) (q : ℂ) :
    serreEuler k e y q = eulerDeriv y q - k / 12 * e q * y q := by rfl

/-- The second-order Euler-coordinate operator evaluated at a point. -/
@[simp] theorem secondOrderSerreEuler_apply (k : ℂ) (e b₁ b₀ y : ℂ → ℂ) (q : ℂ) :
    secondOrderSerreEuler k e b₁ b₀ y q =
      serreEuler (k + 2) e (serreEuler k e y) q +
        b₁ q * serreEuler k e y q + b₀ q * y q := by rfl

/-- The first coefficient of the expanded Euler equation. -/
@[simp] theorem secondOrderFirstCoeff_apply (k : ℂ) (e b₁ : ℂ → ℂ) (q : ℂ) :
    secondOrderFirstCoeff k e b₁ q = b₁ q - (k + 1) / 6 * e q := by rfl

/-- The zeroth coefficient of the expanded Euler equation. -/
@[simp] theorem secondOrderZeroCoeff_apply (k : ℂ) (e b₁ b₀ : ℂ → ℂ) (q : ℂ) :
    secondOrderZeroCoeff k e b₁ b₀ q =
      b₀ q - k / 12 * b₁ q * e q + k * (k + 2) / 144 * e q ^ 2 -
        k / 12 * eulerDeriv e q := by rfl

/-- The modular indicial polynomial in its cusp product form. -/
@[simp] theorem modularIndicialPolynomial_def (k b₁₀ b₀₀ ρ : ℂ) :
    modularIndicialPolynomial k b₁₀ b₀₀ ρ =
      (ρ - k / 12) * (ρ - (k + 2) / 12) + b₁₀ * (ρ - k / 12) + b₀₀ := by rfl

/-- The ordinary first coefficient in terms of the expanded Euler coefficient. -/
@[simp] theorem modularOrdinaryFirstCoeff_apply (k : ℂ) (B₁ : ℍ → ℂ) (q : ℂ) :
    modularOrdinaryFirstCoeff k B₁ q =
      (1 + secondOrderFirstCoeff k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2)
        (UpperHalfPlane.cuspFunction 1 B₁) q) / q := by rfl

/-- The ordinary zeroth coefficient in terms of the expanded Euler coefficient. -/
@[simp] theorem modularOrdinaryZeroCoeff_apply (k : ℂ) (B₁ B₀ : ℍ → ℂ) (q : ℂ) :
    modularOrdinaryZeroCoeff k B₁ B₀ q =
      secondOrderZeroCoeff k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2)
        (UpperHalfPlane.cuspFunction 1 B₁) (UpperHalfPlane.cuspFunction 1 B₀) q / q ^ 2 := by rfl

/-- The first ordinary coefficient scaled by q has the canonical cusp-function formula. -/
theorem mul_modularOrdinaryFirstCoeff {q : ℂ} (hq : q ≠ 0) (k : ℂ) (B₁ : ℍ → ℂ) :
    q * modularOrdinaryFirstCoeff k B₁ q =
      1 + UpperHalfPlane.cuspFunction 1 B₁ q -
        (k + 1) / 6 * UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2 q := by
  rw [modularOrdinaryFirstCoeff_apply, secondOrderFirstCoeff_apply]
  field_simp
  ring

/-- The zeroth ordinary coefficient scaled by q squared has its canonical cusp formula. -/
theorem sq_mul_modularOrdinaryZeroCoeff {q : ℂ} (hq : q ≠ 0) (k : ℂ) (B₁ B₀ : ℍ → ℂ) :
    q ^ 2 * modularOrdinaryZeroCoeff k B₁ B₀ q =
      UpperHalfPlane.cuspFunction 1 B₀ q -
        k / 12 * UpperHalfPlane.cuspFunction 1 B₁ q *
          UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2 q +
        k * (k + 2) / 144 * (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2 q) ^ 2 -
        k / 12 * eulerDeriv (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) q := by
  rw [modularOrdinaryZeroCoeff_apply, secondOrderZeroCoeff_apply]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 hq)

open EisensteinSeries

/-- The actual E2 cusp germ is analytic, with constant value one. -/
private theorem e2_germ : AnalyticAt ℂ (cuspFunction 1 E2) 0 ∧ cuspFunction 1 E2 0 = 1 := by
  have hA := analyticAt_cuspFunction_zero one_pos E2_periodic E2_mdifferentiable
    isBoundedAtImInfty_E2
  refine ⟨hA, ?_⟩
  rw [cuspFunction_apply_zero one_pos hA E2_periodic]
  exact tendsto_E2_atImInfty.limUnder_eq

/-- The original punctured ordinary coefficient contract determines the actual cusp constant. -/
theorem modularOrdinaryFirstCoeff_constant {r : ℝ} (hr : 0 < r) (k : ℂ) (B₁ : ℍ → ℂ) (fs : ℕ → ℂ)
    (hf : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < r →
      HasSum (fun n ↦ fs n * q ^ n) (q * modularOrdinaryFirstCoeff k B₁ q)) :
    fs 0 = 1 + cuspFunction 1 B₁ 0 - (k + 1) / 6 ∧
      Tendsto (cuspFunction 1 B₁) (𝓝[≠] 0) (𝓝 (cuspFunction 1 B₁ 0)) := by
  have hS : Tendsto (fun q : ℂ ↦ ∑' n, fs n * q ^ n) (𝓝[≠] 0) (𝓝 (fs 0)) := by
    have hrad := TauCeti.le_radius_ofScalars_of_summable_sub (z₀ := (0 : ℂ)) fs
      (fun q hq hqr ↦ by simpa only [sub_zero] using (hf q
        (by simpa only [sub_zero] using hq) (by simpa only [sub_zero] using hqr)).summable)
    have hS := (FormalMultilinearSeries.ofScalars ℂ fs).hasFPowerSeriesOnBall
      ((ENNReal.ofReal_pos.mpr hr).trans_le hrad)
    rw [← FormalMultilinearSeries.ofScalarsSum,
      FormalMultilinearSeries.ofScalarsSum_eq_tsum] at hS
    simpa [smul_eq_mul, zero_pow_eq] using
      hS.hasFPowerSeriesAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hE : Tendsto (cuspFunction 1 E2) (𝓝[≠] 0) (𝓝 (1 : ℂ)) := by
    simpa only [e2_germ.2] using e2_germ.1.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hball : Metric.ball (0 : ℂ) r ∈ 𝓝[≠] (0 : ℂ) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hr)
  have heq : (fun q : ℂ ↦ (∑' n, fs n * q ^ n) - 1 +
      (k + 1) / 6 * cuspFunction 1 E2 q) =ᶠ[𝓝[≠] 0] cuspFunction 1 B₁ := by
    filter_upwards [self_mem_nhdsWithin, hball] with q hq hqr
    have hq0 : q ≠ 0 := hq
    have hqr' : ‖q‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hqr
    rw [(hf q (norm_pos_iff.mpr hq0) hqr').tsum_eq,
      mul_modularOrdinaryFirstCoeff hq0 k B₁]
    ring
  have hlim : Tendsto (cuspFunction 1 B₁) (𝓝[≠] 0)
      (𝓝 (fs 0 - 1 + (k + 1) / 6)) := by
    simpa only [mul_one] using
      ((hS.sub tendsto_const_nhds).add (hE.const_mul ((k + 1) / 6))).congr' heq
  have hB : cuspFunction 1 B₁ 0 = fs 0 - 1 + (k + 1) / 6 := by
    change Function.Periodic.cuspFunction 1 (B₁ ∘ UpperHalfPlane.ofComplex) 0 = _
    rw [Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
    exact hlim.limUnder_eq
  constructor
  · linear_combination -hB
  · simpa only [← hB] using hlim

/-- The actual Euler derivative of the E2 cusp function tends to zero at the cusp. -/
private theorem euler_e2_tendsto_zero :
    Tendsto (eulerDeriv (cuspFunction 1 E2)) (𝓝[≠] 0) (𝓝 (0 : ℂ)) := by
  change Tendsto (fun q ↦ q * deriv (cuspFunction 1 E2) q) (𝓝[≠] 0) (𝓝 (0 : ℂ))
  simpa only [id_eq, zero_mul] using
    (continuousAt_id.tendsto.mul e2_germ.1.deriv.continuousAt.tendsto).mono_left
      (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 (0 : ℂ) from nhdsWithin_le_nhds)

/-- Both original punctured series contracts determine the actual zeroth coefficient. -/
theorem modularOrdinaryZeroCoeff_constant {r : ℝ} (hr : 0 < r) (k : ℂ) (B₁ B₀ : ℍ → ℂ)
    (fs gs : ℕ → ℂ)
    (hf : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < r →
      HasSum (fun n ↦ fs n * q ^ n) (q * modularOrdinaryFirstCoeff k B₁ q))
    (hg : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < r →
      HasSum (fun n ↦ gs n * q ^ n) (q ^ 2 * modularOrdinaryZeroCoeff k B₁ B₀ q)) :
    gs 0 = cuspFunction 1 B₀ 0 - k / 12 * cuspFunction 1 B₁ 0 +
      k * (k + 2) / 144 := by
  have hS : Tendsto (fun q : ℂ ↦ ∑' n, gs n * q ^ n) (𝓝[≠] 0) (𝓝 (gs 0)) := by
    have hrad := TauCeti.le_radius_ofScalars_of_summable_sub (z₀ := (0 : ℂ)) gs
      (fun q hq hqr ↦ by simpa only [sub_zero] using (hg q
        (by simpa only [sub_zero] using hq) (by simpa only [sub_zero] using hqr)).summable)
    have hS := (FormalMultilinearSeries.ofScalars ℂ gs).hasFPowerSeriesOnBall
      ((ENNReal.ofReal_pos.mpr hr).trans_le hrad)
    rw [← FormalMultilinearSeries.ofScalarsSum,
      FormalMultilinearSeries.ofScalarsSum_eq_tsum] at hS
    simpa [smul_eq_mul, zero_pow_eq] using
      hS.hasFPowerSeriesAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hE : Tendsto (cuspFunction 1 E2) (𝓝[≠] 0) (𝓝 (1 : ℂ)) := by
    simpa only [e2_germ.2] using e2_germ.1.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hB₁ := (modularOrdinaryFirstCoeff_constant hr k B₁ fs hf).2
  have hball : Metric.ball (0 : ℂ) r ∈ 𝓝[≠] (0 : ℂ) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hr)
  have heq : (fun q : ℂ ↦ (∑' n, gs n * q ^ n) +
      k / 12 * (cuspFunction 1 B₁ q * cuspFunction 1 E2 q) -
      (k * (k + 2) / 144) * (cuspFunction 1 E2 q) ^ 2 +
      k / 12 * eulerDeriv (cuspFunction 1 E2) q) =ᶠ[𝓝[≠] 0] cuspFunction 1 B₀ := by
    filter_upwards [self_mem_nhdsWithin, hball] with q hq hqr
    have hq0 : q ≠ 0 := hq
    have hqr' : ‖q‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hqr
    rw [(hg q (norm_pos_iff.mpr hq0) hqr').tsum_eq,
      sq_mul_modularOrdinaryZeroCoeff hq0 k B₁ B₀]
    ring
  have hlim : Tendsto (cuspFunction 1 B₀) (𝓝[≠] 0)
      (𝓝 (gs 0 + k / 12 * cuspFunction 1 B₁ 0 - k * (k + 2) / 144)) := by
    simpa only [one_pow, mul_one, mul_zero, add_zero] using
      (((hS.add ((hB₁.mul hE).const_mul (k / 12))).sub
        ((hE.pow 2).const_mul (k * (k + 2) / 144))).add
        (euler_e2_tendsto_zero.const_mul (k / 12))).congr' heq
  have hB : cuspFunction 1 B₀ 0 =
      gs 0 + k / 12 * cuspFunction 1 B₁ 0 - k * (k + 2) / 144 := by
    change Function.Periodic.cuspFunction 1 (B₀ ∘ UpperHalfPlane.ofComplex) 0 = _
    rw [Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
    exact hlim.limUnder_eq
  linear_combination -hB

/-- The original coefficient contracts identify the native indicial polynomial with
its actual modular product form, without free E2 or Euler-E2 constants. -/
theorem regularSingular_indicial_eq_modular_of_coefficients {r : ℝ} (hr : 0 < r) (k ρ : ℂ)
    (B₁ B₀ : ℍ → ℂ) (fs gs : ℕ → ℂ)
    (hf : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < r →
      HasSum (fun n ↦ fs n * q ^ n) (q * modularOrdinaryFirstCoeff k B₁ q))
    (hg : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < r →
      HasSum (fun n ↦ gs n * q ^ n) (q ^ 2 * modularOrdinaryZeroCoeff k B₁ B₀ q)) :
    ρ * (ρ - 1) + fs 0 * ρ + gs 0 =
      modularIndicialPolynomial k (cuspFunction 1 B₁ 0) (cuspFunction 1 B₀ 0) ρ := by
  rw [(modularOrdinaryFirstCoeff_constant hr k B₁ fs hf).1,
    modularOrdinaryZeroCoeff_constant hr k B₁ B₀ fs gs hf hg]
  exact regularSingular_indicial_eq_modular k (cuspFunction 1 B₁ 0)
    (cuspFunction 1 B₀ 0) ρ


/-- If the associated ordinary equation holds at a point `q` in the slit unit disc,
then the native second-order Serre operator vanishes at
`UpperHalfPlane.ofComplex ((Function.Periodic.invQParam 1) q)`. -/
theorem secondOrderSerreOperator_eq_zero_of_ordinary (k : ℂ) {B₁ B₀ F : ℍ → ℂ} {q : ℂ}
    (hF : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (Function.Periodic.invQParam 1 q))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1)
    (hode : deriv (deriv ((UpperHalfPlane.cuspFunction 1) F)) q +
      modularOrdinaryFirstCoeff k B₁ q * deriv ((UpperHalfPlane.cuspFunction 1) F) q +
      modularOrdinaryZeroCoeff k B₁ B₀ q * (UpperHalfPlane.cuspFunction 1) F q = 0) :
    secondOrderSerreOperator k B₁ B₀ F
        (UpperHalfPlane.ofComplex ((Function.Periodic.invQParam 1) q)) = 0 := by
  have hcusp := analyticAt_cuspPullback_of_lift hF hq
  have hy' := hcusp.deriv.differentiableAt
  have he : DifferentiableAt ℂ (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) q :=
    differentiableAt_cuspPullback E2_mdifferentiable.mdifferentiableAt hq hq1
  have hy := hcusp.differentiableAt
  rw [← secondOrderSerreEuler_cuspPullback k hF hq hq1,
    secondOrderSerreEuler_eq_sq_mul_ordinary k (slitPlane_ne_zero hq) he hy hy']
  have h := congrArg (fun z : ℂ ↦ q ^ 2 * z) hode
  rw [mul_zero] at h
  simpa only [modularOrdinaryFirstCoeff, modularOrdinaryZeroCoeff] using h


/-- The exponential cusp coordinate locally inverts its logarithmic lift on the slit plane. -/
private theorem invQParam_qParam_eventuallyEq {q : ℂ} (hq : q ∈ slitPlane) :
    (fun z ↦ Function.Periodic.invQParam 1 (Function.Periodic.qParam 1 z))
      =ᶠ[𝓝 (Function.Periodic.invQParam 1 q)] id := by
  have hmul : (2 * π * I) * Function.Periodic.invQParam 1 q = Complex.log q := by
    simp only [Function.Periodic.invQParam, Complex.ofReal_one]
    field_simp
  have hlow : -π < ((2 * π * I) * Function.Periodic.invQParam 1 q).im := by
    rw [hmul]
    exact Complex.neg_pi_lt_log_im q
  have hhigh : ((2 * π * I) * Function.Periodic.invQParam 1 q).im < π := by
    rw [hmul, Complex.log_im]
    apply Complex.arg_lt_pi_iff.mpr
    exact (mem_slitPlane_iff.mp hq).imp le_of_lt id
  have hc : Continuous (fun z : ℂ ↦ ((2 * π * I) * z).im) :=
    Complex.continuous_im.comp (continuous_const.mul continuous_id)
  have helow := continuousAt_const.eventually_lt hc.continuousAt hlow
  have hehigh := hc.continuousAt.eventually_lt continuousAt_const hhigh
  filter_upwards [helow, hehigh] with z hzlow hzhigh
  simp only [Function.Periodic.invQParam, Function.Periodic.qParam, Complex.ofReal_one, div_one]
  rw [Complex.log_exp hzlow hzhigh.le]
  change 1 / (2 * ↑π * I) * (2 * ↑π * I * z) = z
  field_simp

/-- Analyticity of the logarithmic cusp pullback implies analyticity of the original germ. -/
private theorem analyticAt_of_comp_invQParam {f : ℂ → ℂ} {q : ℂ} (hq : q ∈ slitPlane)
    (hf : AnalyticAt ℂ (f ∘ Function.Periodic.invQParam 1) q) :
    AnalyticAt ℂ f (Function.Periodic.invQParam 1 q) := by
  have hqp : AnalyticAt ℂ (Function.Periodic.qParam 1) (Function.Periodic.invQParam 1 q) :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Eventually.of_forall (fun _ ↦ Function.Periodic.differentiable_qParam.differentiableAt))
  have hcomp := hf.comp_of_eq hqp
    (Function.Periodic.qParam_right_inv one_ne_zero (slitPlane_ne_zero hq))
  apply hcomp.congr
  filter_upwards [invQParam_qParam_eventuallyEq hq] with z hz
  simp only [Function.comp_apply, hz, id_eq]


/-- The supplied series identifies an analytic cusp germ on exactly the original open domain. -/
private theorem analyticAt_cusp_of_series {F : ℍ → ℂ} {w : ℂ → ℂ} {r : ℝ} {q : ℂ}
    (hd : DifferentiableOn ℂ w {z | z ∈ slitPlane ∧ ‖z‖ < r})
    (heq : Set.EqOn (UpperHalfPlane.cuspFunction 1 F) w
      {z | z ∈ slitPlane ∧ ‖z‖ < r ∧ ‖z‖ < 1})
    (hq : q ∈ slitPlane) (hqr : ‖q‖ < r) (hq1 : ‖q‖ < 1) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 F) q := by
  have hopen : IsOpen {z : ℂ | z ∈ slitPlane ∧ ‖z‖ < r ∧ ‖z‖ < 1} :=
    isOpen_slitPlane.inter ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_norm continuous_const))
  have hdiff : DifferentiableOn ℂ w {z | z ∈ slitPlane ∧ ‖z‖ < r ∧ ‖z‖ < 1} :=
    hd.mono (by intro z hz; exact ⟨hz.1, hz.2.1⟩)
  exact (hdiff.congr heq).analyticOnNhd hopen q ⟨hq, hqr, hq1⟩


/-- The local exponential inverse transfers a supplied analytic cusp germ back to its lift. -/
private theorem analyticAt_lift_of_analyticAt_cuspPullback {F : ℍ → ℂ} {q : ℂ}
    (hcusp : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 F) q) (hq : q ∈ slitPlane) :
    AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (Function.Periodic.invQParam 1 q) := by
  have hcomp : AnalyticAt ℂ ((F ∘ UpperHalfPlane.ofComplex) ∘
      Function.Periodic.invQParam 1) q := by
    apply hcusp.congr
    filter_upwards [eventually_ne_nhds (slitPlane_ne_zero hq)] with z hz
    simpa only [Function.comp_apply] using
      TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hz F
  exact analyticAt_of_comp_invQParam hq hcomp

/-- A locally equal ordinary solution transfers both differentiability and its Serre equation. -/
private theorem transfer_of_ordinary_germ (k : ℂ) {B₁ B₀ F : ℍ → ℂ} {w : ℂ → ℂ}
    {q : ℂ} (hF : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex)
      (Function.Periodic.invQParam 1 q)) {r : ℝ} (hq : q ∈ slitPlane) (hqr : ‖q‖ < r)
    (hq1 : ‖q‖ < 1)
    (heq : Set.EqOn (UpperHalfPlane.cuspFunction 1 F) w
      {z | z ∈ slitPlane ∧ ‖z‖ < r ∧ ‖z‖ < 1})
    (hode : deriv (deriv w) q + modularOrdinaryFirstCoeff k B₁ q * deriv w q +
      modularOrdinaryZeroCoeff k B₁ B₀ q * w q = 0) :
    DifferentiableAt ℂ (UpperHalfPlane.cuspFunction 1 F) q ∧
      secondOrderSerreOperator k B₁ B₀ F
        (UpperHalfPlane.ofComplex ((Function.Periodic.invQParam 1) q)) = 0 := by
  refine ⟨(analyticAt_cuspPullback_of_lift hF hq).differentiableAt, ?_⟩
  have hmem : q ∈ {z : ℂ | z ∈ slitPlane ∧ ‖z‖ < r ∧ ‖z‖ < 1} := ⟨hq, hqr, hq1⟩
  have hopen : IsOpen {z : ℂ | z ∈ slitPlane ∧ ‖z‖ < r ∧ ‖z‖ < 1} :=
    isOpen_slitPlane.inter ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_norm continuous_const))
  have hderiv := heq.deriv hopen
  have hsecond := hderiv.deriv hopen
  apply secondOrderSerreOperator_eq_zero_of_ordinary k hF hq hq1
  rw [hsecond hmem, hderiv hmem, heq hmem]
  exact hode

/-- If the cusp pullback of a given `F` agrees with the Frobenius series
on the slit disc of radius `min r 1`, then the coefficient series is summable
for `‖q‖ < r` and `F` satisfies the Serre equation at the corresponding lifts
near the cusp. -/
theorem regularSingular_modular_solution (k ρ : ℂ) {B₁ B₀ F : ℍ → ℂ} {r : ℝ}
    {fs gs a : ℕ → ℂ}
    (hf : ∀ q, 0 < ‖q‖ → ‖q‖ < r →
      HasSum (fun s ↦ fs s * q ^ s) (q * modularOrdinaryFirstCoeff k B₁ q))
    (hg : ∀ q, 0 < ‖q‖ → ‖q‖ < r →
      HasSum (fun s ↦ gs s * q ^ s) (q ^ 2 * modularOrdinaryZeroCoeff k B₁ B₀ q))
    (hρ : 0 < r → modularIndicialPolynomial k
      (cuspFunction 1 B₁ 0) (cuspFunction 1 B₀ 0) ρ = 0)
    (ha : ∀ s : ℕ, 1 ≤ s →
      ((ρ + s) * (ρ + s - 1) + fs 0 * (ρ + s) + gs 0) * a s =
        -∑ j ∈ Finset.range s, ((ρ + j) * fs (s - j) + gs (s - j)) * a j)
    (hseries : ∀ q, q ∈ slitPlane → ‖q‖ < r → ‖q‖ < 1 →
      (UpperHalfPlane.cuspFunction 1) F q = q ^ ρ * ∑' s, a s * q ^ s) :
    (∀ q, ‖q‖ < r → Summable fun s ↦ a s * q ^ s) ∧
      DifferentiableOn ℂ ((UpperHalfPlane.cuspFunction 1) F) {q | q ∈ slitPlane ∧ ‖q‖ < r ∧ ‖q‖ <
        1} ∧
      ∀ q, q ∈ slitPlane → ‖q‖ < r → ‖q‖ < 1 →
        secondOrderSerreOperator k B₁ B₀ F
          (UpperHalfPlane.ofComplex ((Function.Periodic.invQParam 1) q)) = 0 := by
  by_cases hr : 0 < r
  · have hroot : ρ * (ρ - 1) + fs 0 * ρ + gs 0 = 0 := by
      rw [regularSingular_indicial_eq_modular_of_coefficients hr k ρ B₁ B₀ fs gs hf hg]
      exact hρ hr
    have hreg := TauCeti.regularSingular_solution (z₀ := 0) (r := r) (fs := fs) (gs := gs)
      (a := a) (f := modularOrdinaryFirstCoeff k B₁) (g := modularOrdinaryZeroCoeff k B₁ B₀)
      (fun q hq hqr ↦ by simpa using hf q (by simpa using hq) (by simpa using hqr))
      (fun q hq hqr ↦ by simpa using hg q (by simpa using hq) (by simpa using hqr))
      hroot ha (w := fun q ↦ q ^ ρ * ∑' s, a s * q ^ s) (by simp)
    have hcusp : ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < r → ‖q‖ < 1 →
        AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 F) q := by
      intro q hq hqr hq1
      apply analyticAt_cusp_of_series (by simpa using hreg.2.1)
        (fun z hz ↦ hseries z hz.1 hz.2.1 hz.2.2) hq hqr hq1
    refine ⟨by simpa using hreg.1, ?_, ?_⟩
    · intro q hq
      exact (hcusp q hq.1 hq.2.1 hq.2.2).differentiableAt.differentiableWithinAt
    · intro q hq hqr hq1
      apply (transfer_of_ordinary_germ k
        (analyticAt_lift_of_analyticAt_cuspPullback (hcusp q hq hqr hq1) hq) hq hqr hq1
        (fun z hz ↦ hseries z hz.1 hz.2.1 hz.2.2) ?_).2
      simpa using hreg.2.2 q (by simpa using hq) (by simpa using hqr)
  · have hnot : ∀ q : ℂ, ¬‖q‖ < r :=
      fun q ↦ not_lt_of_ge ((le_of_not_gt hr).trans (norm_nonneg q))
    exact ⟨fun q hqr ↦ False.elim (hnot q hqr),
      fun q hq ↦ False.elim (hnot q hq.2.1),
      fun q _ hqr _ ↦ False.elim (hnot q hqr)⟩

/-- If the cusp pullback of a given `F` agrees with the resonant
Frobenius expression on the slit disc of radius `min r 1`, then the `b` coefficient
series is summable for `‖q‖ < r` and `F` satisfies the Serre equation at the
corresponding lifts near the cusp. -/
theorem regularSingular_log_modular_solution (k α₁ α₂ c : ℂ) (N : ℕ)
    {B₁ B₀ F : ℍ → ℂ} {r : ℝ} {fs gs a b : ℕ → ℂ}
    (hf : ∀ q, 0 < ‖q‖ → ‖q‖ < r →
      HasSum (fun s ↦ fs s * q ^ s) (q * modularOrdinaryFirstCoeff k B₁ q))
    (hg : ∀ q, 0 < ‖q‖ → ‖q‖ < r →
      HasSum (fun s ↦ gs s * q ^ s) (q ^ 2 * modularOrdinaryZeroCoeff k B₁ B₀ q))
    (hα₁ : 0 < r → modularIndicialPolynomial k
      (cuspFunction 1 B₁ 0) (cuspFunction 1 B₀ 0) α₁ = 0) (hN : α₁ = α₂ + N)
    (ha : ∀ s : ℕ, 1 ≤ s →
      ((α₁ + s) * (α₁ + s - 1) + fs 0 * (α₁ + s) + gs 0) * a s =
        -∑ j ∈ Finset.range s, ((α₁ + j) * fs (s - j) + gs (s - j)) * a j)
    (hb : ∀ s < N, ((α₂ + s) * (α₂ + s - 1) + fs 0 * (α₂ + s) + gs 0) * b s =
      -∑ j ∈ Finset.range s, ((α₂ + j) * fs (s - j) + gs (s - j)) * b j)
    (hb' : ∀ s : ℕ, ((α₁ + s) * (α₁ + s - 1) + fs 0 * (α₁ + s) + gs 0) * b (s + N) =
      -∑ j ∈ Finset.range (s + N), ((α₂ + j) * fs (s + N - j) + gs (s + N - j)) * b j -
        c * ((2 * (α₁ + s) - 1) * a s + ∑ j ∈ Finset.range (s + 1), fs (s - j) * a j))
    (hseries : ∀ q, q ∈ slitPlane → ‖q‖ < r → ‖q‖ < 1 →
      (UpperHalfPlane.cuspFunction 1) F q = q ^ α₂ * (∑' s, b s * q ^ s) +
        c * (q ^ α₁ * (∑' s, a s * q ^ s) * log q)) :
    (∀ q, ‖q‖ < r → Summable fun s ↦ b s * q ^ s) ∧
      DifferentiableOn ℂ ((UpperHalfPlane.cuspFunction 1) F) {q | q ∈ slitPlane ∧ ‖q‖ < r ∧ ‖q‖ <
        1} ∧
      ∀ q, q ∈ slitPlane → ‖q‖ < r → ‖q‖ < 1 →
        secondOrderSerreOperator k B₁ B₀ F
          (UpperHalfPlane.ofComplex ((Function.Periodic.invQParam 1) q)) = 0 := by
  by_cases hr : 0 < r
  · have hroot : α₁ * (α₁ - 1) + fs 0 * α₁ + gs 0 = 0 := by
      rw [regularSingular_indicial_eq_modular_of_coefficients hr k α₁ B₁ B₀ fs gs hf hg]
      exact hα₁ hr
    have hreg := TauCeti.regularSingular_log_solution (z₀ := 0) (r := r) (fs := fs) (gs := gs)
      (a := a) (b := b) (α₁ := α₁) (α₂ := α₂) (c := c) (N := N)
      (f := modularOrdinaryFirstCoeff k B₁) (g := modularOrdinaryZeroCoeff k B₁ B₀)
      (fun q hq hqr ↦ by simpa using hf q (by simpa using hq) (by simpa using hqr))
      (fun q hq hqr ↦ by simpa using hg q (by simpa using hq) (by simpa using hqr))
      hroot hN ha hb hb'
      (w := fun q ↦ q ^ α₂ * (∑' s, b s * q ^ s) +
        c * (q ^ α₁ * (∑' s, a s * q ^ s) * log q)) (by simp)
    have hcusp : ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < r → ‖q‖ < 1 →
        AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 F) q := by
      intro q hq hqr hq1
      apply analyticAt_cusp_of_series (by simpa using hreg.2.1)
        (fun z hz ↦ hseries z hz.1 hz.2.1 hz.2.2) hq hqr hq1
    refine ⟨by simpa using hreg.1, ?_, ?_⟩
    · intro q hq
      exact (hcusp q hq.1 hq.2.1 hq.2.2).differentiableAt.differentiableWithinAt
    · intro q hq hqr hq1
      apply (transfer_of_ordinary_germ k
        (analyticAt_lift_of_analyticAt_cuspPullback (hcusp q hq hqr hq1) hq) hq hqr hq1
        (fun z hz ↦ hseries z hz.1 hz.2.1 hz.2.2) ?_).2
      simpa using hreg.2.2 q (by simpa using hq) (by simpa using hqr)
  · have hnot : ∀ q : ℂ, ¬‖q‖ < r :=
      fun q ↦ not_lt_of_ge ((le_of_not_gt hr).trans (norm_nonneg q))
    exact ⟨fun q hqr ↦ False.elim (hnot q hqr),
      fun q hq ↦ False.elim (hnot q hq.2.1),
      fun q _ hqr _ ↦ False.elim (hnot q hqr)⟩


end TauCeti.ModularCovariantDifferentialEquations
