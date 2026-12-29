/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.Analysis.Calculus.EulerDeriv.Basic
public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.HeatEquation
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Comp

/-!
# Normalized derivatives of raw cusp functions

At nonnegative cusp width, the Euler derivative agrees with the native normalized
upper-half-plane derivative multiplied by the width. The basic cusp-function API
remains independent of the normalized derivative and its modular-form notation.

The first Euler formula at `q = 𝕢 h τ` describes the cusp-coordinate chain rule.
The width-two nome specialization is
`TauCeti.UpperHalfPlane.eulerDeriv_cuspFunction_qParam_two`.

The nome derivative `TauCeti.nomeDeriv` of `JacobiTheta/HeatEquation` is the width-two case:
`TauCeti.nomeDeriv_comp_ofComplex` states `nomeDeriv (F ∘ ofComplex) = 2 D F`.

The first-order Serre cusp formulas `TauCeti.serreEuler`, `TauCeti.serreEuler_apply`,
`TauCeti.UpperHalfPlane.cuspFunction_serreDerivative`, and
`TauCeti.serreEuler_eventuallyEq_cuspFunction_serreDerivative` express the native
Serre step and its analytic germ in this same cusp coordinate.
-/

public noncomputable section

open UpperHalfPlane
open scoped Manifold Topology

namespace TauCeti

open Complex Filter Function Real

variable {h : ℝ}


/-- The Euler operator on the cusp function of an `h`-periodic map is
`h / (2 π i)` times its representative's derivative: the width times the normalized derivative.
The formula holds at every width and for totalized derivatives. -/
theorem UpperHalfPlane.eulerDeriv_cuspFunction_qParam (f : ℍ → ℂ) {g : ℂ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) h) {τ : ℂ}
    (hfg : f ∘ ofComplex =ᶠ[𝓝 τ] g) :
    eulerDeriv (cuspFunction h f) (Function.Periodic.qParam h τ) =
      h / (2 * Real.pi * Complex.I) * deriv g τ := by
  by_cases hh : h = 0
  · subst h
    have heq : cuspFunction 0 f =ᶠ[𝓝 (Function.Periodic.qParam 0 τ)]
        fun _ ↦ f (ofComplex 0) := by
      filter_upwards [eventually_ne_nhds (Function.Periodic.qParam_ne_zero τ)] with z hz
      rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hz]
      simp [Function.Periodic.invQParam]
    rw [eulerDeriv_apply, smul_eq_mul, heq.deriv_eq, deriv_const]
    simp
  · have heq : cuspFunction h f ∘ Function.Periodic.qParam h = f ∘ ofComplex :=
      funext fun z ↦ Function.Periodic.eq_cuspFunction hh hfper z
    have hn := mul_ne_zero (Function.Periodic.qParam_ne_zero (h := h) τ)
      (div_ne_zero Complex.two_pi_I_ne_zero (Complex.ofReal_ne_zero.mpr hh))
    have hd := (Periodic.hasStrictDerivAt_qParam h τ).deriv_comp
      (F := cuspFunction h f) hn
    rw [heq, hfg.deriv_eq] at hd
    simp only [smul_eq_mul] at hd
    rw [eulerDeriv_apply, smul_eq_mul, hd]
    field_simp [Complex.ofReal_ne_zero.mpr hh]
end TauCeti

namespace TauCeti.UpperHalfPlane

/-- The factor `h / (2 π i)` of the Euler operator at width `h = 2`. -/
private theorem two_div_two_pi_mul_I :
    ((2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) =
      ((Real.pi : ℂ) * Complex.I)⁻¹ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

open _root_.UpperHalfPlane
open scoped Topology

/-- At width two, the Euler derivative of a periodic cusp function is the nome derivative
of any function representing its local germ. -/
theorem eulerDeriv_cuspFunction_qParam_two (f : ℍ → ℂ) {g : ℂ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 2) {τ : ℂ}
    (hfg : f ∘ ofComplex =ᶠ[𝓝 τ] g) :
    TauCeti.eulerDeriv (cuspFunction 2 f) (Function.Periodic.qParam 2 τ) = nomeDeriv g τ := by
  rw [eulerDeriv_cuspFunction_qParam (h := (2 : ℝ)) f hfper hfg, nomeDeriv_def]
  rw [two_div_two_pi_mul_I]

open Complex Filter Function Real

open Derivative in
/-- At nonnegative width, the Euler derivative of a cusp pullback is the native
normalized derivative at the logarithmic lift, multiplied by the cusp width. -/
theorem eulerDeriv_cuspFunction {h : ℝ} (hh : 0 ≤ h) {F : ℍ → ℂ} {q : ℂ}
    (hF : 0 < h → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (UpperHalfPlane.ofComplex (Function.Periodic.invQParam h q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    TauCeti.eulerDeriv ((UpperHalfPlane.cuspFunction h) F) q =
      (h : ℂ) * D F (UpperHalfPlane.ofComplex
      ((Function.Periodic.invQParam h) q)) := by
  rcases hh.eq_or_lt with rfl | hpos
  · have hcusp := TauCeti.UpperHalfPlane.hasDerivAt_cuspFunction_of_mem_slitPlane hF hq hq1
    have hd := hcusp.deriv
    simp only [Complex.ofReal_zero, zero_div, zero_mul, mul_zero] at hd
    rw [TauCeti.eulerDeriv_apply, smul_eq_mul, hd, mul_zero, Complex.ofReal_zero, zero_mul]
  · have hF := hF hpos
    have hq0 : q ≠ 0 := slitPlane_ne_zero hq
    have him : 0 < ((Function.Periodic.invQParam h) q).im := by
      exact Function.Periodic.im_invQParam_pos_of_norm_lt_one hpos hq1 hq0
    have hcusp := TauCeti.UpperHalfPlane.hasDerivAt_cuspFunction_of_mem_slitPlane
      (fun _ ↦ hF) hq hq1
    rw [TauCeti.eulerDeriv_apply, smul_eq_mul, hcusp.deriv, normalizedDerivOfComplex]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
    field_simp [hq0, Complex.two_pi_I_ne_zero]


end TauCeti.UpperHalfPlane

namespace TauCeti

open Complex Real

open Derivative in
/-- The nome derivative is twice Mathlib's normalized derivative on the upper half-plane:
`nomeDeriv (F ∘ ofComplex) = 2 D F`, the width-two case of the cusp-width formula above. -/
theorem nomeDeriv_comp_ofComplex (F : ℍ → ℂ) (z : ℍ) :
    nomeDeriv (F ∘ (_root_.UpperHalfPlane.ofComplex : ℂ → ℍ)) z =
      2 * normalizedDerivOfComplex F z := by
  rw [nomeDeriv_def, normalizedDerivOfComplex]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end TauCeti

/-! ## Serre derivatives in a cusp coordinate -/

open Complex Filter Function Real UpperHalfPlane Derivative
open scoped Topology Manifold

namespace TauCeti

/-- The Serre derivative written in a cusp coordinate with Eisenstein series `e`. -/
def serreEuler (k : ℂ) (e y : ℂ → ℂ) (q : ℂ) : ℂ :=
  TauCeti.eulerDeriv y q - k / 12 * e q * y q


/-- The Serre derivative in the Euler coordinate evaluated at a point. -/
theorem serreEuler_apply (k : ℂ) (e y : ℂ → ℂ) (q : ℂ) :
    serreEuler k e y q = TauCeti.eulerDeriv y q - k / 12 * e q * y q := (rfl)


namespace UpperHalfPlane

/-- A native Serre derivative pulls back to its Euler-coordinate expression. -/
theorem cuspFunction_serreDerivative (k : ℂ) {F : ℍ → ℂ} {q : ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    (UpperHalfPlane.cuspFunction 1) (serreDerivative k F) q = serreEuler k
      (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) ((UpperHalfPlane.cuspFunction 1) F) q :=
      by
  have hq0 : q ≠ 0 := slitPlane_ne_zero hq
  rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0, serreEuler,
    TauCeti.UpperHalfPlane.eulerDeriv_cuspFunction one_pos.le (fun _ ↦ hF) hq hq1,
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0,
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0]
  simp only [serreDerivative, div_eq_mul_inv, Complex.ofReal_one, one_mul]

end UpperHalfPlane

/-- Near a point of the slit unit disc, `serreEuler k` applied to the width-one cusp function
of `F` agrees as a germ with the width-one cusp function of `serreDerivative k F`. -/
theorem serreEuler_eventuallyEq_cuspFunction_serreDerivative (k : ℂ) {F : ℍ → ℂ} {q : ℂ}
    (hF : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (Function.Periodic.invQParam 1 q))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    serreEuler k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) ((UpperHalfPlane.cuspFunction
      1) F) =ᶠ[𝓝 q]
      (UpperHalfPlane.cuspFunction 1) (serreDerivative k F) := by
  have hinv := TauCeti.Periodic.analyticAt_invQParam (h := 1) hq
  filter_upwards [hinv.differentiableAt.continuousAt.tendsto.eventually
      hF.eventually_analyticAt, isOpen_slitPlane.mem_nhds hq,
    continuous_norm.continuousAt.eventually_lt continuousAt_const hq1]
    with z hFz hz hz1
  exact (TauCeti.UpperHalfPlane.cuspFunction_serreDerivative k
    ((TauCeti.UpperHalfPlane.mdifferentiableAt_ofComplex_invQParam_iff one_pos
      (slitPlane_ne_zero hz) (by simpa using hz1)).mpr hFz.differentiableAt)
    hz (by simpa using hz1)).symm

end TauCeti
