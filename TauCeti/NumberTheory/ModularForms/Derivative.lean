/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.Analysis.Complex.UpperHalfPlane.CuspCoordinate
public import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# The normalized derivative in a cusp coordinate

At any positive width, the Euler derivative of the canonical cusp function is the width
times the normalized complex derivative. The file also shows that the normalized and Serre
derivatives preserve local analyticity and neighborhood holomorphy, and gives the chain-rule
derivative of the
canonical cusp function.
-/

public section
noncomputable section
open UpperHalfPlane ModularForm Derivative
open scoped Manifold Topology
namespace TauCeti.SerreDerivative

/-- At a positive lift, the actual normalized derivative preserves an analytic germ. -/
theorem analyticAt_normalizedDerivOfComplex_comp_ofComplex {F : ℍ → ℂ} {z : ℂ}
    (hz : 0 < z.im) (hF : AnalyticAt ℂ (F ∘ ofComplex) z) :
    AnalyticAt ℂ (normalizedDerivOfComplex F ∘ ofComplex) z := by
  have hD : AnalyticAt ℂ (fun w ↦ (2 * Real.pi * Complex.I)⁻¹ *
      deriv (F ∘ ofComplex) w) z := analyticAt_const.mul hF.deriv
  apply hD.congr
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  simp only [Function.comp_apply, normalizedDerivOfComplex, ofComplex_apply_of_im_pos hw]

/-- At a positive lift, a Serre derivative of any complex weight preserves an analytic germ. -/
theorem analyticAt_serreDerivative_comp_ofComplex (k : ℂ) {F : ℍ → ℂ} {z : ℂ}
    (hz : 0 < z.im) (hF : AnalyticAt ℂ (F ∘ ofComplex) z) :
    AnalyticAt ℂ (serreDerivative k F ∘ ofComplex) z := by
  have hD := analyticAt_normalizedDerivOfComplex_comp_ofComplex hz hF
  have hE := (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).analyticOnNhd
    isOpen_upperHalfPlaneSet z hz
  have hA : AnalyticAt ℂ (fun w ↦ (normalizedDerivOfComplex F ∘ ofComplex) w -
      (k * 12⁻¹) * (EisensteinSeries.E2 ∘ ofComplex) w * (F ∘ ofComplex) w) z :=
    hD.sub ((analyticAt_const.mul hE).mul hF)
  convert hA using 1
  ext w
  simp only [Function.comp_apply, serreDerivative_apply]

/-- Holomorphy on a neighborhood propagates to the actual normalized derivative there. -/
theorem eventually_differentiableAt_normalizedDerivOfComplex_comp_ofComplex
    (F : ℍ → ℂ) {z : ℂ} (hz : 0 < z.im)
    (hF : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (F ∘ ofComplex) w) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (normalizedDerivOfComplex F ∘ ofComplex) w := by
  have hA : AnalyticAt ℂ (F ∘ ofComplex) z :=
    (show DifferentiableOn ℂ (F ∘ ofComplex)
      {w | DifferentiableAt ℂ (F ∘ ofComplex) w} from
      fun w hw => hw.differentiableWithinAt).analyticAt hF
  exact (analyticAt_normalizedDerivOfComplex_comp_ofComplex hz hA).eventually_analyticAt.mono
    fun _ hw ↦ hw.differentiableAt

/-- A Serre step preserves holomorphy on the same neighborhood, with no global hypothesis. -/
theorem eventually_differentiableAt_serreDerivative_comp_ofComplex (k : ℂ) (F : ℍ → ℂ)
    {z : ℂ} (hz : 0 < z.im)
    (hF : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (F ∘ ofComplex) w) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (serreDerivative k F ∘ ofComplex) w := by
  have hD := eventually_differentiableAt_normalizedDerivOfComplex_comp_ofComplex F hz hF
  filter_upwards [hD, hF, isOpen_upperHalfPlaneSet.mem_nhds hz] with w hwD hwF hwim
  have hE := UpperHalfPlane.mdifferentiableAt_iff.mp
    (_root_.E2_mdifferentiable (ofComplex w))
  rw [ofComplex_apply_of_im_pos hwim] at hE
  have h := hwD.sub ((hE.const_mul (k * 12⁻¹)).mul hwF)
  convert h using 1
  ext u
  simp only [Function.comp_apply, serreDerivative_apply, Pi.sub_apply, Pi.mul_apply]

end TauCeti.SerreDerivative

namespace TauCeti.UpperHalfPlane

/-- Differentiate a holomorphic function along a positive-width logarithmic cusp coordinate. -/
theorem hasDerivAt_cuspFunction (w : ℝ) (hw : 0 < w) {F : ℍ → ℂ} {q : ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam w q)))
    (hq : q ∈ Complex.slitPlane) (hq1 : ‖q‖ < 1) :
    HasDerivAt (_root_.UpperHalfPlane.cuspFunction w F)
      (deriv (F ∘ _root_.UpperHalfPlane.ofComplex) (Function.Periodic.invQParam w q) *
        ((w : ℂ) / (2 * Real.pi * Complex.I) * q⁻¹)) q := by
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hw hq1 hq0
  have hdiff := _root_.UpperHalfPlane.mdifferentiableAt_iff.mp
    hF
  rw [_root_.UpperHalfPlane.ofComplex_apply_of_im_pos him] at hdiff
  apply (hdiff.hasDerivAt.comp q (hasDerivAt_invQParam w hq)).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hq0] with z hz0
  exact Function.Periodic.cuspFunction_eq_of_ne_zero w
    (F ∘ _root_.UpperHalfPlane.ofComplex) hz0



/-- The Euler derivative at positive width is the width times the normalized derivative. -/
theorem mul_deriv_cuspFunction_eq_width_mul_normalizedDerivOfComplex
    (w : ℝ) (hw : 0 < w) {F : ℍ → ℂ}
    {q : ℂ} (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam w q)))
    (hq : q ∈ Complex.slitPlane) (hq1 : ‖q‖ < 1) :
    q * deriv (_root_.UpperHalfPlane.cuspFunction w F) q =
      (w : ℂ) * Derivative.normalizedDerivOfComplex F
        (_root_.UpperHalfPlane.ofComplex (Function.Periodic.invQParam w q)) := by
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hq
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hw hq1 hq0
  rw [(hasDerivAt_cuspFunction w hw hF hq hq1).deriv,
    Derivative.normalizedDerivOfComplex,
    _root_.UpperHalfPlane.ofComplex_apply_of_im_pos him]
  field_simp [hq0, Complex.two_pi_I_ne_zero]

end TauCeti.UpperHalfPlane

end
