/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.Analysis.Calculus.EulerDeriv.Basic
public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# Normalized derivatives of raw cusp functions

At nonnegative cusp width, the Euler derivative agrees with the native normalized
upper-half-plane derivative multiplied by the width. The basic cusp-function API
remains independent of the normalized derivative and its modular-form notation.

The first-order Serre cusp formulas `TauCeti.serreEuler`, `TauCeti.serreEuler_apply`,
`TauCeti.UpperHalfPlane.cuspFunction_serreDerivative`, and
`TauCeti.serreEuler_eventuallyEq_cuspFunction_serreDerivative` express the native
Serre step and its analytic germ in this same cusp coordinate.
-/

public noncomputable section

open UpperHalfPlane
open scoped Manifold Topology

namespace TauCeti.UpperHalfPlane

open _root_.Complex Filter Function Real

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


open Derivative in
/-- At nonnegative width, iterating the Euler derivative of a raw cusp pullback agrees with
pulling back the iterated normalized derivative, multiplied by the width to that order.
The identity holds for every function on the slit unit disc, including order zero and width
zero. No regularity of the function is required. -/
theorem eulerDeriv_iterate_cuspFunction {h : ℝ} (hh : 0 ≤ h) {F : ℍ → ℂ}
    (t : ℕ) {q : ℂ} (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    TauCeti.eulerDeriv^[t] (UpperHalfPlane.cuspFunction h F) q =
      (h : ℂ) ^ t * UpperHalfPlane.cuspFunction h (D^[t] F) q := by
  induction t generalizing q with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : TauCeti.eulerDeriv^[t] (UpperHalfPlane.cuspFunction h F) =ᶠ[𝓝 q]
        (h : ℂ)^t • UpperHalfPlane.cuspFunction h (D^[t] F) := by
      filter_upwards [isOpen_slitPlane.mem_nhds hq,
        Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq1)] with z hz hz1
      simpa only [Pi.smul_apply, smul_eq_mul] using ih hz (mem_ball_zero_iff.mp hz1)
    have hstep : TauCeti.eulerDeriv (UpperHalfPlane.cuspFunction h (D^[t] F)) q =
        (h : ℂ) * D (D^[t] F) (ofComplex (Periodic.invQParam h q)) := by
      by_cases hD : 0 < h → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) (D^[t] F)
          (ofComplex (Periodic.invQParam h q))
      · exact eulerDeriv_cuspFunction hh hD hq hq1
      · obtain ⟨hp, hn⟩ := not_imp.mp hD
        have hnc : ¬DifferentiableAt ℂ (cuspFunction h (D^[t] F)) q := by
          intro hc
          apply hn
          apply (mdifferentiableAt_ofComplex_invQParam_iff hp (slitPlane_ne_zero hq) hq1).mpr
          have hc' : DifferentiableAt ℂ (cuspFunction h (D^[t] F))
              (Periodic.qParam h (Periodic.invQParam h q)) := by
            simpa only [Periodic.qParam_right_inv hp.ne' (slitPlane_ne_zero hq)] using hc
          have hcomp := hc'.comp _
            (TauCeti.Periodic.hasDerivAt_qParam h (Periodic.invQParam h q)).differentiableAt
          apply hcomp.congr_of_eventuallyEq
          filter_upwards [TauCeti.Periodic.invQParam_qParam_eventuallyEq hp.ne' hq] with z hz
          simp only [Function.comp_apply, cuspFunction_of_ne_zero (Periodic.qParam_ne_zero z),
            hz, id_eq]
        have hnd := (mdifferentiableAt_ofComplex_invQParam_iff hp
          (slitPlane_ne_zero hq) hq1).not.mp hn
        have him := Periodic.im_invQParam_pos_of_norm_lt_one hp hq1 (slitPlane_ne_zero hq)
        simp only [TauCeti.eulerDeriv_apply, smul_eq_mul, Derivative.normalizedDerivOfComplex,
          ofComplex_apply_of_im_pos him, deriv_zero_of_not_differentiableAt hnd,
          deriv_zero_of_not_differentiableAt hnc, mul_zero]
    rw [heq.eulerDeriv_eq, TauCeti.eulerDeriv_const_smul, Pi.smul_apply, smul_eq_mul, hstep,
      cuspFunction_of_ne_zero (slitPlane_ne_zero hq), pow_succ, mul_assoc]


end TauCeti.UpperHalfPlane

/-! ## Serre derivatives in a cusp coordinate -/

open _root_.Complex Filter Function Real UpperHalfPlane Derivative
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
