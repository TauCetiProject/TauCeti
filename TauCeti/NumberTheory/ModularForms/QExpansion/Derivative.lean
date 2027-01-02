/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.Analysis.Calculus.EulerDeriv.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Shift
public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# Normalized derivatives of raw cusp functions

At nonnegative cusp width, the Euler derivative agrees with the native normalized
upper-half-plane derivative multiplied by the width. The basic cusp-function API
remains independent of the normalized derivative and its modular-form notation.

`TauCeti.serreEuler h k r` is the first-order Serre operator in a cusp coordinate of real
width `h` and complex exponent shift `r`. `TauCeti.serreEuler_apply` gives its pointwise
formula, and `TauCeti.serreEuler_zero_apply` recovers the ordinary Euler derivative, divided
by the width, in the differential term at shift zero. At positive width `h`, the comparisons
`TauCeti.UpperHalfPlane.cuspFunction_serreDerivative` and
`TauCeti.serreEuler_eventuallyEq_cuspFunction_serreDerivative` identify `serreEuler h k 0`
with the native Serre step in the width-`h` cusp coordinate, pointwise and as a germ.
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


end TauCeti.UpperHalfPlane

namespace TauCeti

/-- The native normalized derivative of the complex-shift cusp pullback at `τ`, assuming
that `g` is differentiable at the cusp coordinate of `τ`. -/
theorem normalizedDerivOfComplex_complexShiftCuspPullback (h : ℝ) (r : ℂ) {g : ℂ → ℂ} (τ : ℍ)
    (hg : DifferentiableAt ℂ g (Function.Periodic.qParam h τ)) :
    Derivative.normalizedDerivOfComplex
        (fun τ : ℍ ↦ TauCeti.UpperHalfPlane.complexShiftCuspPullback h r g τ) τ =
      Function.Periodic.qParam h (r * τ) *
        TauCeti.shiftedEulerOp r g (Function.Periodic.qParam h τ) / (h : ℂ) := by
  have hcomp : ((fun τ : ℍ ↦ TauCeti.UpperHalfPlane.complexShiftCuspPullback h r g τ) ∘
      UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        TauCeti.UpperHalfPlane.complexShiftCuspPullback h r g :=
    (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex τ.im_pos).fun_comp _
  rw [Derivative.normalizedDerivOfComplex, hcomp.deriv_eq,
    (TauCeti.UpperHalfPlane.hasDerivAt_complexShiftCuspPullback h r hg).deriv]
  by_cases hh : (h : ℂ) = 0
  · simp only [hh, div_zero, mul_zero]
  · field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hh]

end TauCeti

/-! ## Serre derivatives in a cusp coordinate -/

open Complex Filter Function Real UpperHalfPlane Derivative
open scoped Topology Manifold

namespace TauCeti

/-- The Serre derivative in a cusp coordinate of width `h` with exponent shift `r`,
weight `k`, and Eisenstein-series factor `e`. -/
def serreEuler (h : ℝ) (k r : ℂ) (e y : ℂ → ℂ) (q : ℂ) : ℂ :=
  TauCeti.shiftedEulerOp r y q / (h : ℂ) - k / 12 * e q * y q

/-- Pointwise evaluation of the Serre derivative in a shifted cusp coordinate. -/
theorem serreEuler_apply (h : ℝ) (k r : ℂ) (e y : ℂ → ℂ) (q : ℂ) :
    serreEuler h k r e y q = TauCeti.shiftedEulerOp r y q / (h : ℂ) - k / 12 * e q * y q :=
  (rfl)

/-- If both `e` and `y` are meromorphic at a point, the shifted Serre expression is
meromorphic there. -/
theorem meromorphicAt_serreEuler (h : ℝ) (k r : ℂ) {e y : ℂ → ℂ}
    {x : ℂ} (he : MeromorphicAt e x) (hy : MeromorphicAt y x) :
    MeromorphicAt (serreEuler h k r e y) x := by
  rw [show serreEuler h k r e y = fun q ↦
    (q * deriv y q + r * y q) / (h : ℂ) - k / 12 * e q * y q from
      funext fun q ↦ by rw [serreEuler_apply, TauCeti.shiftedEulerOp_apply]]
  fun_prop

/-- The native Serre derivative, with the exponent shift removed, agrees with the cusp-coordinate
operator when `e` evaluates to the native `E₂` at the cusp coordinate of `τ` and `y` is
differentiable there. -/
theorem qParam_mul_serreDerivative_eq_serreEuler (h : ℝ) (k r : ℂ)
    {e y : ℂ → ℂ} (τ : ℍ)
    (hy : DifferentiableAt ℂ y (Function.Periodic.qParam h τ))
    (he : e (Function.Periodic.qParam h τ) = EisensteinSeries.E2 τ) :
    Function.Periodic.qParam h (-r * τ) *
        Derivative.serreDerivative k
          (fun τ : ℍ ↦ TauCeti.UpperHalfPlane.complexShiftCuspPullback h r y τ) τ =
      serreEuler h k r e y (Function.Periodic.qParam h τ) := by
  have hshift : Function.Periodic.qParam h (-r * τ) *
      Function.Periodic.qParam h (r * τ) = 1 := by
    rw [neg_mul]
    exact TauCeti.Periodic.qParam_neg_mul_self _
  rw [Derivative.serreDerivative_apply, normalizedDerivOfComplex_complexShiftCuspPullback h r τ hy,
    TauCeti.UpperHalfPlane.complexShiftCuspPullback_apply, serreEuler_apply, he]
  linear_combination
    (TauCeti.shiftedEulerOp r y (Function.Periodic.qParam h τ) / (h : ℂ) -
        k / 12 * EisensteinSeries.E2 τ * y (Function.Periodic.qParam h τ)) * hshift

/-- At shift zero the differential term is the ordinary Euler derivative divided by the
width. -/
theorem serreEuler_zero_apply (h : ℝ) (k : ℂ) (e y : ℂ → ℂ) (q : ℂ) :
    serreEuler h k 0 e y q = TauCeti.eulerDeriv y q / (h : ℂ) - k / 12 * e q * y q := by
  simp only [serreEuler_apply, TauCeti.shiftedEulerOp_apply, zero_mul, add_zero,
    TauCeti.eulerDeriv_apply, smul_eq_mul]

namespace UpperHalfPlane

/-- At positive width `h`, a native Serre derivative pulls back to `serreEuler h k 0` in the
width-`h` cusp coordinate, at a point of the slit unit disc where the logarithmic lift is a point
of differentiability for `F`. -/
theorem cuspFunction_serreDerivative {h : ℝ} (hh : 0 < h) (k : ℂ) {F : ℍ → ℂ} {q : ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (UpperHalfPlane.ofComplex (Function.Periodic.invQParam h q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    (UpperHalfPlane.cuspFunction h) (serreDerivative k F) q = serreEuler h k 0
      (UpperHalfPlane.cuspFunction h EisensteinSeries.E2) ((UpperHalfPlane.cuspFunction h) F) q :=
      by
  have hq0 : q ≠ 0 := slitPlane_ne_zero hq
  rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := h) hq0, serreEuler_zero_apply,
    TauCeti.UpperHalfPlane.eulerDeriv_cuspFunction hh.le (fun _ ↦ hF) hq hq1,
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := h) hq0,
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := h) hq0,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hh.ne')]
  simp only [serreDerivative, div_eq_mul_inv]

end UpperHalfPlane

/-- At positive width `h`, near a point of the slit unit disc, `serreEuler h k 0` applied to the
width-`h` cusp function of `F` agrees as a germ with the width-`h` cusp function of
`serreDerivative k F` if `F ∘ UpperHalfPlane.ofComplex` is analytic at the logarithmic lift. -/
theorem serreEuler_eventuallyEq_cuspFunction_serreDerivative {h : ℝ} (hh : 0 < h) (k : ℂ)
    {F : ℍ → ℂ} {q : ℂ}
    (hF : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (Function.Periodic.invQParam h q))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    serreEuler h k 0 (UpperHalfPlane.cuspFunction h EisensteinSeries.E2)
      ((UpperHalfPlane.cuspFunction h) F) =ᶠ[𝓝 q]
      (UpperHalfPlane.cuspFunction h) (serreDerivative k F) := by
  have hinv := TauCeti.Periodic.analyticAt_invQParam (h := h) hq
  filter_upwards [hinv.differentiableAt.continuousAt.tendsto.eventually
      hF.eventually_analyticAt, isOpen_slitPlane.mem_nhds hq,
    continuous_norm.continuousAt.eventually_lt continuousAt_const hq1]
    with z hFz hz hz1
  exact (TauCeti.UpperHalfPlane.cuspFunction_serreDerivative hh k
    ((TauCeti.UpperHalfPlane.mdifferentiableAt_ofComplex_invQParam_iff hh
      (slitPlane_ne_zero hz) (by simpa using hz1)).mpr hFz.differentiableAt)
    hz (by simpa using hz1)).symm

end TauCeti
