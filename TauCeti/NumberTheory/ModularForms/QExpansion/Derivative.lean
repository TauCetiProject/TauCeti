/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# Normalized derivatives of raw cusp functions

At nonnegative cusp width, the Euler derivative agrees with the native normalized
upper-half-plane derivative multiplied by the width. The basic cusp-function API
remains independent of the normalized derivative and its modular-form notation.
-/

public noncomputable section

open UpperHalfPlane
open scoped Manifold Topology

namespace TauCeti.UpperHalfPlane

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
