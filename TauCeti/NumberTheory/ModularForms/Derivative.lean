/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.Analysis.Complex.UpperHalfPlane.CuspCoordinate

/-!
# The normalized derivative in a cusp coordinate

At any positive width, the Euler derivative of the canonical cusp function is the width
times the normalized complex derivative. Width one is obtained by specialization.
-/

public section
noncomputable section
open UpperHalfPlane ModularForm Derivative
open scoped Manifold
namespace TauCeti.UpperHalfPlane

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
