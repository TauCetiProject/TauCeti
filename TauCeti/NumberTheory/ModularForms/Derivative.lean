/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.Analysis.Complex.UpperHalfPlane.CuspCoordinate

/-!
# Auxiliary derivative identities for modular forms

The weight-zero derivative annihilates the constant one. A nowhere-vanishing holomorphic
Serre-flat function has a Serre-flat inverse at the opposite weight. Along the canonical
width-one logarithmic cusp coordinate, the Euler derivative is the normalized complex
derivative.

## Main declarations

* `TauCeti.SerreDerivative.serreDerivative_one`: the weight-zero derivative of one vanishes.
* `TauCeti.SerreDerivative.serreDerivative_inv_zero`: inversion negates the weight of a
  nowhere-vanishing Serre-flat function.
* `TauCeti.UpperHalfPlane.euler_rawCuspPullback`: the width-one Euler/normalized-derivative
  identity.
-/

public section
noncomputable section
open UpperHalfPlane ModularForm Derivative
open scoped Manifold
namespace TauCeti.SerreDerivative

/-- The constant-one identity in the normal form of `serreDerivative_eq`. -/
@[simp] theorem normalizedDerivOfComplex_one : normalizedDerivOfComplex (1 : ℍ → ℂ) = 0 := by
  -- The function-space constant is the scalar constant used by the derivative interface.
  change normalizedDerivOfComplex (fun _ => (1 : ℂ)) = 0
  exact normalizedDerivOfComplex_const 1

/-- The Serre derivative at weight zero annihilates the constant one. -/
theorem serreDerivative_one : serreDerivative 0 (1 : ℍ → ℂ) = 0 := by
  ext τ
  simp

/-- A nonvanishing holomorphic Serre-flat function has a Serre-flat inverse at opposite weight. -/
theorem serreDerivative_inv_zero (w : ℂ) {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) F) (hnz : ∀ τ, F τ ≠ 0)
    (hserre : serreDerivative w F = 0) :
    serreDerivative (-w) F⁻¹ = 0 := by
  have hinv := hF.inv hnz
  have hprod := serreDerivative_mul w (-w) hF hinv
  rw [add_neg_cancel, hserre, zero_mul] at hprod
  have hone : F * F⁻¹ = (1 : ℍ → ℂ) := by
    ext τ
    simp [hnz τ]
  rw [hone, serreDerivative_one, zero_add] at hprod
  ext τ
  have hτ := congrFun hprod τ
  exact (mul_eq_zero.mp hτ.symm).resolve_left (hnz τ)


end TauCeti.SerreDerivative

namespace TauCeti.UpperHalfPlane

/-- The Euler derivative in the width-one cusp coordinate is the normalized complex derivative. -/
theorem euler_rawCuspPullback {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) F) {q : ℂ}
    (hq : q ∈ Complex.slitPlane) (hq1 : ‖q‖ < 1) :
    q * deriv (rawCuspPullback F) q =
      Derivative.normalizedDerivOfComplex F
        (invQParamUpperHalfPlaneOfNormLtOne 1 zero_lt_one q hq1
          (Complex.slitPlane_ne_zero hq)) := by
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hq
  rw [(hasDerivAt_rawCuspPullback hF hq hq1).deriv, Derivative.normalizedDerivOfComplex]
  have hpoint : ((invQParamUpperHalfPlaneOfNormLtOne 1 zero_lt_one q hq1 hq0 : ℍ) : ℂ) =
      Function.Periodic.invQParam 1 q :=
    coe_invQParamUpperHalfPlaneOfNormLtOne 1 zero_lt_one q hq1 hq0
  rw [hpoint]
  field_simp [hq0, Complex.two_pi_I_ne_zero]

end TauCeti.UpperHalfPlane

end
