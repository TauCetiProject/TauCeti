/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# Serre derivatives of constants and inverses

The weight-zero derivative annihilates the constant one. A nowhere-vanishing holomorphic
Serre-flat function has a Serre-flat inverse at the opposite weight.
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

/-- The Serre derivative at weight zero annihilates one. The existing simp rule
`serreDerivative_eq` and `normalizedDerivOfComplex_one` simplify this identity without a
redundant non-normal-form simp lemma. -/
theorem serreDerivative_one : serreDerivative 0 (1 : ℍ → ℂ) = 0 := by
  ext τ
  simp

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

end
