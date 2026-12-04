/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Orthogonal.Basis
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The nontrivial involution is needed for orthogonal bases

`TauCeti.SignedHermitianSpace.exists_isOrthoᵢ_basis` gives every finite-dimensional signed
hermitian space over a field an orthogonal basis, assuming the involution `σ` is not the identity.
This file checks that the assumption cannot be dropped: for the trivial involution on `ℚ` and sign
`-1`, the alternating form `x₀ y₁ - x₁ y₀` on `ℚ²` is a signed hermitian space (a nondegenerate
skew-symmetric form), every vector is isotropic, and it has no orthogonal basis at all, since an
orthogonal basis of an alternating form makes the form vanish.
-/

public section

open Module TauCeti

namespace TauCeti.TrivialInvolutionExamples

/-- The alternating form `x₀ y₁ - x₁ y₀` on `ℚ²`. -/
noncomputable abbrev altForm : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  Matrix.toLinearMap₂' ℚ !![0, 1; -1, 0]

theorem altForm_apply (x y : Fin 2 → ℚ) : altForm x y = x 0 * y 1 - x 1 * y 0 := by
  simp [Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The alternating plane over `ℚ`, as a signed hermitian space for the trivial involution and
sign `-1`. -/
noncomputable def altPlane : SignedHermitianSpace ℚ (Fin 2 → ℚ) (RingHom.id ℚ) (-1) where
  form := altForm
  form_swap v w := by
    simp only [altForm_apply, RingHom.id_apply, Units.neg_smul, one_smul]
    ring
  separatingLeft x hx := by
    have h₀ := hx (Pi.single 0 1)
    have h₁ := hx (Pi.single 1 1)
    simp only [altForm_apply, Pi.single_apply] at h₀ h₁
    norm_num at h₀ h₁
    funext i
    fin_cases i
    · simpa using h₁
    · simpa using h₀

theorem altPlane_form_apply (x y : Fin 2 → ℚ) : altPlane.form x y = x 0 * y 1 - x 1 * y 0 :=
  altForm_apply x y

/-- Every vector of the alternating plane is isotropic. -/
theorem altPlane_form_self (x : Fin 2 → ℚ) : altPlane.form x x = 0 := by
  rw [altPlane_form_apply]
  ring

/-- **The alternating plane has no orthogonal basis.** So the hypothesis that the involution is
nontrivial cannot be dropped from `TauCeti.SignedHermitianSpace.exists_isOrthoᵢ_basis`. -/
theorem not_exists_isOrthoᵢ_basis :
    ¬ ∃ b : Basis (Fin 2) ℚ (Fin 2 → ℚ), altPlane.form.IsOrthoᵢ b := by
  rintro ⟨b, hb⟩
  have hzero : altPlane.form = 0 := by
    refine LinearMap.ext_basis b b fun i j ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simpa using altPlane_form_self (b i)
    · simpa using hb hij
  have h := altPlane_form_apply (Pi.single 0 1) (Pi.single 1 1)
  rw [hzero] at h
  simp at h

end TauCeti.TrivialInvolutionExamples
