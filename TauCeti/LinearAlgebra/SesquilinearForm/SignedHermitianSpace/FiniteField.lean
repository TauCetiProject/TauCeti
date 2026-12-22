/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Orthogonal.Basis
import TauCeti.FieldTheory.Finite.InvolutionNorm

/-!
# Hermitian spaces over finite fields

Let `σ` be an involution of a finite field `E` that is not the identity. Every element fixed by
`σ` is a norm `σ z * z` (`TauCeti.FiniteField.exists_apply_mul_self_eq`), so every
finite-dimensional hermitian space has an orthonormal basis
(`TauCeti.SignedHermitianSpace.exists_basis_form_eq_ite`) and is isometric to the standard one
`∑ σ (xᵢ) yᵢ`. For a quadratic extension of finite fields `𝔽_{q²}/𝔽_q`, the nontrivial
automorphism is such an involution: the instance `Algebra.IsQuadraticExtension.ringHomInvPair`
supplies `RingHomInvPair σ σ`.

## Main statements

* `TauCeti.SignedHermitianSpace.exists_basis_form_eq_ite_of_finite`: over a finite field with a
  nontrivial involution, every finite-dimensional hermitian space has an orthonormal basis.
* `TauCeti.SignedHermitianSpace.equivalent_standard_of_finite`: over a finite field with a
  nontrivial involution, every finite-dimensional hermitian space is isometric to the standard one.
-/

public section

open Module

namespace TauCeti.SignedHermitianSpace

variable {E V : Type*} [Field E] [Finite E] {σ : E →+* E} [RingHomInvPair σ σ] [AddCommGroup V]
  [Module E V] [FiniteDimensional E V] (H : SignedHermitianSpace E V σ 1)

/-- **Hermitian spaces over finite fields have orthonormal bases.** For an involution `σ` of a
finite field `E` that is not the identity, every finite-dimensional hermitian space has an
orthonormal basis. -/
theorem exists_basis_form_eq_ite_of_finite (hσ : ∃ z, σ z ≠ z) :
    ∃ b : Basis (Fin (finrank E V)) E V,
      ∀ i j, H.form (b i) (b j) = if i = j then 1 else 0 :=
  have ⟨_, hz⟩ := hσ
  H.exists_basis_form_eq_ite hσ fun _ ha ↦
    FiniteField.exists_apply_mul_self_eq (fun _ ↦ RingHomInvPair.comp_apply_eq₂) hz ha

/-- **Classification of hermitian spaces over finite fields.** For an involution `σ` of a finite
field `E` that is not the identity, every finite-dimensional hermitian space is isometric to the
standard space `∑ σ (xᵢ) yᵢ` of the same dimension. -/
theorem equivalent_standard_of_finite (hσ : ∃ z, σ z ≠ z) :
    Equivalent H (standard σ (Fin (finrank E V))) := by
  obtain ⟨b, hb⟩ := H.exists_basis_form_eq_ite_of_finite hσ
  exact (H.isometryEquivStandard b hb).equivalent

end TauCeti.SignedHermitianSpace
