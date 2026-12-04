/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Orthogonal.Basis
import TauCeti.FieldTheory.Finite.InvolutionNorm
import TauCeti.FieldTheory.Galois.Basic

/-!
# Hermitian spaces over finite fields

For a quadratic extension of finite fields `E/F` with its nontrivial automorphism `σ`, every
element fixed by `σ` is a norm `σ z * z` (`TauCeti.FiniteField.exists_apply_mul_self_eq`, as `σ` is
an involution by `Algebra.IsQuadraticExtension.algEquiv_mul_self`). Over a field whose involution is
not the identity, this makes every finite-dimensional hermitian space have an orthonormal basis
(`TauCeti.SignedHermitianSpace.exists_basis_form_eq_ite`). So over `𝔽_{q²}/𝔽_q` every
hermitian space of dimension `n` is isometric to the standard one `∑ σ (xᵢ) yᵢ`.

## Main statements

* `TauCeti.SignedHermitianSpace.exists_basis_form_eq_ite_of_finite`: over a quadratic extension
  of finite fields, every finite-dimensional hermitian space has an orthonormal basis.
* `TauCeti.SignedHermitianSpace.equivalent_standard_of_finite`: over a quadratic extension of
  finite fields, every finite-dimensional hermitian space is isometric to the standard one.
-/

public section

open Module

namespace TauCeti.SignedHermitianSpace

variable {F E V : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
  [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] (H : SignedHermitianSpace E V (σ : E →+* E) 1)

/-- **Hermitian spaces over finite fields have orthonormal bases.** For a quadratic extension of
finite fields `E/F` with its nontrivial automorphism `σ`, every finite-dimensional hermitian space
has an orthonormal basis. -/
theorem exists_basis_form_eq_ite_of_finite (hσ : σ ≠ 1) :
    ∃ b : Basis (Fin (finrank E V)) E V,
      ∀ i j, H.form (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨z, hz⟩ : ∃ z, σ z ≠ z := by
    by_contra! h
    exact hσ (AlgEquiv.ext h)
  have hσσ (w : E) : σ (σ w) = w := by
    rw [← AlgEquiv.mul_apply, Algebra.IsQuadraticExtension.algEquiv_mul_self, AlgEquiv.one_apply]
  exact H.exists_basis_form_eq_ite ⟨z, hz⟩ fun a ha ↦
    FiniteField.exists_apply_mul_self_eq (τ := (σ : E →+* E)) hσσ hz ha

/-- **Classification of hermitian spaces over finite fields.** For a quadratic extension of finite
fields `E/F` with its nontrivial automorphism `σ`, every finite-dimensional hermitian space is
isometric to the standard space `∑ σ (xᵢ) yᵢ` of the same dimension. -/
theorem equivalent_standard_of_finite [RingHomInvPair (σ : E →+* E) (σ : E →+* E)]
    (hσ : σ ≠ 1) : Equivalent H (standard (σ : E →+* E) (Fin (finrank E V))) := by
  obtain ⟨b, hb⟩ := H.exists_basis_form_eq_ite_of_finite hσ
  exact (H.isometryEquivStandard b hb).equivalent

end TauCeti.SignedHermitianSpace
