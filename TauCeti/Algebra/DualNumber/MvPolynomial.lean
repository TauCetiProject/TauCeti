/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import TauCeti.Algebra.DualNumber.Map

/-!
# Dual-number points of polynomial algebras

An `R`-algebra map `MvPolynomial σ R → A[ε]` is determined by the values `X_i ↦ a_i + b_i ε`,
that is, by the pair of families `a, b : σ → A`, which is an `R`-algebra map
`MvPolynomial (σ ⊕ σ) R → A`. This is the algebraic content of the statement that the tangent
bundle of affine space `𝔸^σ` is `𝔸^(σ ⊕ σ)`.

## Main declarations

* `MvPolynomial.dualNumberAlgHomEquiv`: `(MvPolynomial σ R →ₐ[R] A[ε]) ≃
  (MvPolynomial (σ ⊕ σ) R →ₐ[R] A)`, natural in `A` (`dualNumberAlgHomEquiv_dualNumberMap`), with
  the first projection corresponding to renaming along `Sum.inl`
  (`fstHom_comp_dualNumberAlgHomEquiv_symm`).
-/

public section

open TrivSqZeroExt

namespace MvPolynomial

variable {R σ : Type*} [CommSemiring R]
variable {A B : Type*} [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]

/-- An algebra map `X_i ↦ a_i + b_i ε` from `MvPolynomial σ R` to `A[ε]` is the algebra map
`(a, b)` from `MvPolynomial (σ ⊕ σ) R` to `A`. -/
noncomputable def dualNumberAlgHomEquiv :
    (MvPolynomial σ R →ₐ[R] DualNumber A) ≃ (MvPolynomial (σ ⊕ σ) R →ₐ[R] A) where
  toFun ψ := aeval (Sum.elim (fun i ↦ fst (ψ (X i))) fun i ↦ snd (ψ (X i)))
  invFun ψ := aeval fun i ↦ inl (ψ (X (Sum.inl i))) + inr (ψ (X (Sum.inr i)))
  left_inv ψ := algHom_ext fun i ↦ by refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  right_inv ψ := algHom_ext fun i ↦ by cases i <;> simp

@[simp]
lemma dualNumberAlgHomEquiv_apply_X_inl (ψ : MvPolynomial σ R →ₐ[R] DualNumber A) (i : σ) :
    dualNumberAlgHomEquiv ψ (X (Sum.inl i)) = fst (ψ (X i)) := by
  simp [dualNumberAlgHomEquiv]

@[simp]
lemma dualNumberAlgHomEquiv_apply_X_inr (ψ : MvPolynomial σ R →ₐ[R] DualNumber A) (i : σ) :
    dualNumberAlgHomEquiv ψ (X (Sum.inr i)) = snd (ψ (X i)) := by
  simp [dualNumberAlgHomEquiv]

@[simp]
lemma dualNumberAlgHomEquiv_symm_apply_X (ψ : MvPolynomial (σ ⊕ σ) R →ₐ[R] A) (i : σ) :
    dualNumberAlgHomEquiv.symm ψ (X i) = inl (ψ (X (Sum.inl i))) + inr (ψ (X (Sum.inr i))) := by
  simp [dualNumberAlgHomEquiv]

/-- `dualNumberAlgHomEquiv` is natural in the coefficient algebra. -/
lemma dualNumberAlgHomEquiv_dualNumberMap (f : A →ₐ[R] B)
    (ψ : MvPolynomial σ R →ₐ[R] DualNumber A) :
    dualNumberAlgHomEquiv (f.dualNumberMap.comp ψ) = f.comp (dualNumberAlgHomEquiv ψ) :=
  algHom_ext fun i ↦ by
    cases i <;> simp [AlgHom.dualNumberMap_fst, AlgHom.dualNumberMap_snd]

/-- The first projection of the inverse of `dualNumberAlgHomEquiv` is renaming along
`Sum.inl`. -/
lemma fstHom_comp_dualNumberAlgHomEquiv_symm (ψ : MvPolynomial (σ ⊕ σ) R →ₐ[R] A) :
    (fstHom R A A).comp (dualNumberAlgHomEquiv.symm ψ) = ψ.comp (rename Sum.inl) :=
  algHom_ext fun i ↦ by simp

end MvPolynomial
