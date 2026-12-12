/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Conjugating the generic matrix in polynomials

Polynomials in the entries of a square matrix are `MvPolynomial (n × n) R`, the variable
`X (i, j)` standing for the entry `(i, j)` of the generic matrix `X`. An invertible matrix `g`
acts on them by conjugating the generic matrix: `Matrix.GeneralLinearGroup.conjSubst g` sends `ψ`
to the polynomial `X ↦ ψ (g⁻¹ * X * g)`. This is the linear substitution whose coefficient
matrix has the entry `g⁻¹ i s * g t j` at `((i, j), (s, t))`, and it is a left action of `GL n R`.
Transposing the matrix entries turns the transposed substitution into conjugation by `g⁻¹`.

## Main definitions

* `Matrix.GeneralLinearGroup.conjSubst`: the substitution `X ↦ g⁻¹ * X * g`.

## Main results

* `Matrix.GeneralLinearGroup.aeval_conjSubst`: evaluating `conjSubst g ψ` at a matrix `Z` over an
  `R`-algebra evaluates `ψ` at `g⁻¹ * Z * g`.
* `Matrix.GeneralLinearGroup.conjSubst_one`, `Matrix.GeneralLinearGroup.conjSubst_mul`: the
  substitution is a left action, because its coefficient matrices multiply in the opposite order
  (`Matrix.GeneralLinearGroup.conjSubstMatrix_mul`) and linear substitution is a right action.
* `Matrix.GeneralLinearGroup.linearSubst_conjSubstMatrix_transpose_rename_swap`: the transposed
  substitution, read through the transposition of the matrix entries, is `conjSubst g⁻¹`.

The substitution is `New.Average.conjSubst` in
`grh/src/New/UpperBound/ElementaryDivisors/InvariantAverage.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh)
(Apache 2.0, Copyright 2026 Anthropic, PBC), with the inverse there taken through `ι`.
-/

public section

open MvPolynomial

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]

/-- The coefficient matrix of `conjSubst g`: its entry at `((i, j), (s, t))` is
`g⁻¹ i s * g t j`, the coefficient of `X (s, t)` in the entry `(i, j)` of `g⁻¹ * X * g`. -/
def conjSubstMatrix (g : GL n R) : Matrix (n × n) (n × n) R :=
  Matrix.of fun ij st ↦ (↑g⁻¹ : Matrix n n R) ij.1 st.1 * (g : Matrix n n R) st.2 ij.2

@[simp]
theorem conjSubstMatrix_apply (g : GL n R) (ij st : n × n) :
    conjSubstMatrix g ij st = (↑g⁻¹ : Matrix n n R) ij.1 st.1 * (g : Matrix n n R) st.2 ij.2 :=
  (rfl)

/-- Conjugation of the generic square matrix: the algebra map sending a polynomial `ψ` in the
entries of `X` to the polynomial `X ↦ ψ (g⁻¹ * X * g)`. -/
noncomputable def conjSubst (g : GL n R) : MvPolynomial (n × n) R →ₐ[R] MvPolynomial (n × n) R :=
  linearSubst (conjSubstMatrix g)

theorem conjSubst_def (g : GL n R) : conjSubst g = linearSubst (conjSubstMatrix g) :=
  (rfl)

/-- Conjugation replaces the variable `X (i, j)` by the entry `(i, j)` of `g⁻¹ * X * g`. -/
@[simp]
theorem conjSubst_X (g : GL n R) (ij : n × n) :
    conjSubst g (X ij) =
      ∑ st : n × n, C ((↑g⁻¹ : Matrix n n R) ij.1 st.1 * (g : Matrix n n R) st.2 ij.2) * X st := by
  simp [conjSubst]

/-- Evaluating the conjugate of `ψ` at a matrix `Z` over an `R`-algebra `S` evaluates `ψ` at
`g⁻¹ * Z * g`, with `g` and `g⁻¹` mapped into `S`. -/
theorem aeval_conjSubst {S : Type*} [CommSemiring S] [Algebra R S] (g : GL n R)
    (Z : Matrix n n S) (ψ : MvPolynomial (n × n) R) :
    aeval (fun ij ↦ Z ij.1 ij.2) (conjSubst g ψ) =
      aeval (fun ij ↦ ((↑g⁻¹ : Matrix n n R).map (algebraMap R S) * Z *
        (g : Matrix n n R).map (algebraMap R S)) ij.1 ij.2) ψ := by
  rw [conjSubst, aeval_linearSubst]
  refine congrArg (aeval · ψ) (funext fun ij ↦ ?_)
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.map_apply, conjSubstMatrix_apply, map_mul]
    ring

/-- The coefficient matrix of conjugation by the identity is the identity. -/
@[simp]
theorem conjSubstMatrix_one : conjSubstMatrix (1 : GL n R) = 1 := by
  ext ⟨i, j⟩ ⟨s, t⟩
  simp only [conjSubstMatrix_apply, inv_one, Units.val_one, Matrix.one_apply, Prod.mk.injEq]
  by_cases h₁ : i = s <;> by_cases h₂ : t = j <;> simp [h₁, h₂, @eq_comm _ j t]

/-- The coefficient matrices of conjugation multiply in the opposite order. -/
theorem conjSubstMatrix_mul (g h : GL n R) :
    conjSubstMatrix (h * g) = conjSubstMatrix g * conjSubstMatrix h := by
  ext ij st
  rw [conjSubstMatrix_apply, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, Matrix.mul_apply,
    Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [conjSubstMatrix_apply]
    ring

/-- Conjugation by the identity matrix is the identity. -/
@[simp]
theorem conjSubst_one : conjSubst (1 : GL n R) = AlgHom.id R (MvPolynomial (n × n) R) := by
  rw [conjSubst, conjSubstMatrix_one, linearSubst_one]

/-- Conjugation is a left action: conjugating by `g` and then by `h` is conjugating by `h * g`. -/
theorem conjSubst_mul (g h : GL n R) :
    conjSubst (h * g) = (conjSubst h).comp (conjSubst g) := by
  rw [conjSubst, conjSubstMatrix_mul, linearSubst_mul, conjSubst, conjSubst]

/-- The substitution by the transpose of the coefficient matrix of `conjSubst g`, read through the
transposition of the matrix entries, is conjugation by `g⁻¹`. -/
theorem linearSubst_conjSubstMatrix_transpose_rename_swap (g : GL n R)
    (φ : MvPolynomial (n × n) R) :
    linearSubst (conjSubstMatrix g)ᵀ (rename Prod.swap φ) = rename Prod.swap (conjSubst g⁻¹ φ) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun ij ↦ ?_
  simp only [AlgHom.comp_apply, rename_X, linearSubst_X, conjSubst_X, map_sum, map_mul, rename_C,
    transpose_apply, conjSubstMatrix_apply, inv_inv]
  refine Fintype.sum_equiv (Equiv.prodComm n n) _ _ fun st ↦ ?_
  simp [mul_comm]

end Matrix.GeneralLinearGroup
