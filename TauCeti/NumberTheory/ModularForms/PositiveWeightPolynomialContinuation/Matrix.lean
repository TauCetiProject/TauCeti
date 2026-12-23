/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.NumberTheory.ModularForms.Basic
public import TauCeti.Algebra.Polynomial.Homogenize.Substitution

/-!
# The polynomial continuation representation

For `k : ℕ` and `γ = [[a, b], [c, d]] ∈ SL(2, ℤ)`, the continuation matrix of `γ` is the matrix,
in the ordered basis `1, X, …, X ^ k`, whose `i`-th row is the coefficient vector of
`(aX + b) ^ i (cX + d) ^ (k - i)`, the homogeneous substitution `Polynomial.homogSubst` of `X ^ i`
along `γ`. With this convention, for `τ` in the upper half-plane,
`(γ • τ) ^ i (cτ + d) ^ k = ∑ⱼ M(γ)ᵢⱼ τ ^ j`, matching Mathlib's left action on `ℍ`. The matrices
form the representation `Symᵏ` of `SL(2, ℤ)`, bundled through `MonoidHom.toHomUnits`.

## Main definitions

* `TauCeti.ModularForm.PositiveWeightPolynomialContinuation.continuationMatrix k γ`: the
  continuation matrix.
* `TauCeti.ModularForm.PositiveWeightPolynomialContinuation.continuationFunction h i`: the
  function `τ ↦ τ ^ i h(τ)`.
* `TauCeti.ModularForm.PositiveWeightPolynomialContinuation.continuationRepresentation k`: the
  representation `SL(2, ℤ) →* GL (Fin (k + 1)) ℂ`.

## Main results

* `coe_smul_pow_mul_denom_pow_eq_sum`: `(γ • τ) ^ i (cτ + d) ^ k = ∑ⱼ M(γ)ᵢⱼ τ ^ j`.
* `continuationMatrix_mul`, `continuationMatrix_one`: the matrices are multiplicative.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  **38** (2025), 627–702, doi:10.1090/jams/1053, arXiv:2109.09040, Remark 7.2.3.
* P. Stiller, *Special values of Dirichlet series, monodromy, and the periods of automorphic
  forms*, Mem. Amer. Math. Soc. **49** (1984), no. 299.
* D. Zagier, *Elliptic modular forms and their applications*, in *The 1-2-3 of modular forms*,
  Universitext, Springer, 2008, §5.4.
-/

open scoped MatrixGroups

noncomputable section

public section

open Complex Polynomial UpperHalfPlane

namespace TauCeti.ModularForm.PositiveWeightPolynomialContinuation

/-- The degree-`k` polynomial continuation matrix in the ordered basis `1, X, ..., X^k`: its
`i`-th row is the coefficient vector of the homogeneous substitution of `X ^ i` along `γ`. -/
def continuationMatrix (k : ℕ) (γ : SL(2, ℤ)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun i j : Fin (k + 1) ↦ ((X ^ (i : ℕ)).homogSubst k
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) γ : Matrix (Fin 2) (Fin 2) ℂ)).coeff j

/-- The continuation matrix as a matrix of coefficients of homogeneous substitutions. -/
theorem continuationMatrix_def (k : ℕ) (γ : SL(2, ℤ)) :
    continuationMatrix k γ = Matrix.of fun i j : Fin (k + 1) ↦ ((X ^ (i : ℕ)).homogSubst k
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) γ : Matrix (Fin 2) (Fin 2) ℂ)).coeff j :=
  (rfl)

/-- The `(i, j)` entry of the continuation matrix of `γ = [[a, b], [c, d]]` is the coefficient of
`X ^ j` in `(aX + b) ^ i (cX + d) ^ (k - i)`. -/
theorem continuationMatrix_apply (k : ℕ) (γ : SL(2, ℤ)) (i j : Fin (k + 1)) :
    continuationMatrix k γ i j = ((C (γ 0 0 : ℂ) * X + C (γ 0 1 : ℂ)) ^ (i : ℕ) *
        (C (γ 1 0 : ℂ) * X + C (γ 1 1 : ℂ)) ^ (k - (i : ℕ))).coeff j := by
  simp [continuationMatrix_def, homogSubst_X_pow (Fin.is_le i)]

/-- The component `τ ↦ τ ^ i h(τ)` attached to a function `h` on the upper half-plane. -/
def continuationFunction (h : ℍ → ℂ) (i : ℕ) : ℍ → ℂ := fun τ ↦ (τ : ℂ) ^ i * h τ

/-- The defining formula of `continuationFunction`. -/
@[simp]
theorem continuationFunction_apply (h : ℍ → ℂ) (i : ℕ) (τ : ℍ) :
    continuationFunction h i τ = (τ : ℂ) ^ i * h τ :=
  (rfl)

/-- For `γ = [[a, b], [c, d]]`, `(γ • τ) ^ i (cτ + d) ^ k = ∑ⱼ M(γ)ᵢⱼ τ ^ j`, where `M(γ)` is the
continuation matrix. -/
theorem coe_smul_pow_mul_denom_pow_eq_sum (k : ℕ) (γ : SL(2, ℤ)) (i : Fin (k + 1)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) ^ (i : ℕ) * denom γ τ ^ k =
      ∑ j : Fin (k + 1), continuationMatrix k γ i j * (τ : ℂ) ^ (j : ℕ) := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) γ : Matrix (Fin 2) (Fin 2) ℂ) with hM
  have hD := denom_ne_zero γ τ
  simp only [denom, Matrix.SpecialLinearGroup.coe_GL_coe_matrix] at hD ⊢
  have hxy : algebraMap ℂ ℂ (M 0 0) * (τ : ℂ) + algebraMap ℂ ℂ (M 0 1) =
      (algebraMap ℂ ℂ (M 1 0) * τ + algebraMap ℂ ℂ (M 1 1)) * ((γ • τ : ℍ) : ℂ) := by
    rw [coe_specialLinearGroup_apply]
    simp only [hM, Algebra.algebraMap_self, RingHom.id_apply,
      Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      eq_intCast, algebraMap_int_eq, ofReal_intCast] at hD ⊢
    rw [mul_div_cancel₀ _ (by simpa using hD)]
  have hev := aeval_homogSubst_of_eq_mul ((natDegree_X_pow_le (R := ℂ) _).trans (Fin.is_le i))
    M hxy (n := k)
  rw [aeval_def, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (natDegree_homogSubst_le _ _ _)),
    ← Fin.sum_univ_eq_sum_range] at hev
  simpa [hM, continuationMatrix_def, mul_comm] using hev.symm

/-- The continuation matrices are multiplicative. -/
theorem continuationMatrix_mul (k : ℕ) (γ δ : SL(2, ℤ)) :
    continuationMatrix k (γ * δ) = continuationMatrix k γ * continuationMatrix k δ := by
  ext i j
  rw [continuationMatrix_def, Matrix.of_apply, map_mul, Matrix.SpecialLinearGroup.coe_mul,
    homogSubst_mul_matrix, homogSubst_eq_sum, finsetSum_coeff, Matrix.mul_apply,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [coeff_C_mul, ← homogSubst_X_pow (Fin.is_le l), continuationMatrix_def,
    continuationMatrix_def, Matrix.of_apply, Matrix.of_apply]

/-- The continuation matrix of the identity is the identity matrix. -/
@[simp]
theorem continuationMatrix_one (k : ℕ) :
    continuationMatrix k 1 = 1 := by
  ext i j
  rw [continuationMatrix_def, Matrix.of_apply, map_one, Matrix.SpecialLinearGroup.coe_one,
    homogSubst_one _ ((natDegree_X_pow_le _).trans (Fin.is_le i)), coeff_X_pow, Matrix.one_apply]
  simp [Fin.ext_iff, eq_comm]

/-- The degree-`k` polynomial continuation as a matrix-valued monoid homomorphism. -/
def continuationMonoidHom (k : ℕ) :
    SL(2, ℤ) →* Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ where
  toFun := continuationMatrix k
  map_one' := continuationMatrix_one k
  map_mul' := continuationMatrix_mul k

/-- The underlying function of the bundled continuation is the continuation matrix. -/
@[simp]
theorem continuationMonoidHom_apply (k : ℕ) (γ : SL(2, ℤ)) :
    continuationMonoidHom k γ = continuationMatrix k γ :=
  (rfl)

/-- The degree-`k` polynomial continuation is a group representation. -/
def continuationRepresentation (k : ℕ) : SL(2, ℤ) →* GL (Fin (k + 1)) ℂ :=
  (continuationMonoidHom k).toHomUnits

/-- The matrix underlying the continuation representation is the continuation matrix. -/
@[simp]
theorem continuationRepresentation_apply (k : ℕ) (γ : SL(2, ℤ)) :
    (continuationRepresentation k γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) =
      continuationMatrix k γ :=
  (rfl)

/-- The inverse of the continuation matrix of `γ` is the continuation matrix of `γ⁻¹`. This is
not a `simp` lemma: `simp` already rewrites its left-hand side by `map_inv` and
`continuationRepresentation_apply`. -/
theorem continuationRepresentation_inv_apply (k : ℕ) (γ : SL(2, ℤ)) :
    (((continuationRepresentation k γ)⁻¹ : GL (Fin (k + 1)) ℂ) :
      Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) = continuationMatrix k γ⁻¹ := by
  rw [← map_inv, continuationRepresentation_apply]

end TauCeti.ModularForm.PositiveWeightPolynomialContinuation
