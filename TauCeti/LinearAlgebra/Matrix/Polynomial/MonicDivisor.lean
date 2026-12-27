/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.MatrixPolynomialAlgebra
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic

/-!
# Monic right divisors of matrix polynomials

A square matrix polynomial `P : Matrix n n R[X]` over a commutative ring `R` is *monic* when
`matPolyEquiv P` is a monic polynomial over the matrix ring, that is
`P = X ^ m • 1 + (lower terms)`.
Its determinant is then a monic polynomial (`Matrix.monic_det_of_monic_matPolyEquiv`): the
coefficient of the determinant in degree `card n * m` is the determinant of the leading coefficient.

A monic right divisor is determined by the factorization once its determinant is coprime to that of
the cofactor. If `M₁ * P₁ = M₂ * P₂` with `P₁` and `P₂` monic of the same degree, and `det P₂` is
coprime to `det M₁`, then `P₁ = P₂` and `M₁ = M₂`
(`Matrix.eq_and_eq_of_mul_eq_mul_of_isCoprime`). This is the uniqueness of spectral divisors of
matrix polynomials: a monic right divisor `P` of `A = M * P` is the only monic right divisor of `A`
of its degree whose determinant is `det P`, once `det P` is coprime to `det M`. For linear divisors
`P₁ = z I - S` and `P₂ = z I - T` this is `Matrix.eq_of_mul_charmatrix_eq_of_isCoprime`.

## Implementation notes

The proof clears denominators with adjugates. From `M₁ * P₁ = M₂ * P₂` one gets
`det M₁ • (P₁ * adj P₂) = det P₂ • (adj M₁ * M₂)`, so coprimality makes `det P₂` divide every entry
of `P₁ * adj P₂`. Hence `P₁ = W * P₂` for a polynomial matrix `W`, and comparing degrees and leading
coefficients of the two monic polynomials forces `W = 1`.

## References

* I. Gohberg, P. Lancaster, and L. Rodman, *Matrix Polynomials*, Academic Press (1982), for monic
  and spectral divisors of matrix polynomials.
-/

public section

open Polynomial

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The determinant of a monic matrix polynomial is monic. -/
theorem monic_det_of_monic_matPolyEquiv {P : Matrix n n R[X]} (hP : (matPolyEquiv P).Monic) :
    P.det.Monic := by
  set m := (matPolyEquiv P).natDegree
  have hcoeff (k : ℕ) (i j : n) : (P i j).coeff k = (matPolyEquiv P).coeff k i j :=
    (matPolyEquiv_coeff_apply P k i j).symm
  have hle (i j : n) : (P i j).natDegree ≤ m :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [hcoeff, coeff_eq_zero_of_natDegree_lt hk]; rfl
  refine monic_of_natDegree_le_of_coeff_eq_one (∑ _ : n, m)
    (natDegree_det_le_of_natDegree_le P _ hle) ?_
  rw [coeff_det_sum_eq_of_natDegree_le P _ hle]
  have hlead : (of fun i j ↦ (P i j).coeff m) = 1 := by
    ext i j
    rw [of_apply, hcoeff, ← leadingCoeff, hP.leadingCoeff]
  rw [hlead, det_one]

/-- A monic right divisor of a matrix polynomial is unique once its determinant is coprime to the
determinant of the cofactor: if `M₁ * P₁ = M₂ * P₂`, where `P₁` and `P₂` are monic of the same
degree and `det P₂` is coprime to `det M₁`, then `P₁ = P₂` and `M₁ = M₂`. -/
theorem eq_and_eq_of_mul_eq_mul_of_isCoprime {M₁ M₂ P₁ P₂ : Matrix n n R[X]}
    (h : M₁ * P₁ = M₂ * P₂) (hP₁ : (matPolyEquiv P₁).Monic) (hP₂ : (matPolyEquiv P₂).Monic)
    (hdeg : (matPolyEquiv P₁).natDegree = (matPolyEquiv P₂).natDegree)
    (hcop : IsCoprime P₂.det M₁.det) : P₁ = P₂ ∧ M₁ = M₂ := by
  set p := P₂.det
  have hp : p.Monic := monic_det_of_monic_matPolyEquiv hP₂
  have hcancel {A B : Matrix n n R[X]} (hAB : p • A = p • B) : A = B := by
    exact Matrix.ext fun k l ↦ hp.isRegular.left (by simpa using congrFun (congrFun hAB k) l)
  -- Clearing denominators: `det M₁ • (P₁ * adj P₂) = det P₂ • (adj M₁ * M₂)`.
  have key : M₁.det • (P₁ * P₂.adjugate) = p • (M₁.adjugate * M₂) := by
    calc M₁.det • (P₁ * P₂.adjugate) = M₁.adjugate * (M₁ * P₁) * P₂.adjugate := by
          rw [← mul_assoc M₁.adjugate, adjugate_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul]
      _ = M₁.adjugate * M₂ * (P₂ * P₂.adjugate) := by rw [h, mul_assoc, mul_assoc, mul_assoc]
      _ = p • (M₁.adjugate * M₂) := by rw [mul_adjugate, Matrix.mul_smul, mul_one]
  -- Coprimality makes `det P₂` divide every entry of `P₁ * adj P₂`.
  have hdvd (k l : n) : p ∣ (P₁ * P₂.adjugate) k l :=
    hcop.dvd_of_dvd_mul_left ⟨(M₁.adjugate * M₂) k l, by
      simpa using congrFun (congrFun key k) l⟩
  choose W hW using hdvd
  have hPW : P₁ = of W * P₂ := hcancel <| by
    calc p • P₁ = P₁ * (P₂.adjugate * P₂) := by rw [adjugate_mul, Matrix.mul_smul, mul_one]
      _ = (P₁ * P₂.adjugate) * P₂ := by rw [mul_assoc]
      _ = p • (of W * P₂) := by
          rw [show P₁ * P₂.adjugate = p • of W by ext k l; simp [hW], Matrix.smul_mul]
  -- Comparing degrees and leading coefficients of the monic polynomials forces `W = 1`.
  have hW1 : of W = 1 := by
    apply matPolyEquiv.injective
    rw [map_one]
    rcases subsingleton_or_nontrivial (Matrix n n R) with _ | _
    · exact Subsingleton.elim _ _
    have hmul : matPolyEquiv P₁ = matPolyEquiv (of W) * matPolyEquiv P₂ := by
      rw [hPW, map_mul]
    have hW0 : matPolyEquiv (of W) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      exact hP₁.ne_zero hmul
    have hlc : (matPolyEquiv (of W)).leadingCoeff * (matPolyEquiv P₂).leadingCoeff ≠ 0 := by
      rwa [hP₂.leadingCoeff, mul_one, Ne, leadingCoeff_eq_zero]
    have hdeg0 : (matPolyEquiv (of W)).natDegree = 0 := by
      have := congrArg natDegree hmul
      rw [natDegree_mul' hlc, hdeg] at this
      omega
    have hlead : (matPolyEquiv (of W)).leadingCoeff = 1 := by
      rw [← hP₁.leadingCoeff, hmul, leadingCoeff_mul_monic hP₂]
    have hcoeff0 : (matPolyEquiv (of W)).coeff 0 = 1 := by rw [← hlead, leadingCoeff, hdeg0]
    rw [eq_C_of_natDegree_eq_zero hdeg0, hcoeff0, map_one]
  have hP : P₁ = P₂ := by rw [hPW, hW1, one_mul]
  refine ⟨hP, hcancel ?_⟩
  rw [hP] at h
  calc p • M₁ = M₁ * (P₂ * P₂.adjugate) := by rw [mul_adjugate, Matrix.mul_smul, mul_one]
    _ = p • M₂ := by rw [← mul_assoc, h, mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one]

end Matrix
