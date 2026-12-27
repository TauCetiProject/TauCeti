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
of its degree whose determinant is `det P`, once `det P` is coprime to `det M`. The case of linear
divisors `P₁ = z I - S` and `P₂ = z I - T` is `Matrix.eq_of_mul_charmatrix_eq_of_isCoprime`, which
is derived from it.

## Implementation notes

The proof clears denominators with adjugates. From `M₁ * P₁ = M₂ * P₂` one gets
`det M₁ • (P₁ * adj P₂) = det P₂ • (adj M₁ * M₂)`, so coprimality makes `det P₂` divide every entry
of `P₁ * adj P₂`. Hence `P₁ = W * P₂` for a polynomial matrix `W`, which is then monic of
degree `0`, so `W = 1`.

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
      rw [hcoeff, coeff_eq_zero_of_natDegree_lt hk, Matrix.zero_apply]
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
  have hcancel {A B : Matrix n n R[X]} (hAB : p • A = p • B) : A = B :=
    hp.isRegular.left.matrix hAB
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
  -- The cofactor `W` of the monic polynomials of equal degree is monic of degree `0`, so `W = 1`.
  have hW1 : of W = 1 := by
    have hmul : matPolyEquiv P₁ = matPolyEquiv (of W) * matPolyEquiv P₂ := by
      rw [hPW, map_mul]
    have hWm : (matPolyEquiv (of W)).Monic := hP₂.of_mul_monic_right (hmul ▸ hP₁)
    have hd := hWm.natDegree_mul hP₂
    rw [← hmul, hdeg] at hd
    apply matPolyEquiv.injective
    rw [map_one]
    exact hWm.natDegree_eq_zero.mp (by omega)
  have hP : P₁ = P₂ := by rw [hPW, hW1, one_mul]
  refine ⟨hP, hcancel ?_⟩
  rw [hP] at h
  calc p • M₁ = M₁ * (P₂ * P₂.adjugate) := by rw [mul_adjugate, Matrix.mul_smul, mul_one]
    _ = p • M₂ := by rw [← mul_assoc, h, mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one]

end Matrix
