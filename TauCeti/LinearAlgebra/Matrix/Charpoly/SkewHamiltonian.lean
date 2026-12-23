/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Algebra.Polynomial.Monic
import TauCeti.LinearAlgebra.Matrix.Determinant.Skew

/-!
# Skew-Hamiltonian matrices have square characteristic polynomial

Let `Ω` be a skew-symmetric matrix with zero diagonal and unit determinant over a commutative ring
`R` without zero divisors (for instance a field, or `ℤ_ℓ`), and let `A` be a matrix such that `Aᵀ * Ω` is again skew-symmetric with zero diagonal (a *skew-Hamiltonian*
matrix, in the language of numerical linear algebra). Then the characteristic polynomial of `A`
is the square of a monic polynomial.

The matrix `(X - A)ᵀ Ω = X Ω - Aᵀ Ω` over `R[X]` is skew-symmetric with zero diagonal, and its
determinant is `charpoly A · det Ω`. The determinant of a skew-symmetric matrix with zero diagonal
over a commutative ring is a square (`Matrix.isSquare_det_of_transpose_eq_neg_of_diag_eq_zero`,
via the Pfaffian), so `charpoly A · det Ω = r ^ 2` in `R[X]` and `det Ω = e ^ 2` in `R` with
`e` a unit. Hence `charpoly A = (r e⁻¹) ^ 2`, and the square root can be normalised to be monic
(`Polynomial.Monic.exists_monic_eq_pow_of_eq_pow`).

The basis-free form, for endomorphisms of a symplectic space, is in
`TauCeti.LinearAlgebra.BilinearForm.SelfAdjoint.Charpoly`.

## Main results

* `Matrix.exists_monic_charpoly_eq_sq_of_transpose_eq_neg_of_diag_eq_zero`: if `Ω` is
  skew-symmetric with zero diagonal and unit determinant, and `Aᵀ * Ω` is skew-symmetric with zero
  diagonal, then `A.charpoly = Q ^ 2` for a monic `Q`.

## References

* H. Faßbender, D. S. Mackey, N. Mackey, H. Xu, *Hamiltonian square roots of skew-Hamiltonian
  matrices*, Linear Algebra Appl. **287** (1999), 125–159.
-/

public section

open Polynomial

namespace Matrix

variable {R ι : Type*} [CommRing R] [NoZeroDivisors R] [Fintype ι] [DecidableEq ι]

/-- **A skew-Hamiltonian matrix has square characteristic polynomial.** Over a commutative ring
without zero divisors, if `Ω` is a skew-symmetric matrix with zero diagonal and unit determinant,
and `Aᵀ * Ω` is skew-symmetric with zero diagonal, then the characteristic polynomial of `A` is the
square of a monic polynomial. -/
theorem exists_monic_charpoly_eq_sq_of_transpose_eq_neg_of_diag_eq_zero {Ω A : Matrix ι ι R}
    (hΩ : Ωᵀ = -Ω) (hΩd : ∀ i, Ω i i = 0) (hdet : IsUnit Ω.det)
    (hA : (Aᵀ * Ω)ᵀ = -(Aᵀ * Ω)) (hAd : ∀ i, (Aᵀ * Ω) i i = 0) :
    ∃ Q : R[X], Q.Monic ∧ A.charpoly = Q ^ 2 := by
  -- The matrix `(X - A)ᵀ Ω = X Ω - Aᵀ Ω` over `R[X]` is skew-symmetric with zero diagonal.
  let M : Matrix ι ι R[X] := (charmatrix A)ᵀ * Ω.map C
  have hM (i j : ι) : M i j = X * C (Ω i j) - C ((Aᵀ * Ω) i j) := by
    have : M = (X : R[X]) • Ω.map C - (Aᵀ * Ω).map C := by
      simp only [M, charmatrix, RingHom.mapMatrix_apply, transpose_sub, sub_mul, Matrix.map_mul,
        transpose_map, scalar_apply, diagonal_transpose, smul_eq_diagonal_mul]
    rw [this, Matrix.sub_apply, Matrix.smul_apply, map_apply, map_apply, smul_eq_mul]
  have hΩji (i j : ι) : Ω j i = -Ω i j := by simpa using congrFun (congrFun hΩ i) j
  have hAji (i j : ι) : (Aᵀ * Ω) j i = -(Aᵀ * Ω) i j := by simpa using congrFun (congrFun hA i) j
  -- So its determinant `charpoly A · det Ω` is a square, as is `det Ω`.
  obtain ⟨r, hr⟩ : IsSquare M.det := by
    refine isSquare_det_of_transpose_eq_neg_of_diag_eq_zero ?_ fun i ↦ ?_
    · refine Matrix.ext fun i j ↦ ?_
      simp only [transpose_apply, Matrix.neg_apply, hM, hΩji i j, hAji i j, map_neg]
      ring
    · simp [hM, hΩd, hAd]
  have hdetM : M.det = A.charpoly * C Ω.det := by
    rw [Matrix.charpoly, det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  obtain ⟨e, he⟩ := isSquare_det_of_transpose_eq_neg_of_diag_eq_zero hΩ hΩd
  obtain ⟨u, rfl⟩ := isUnit_of_mul_isUnit_left (he ▸ hdet)
  -- So `charpoly A * C u ^ 2 = r ^ 2`; since `C u` is a unit, `charpoly A = (r * C u⁻¹) ^ 2`,
  -- and the square root can be made monic.
  have h : A.charpoly * C (u : R) ^ 2 = r ^ 2 := by rw [sq r, ← hr, hdetM, he, C_mul, sq]
  have hu : C (u : R) * C ((u⁻¹ : Rˣ) : R) = 1 := by rw [← C_mul, Units.mul_inv, C_1]
  refine A.charpoly_monic.exists_monic_eq_pow_of_eq_pow two_ne_zero
    (s := r * C ((u⁻¹ : Rˣ) : R)) ?_
  linear_combination C ((u⁻¹ : Rˣ) : R) ^ 2 * h -
    A.charpoly * (C (u : R) * C ((u⁻¹ : Rˣ) : R) + 1) * hu

end Matrix
