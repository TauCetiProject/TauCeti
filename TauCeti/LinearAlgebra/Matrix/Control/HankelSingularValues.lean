/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Control.Observability
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Hankel singular values from factored Gramians

Let `P = U * Uᵀ` and `Q = L * Lᵀ` solve the controllability and observability Lyapunov
equations. Given a singular value decomposition `Uᵀ * L = Z * diagonal η * Yᵀ`, the squares of
the singular values are the roots of the characteristic polynomial of `P * Q`, with multiplicity.
The characteristic polynomial identity uses only the factorization and orthogonality.

For a controllable and observable system these singular values are strictly positive. The theorem
`Matrix.IsControllable.isUnit_of_lyapunov` makes `P` invertible. Applying it to the dual
system gives invertibility of `Q`.

## Main results

* `Matrix.charpoly_mul_gramians`: the characteristic polynomial identity over a commutative ring.
* `Matrix.IsControllable.hankelSingularValues_pos`: positivity over a linearly ordered field.

## References

* P. Benner, S. Gugercin and K. Willcox, *A Survey of Projection-Based Model Reduction Methods
  for Parametric Dynamical Systems*, SIAM Review 57 (2015), pp. 500–501, (3.15)–(3.16).
-/

public section

namespace Matrix

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- Cyclically permuting the factors in the Gramian product gives the characteristic
polynomial of the squared singular values. This identity is purely algebraic. -/
theorem charpoly_mul_gramians {R : Type*} [CommRing R]
    {U L Z Y : Matrix n n R} {η : n → R} (hZ : Z ∈ orthogonalGroup n R)
    (hY : Y ∈ orthogonalGroup n R) (h : Uᵀ * L = Z * diagonal η * Yᵀ) :
    (U * Uᵀ * (L * Lᵀ)).charpoly = ∏ i, (Polynomial.X - Polynomial.C (η i ^ 2)) := by
  have hYY : Yᵀ * Y = 1 := (mem_orthogonalGroup_iff' _ _).mp hY
  have hZZ : Zᵀ * Z = 1 := (mem_orthogonalGroup_iff' _ _).mp hZ
  have hprod : (Uᵀ * L) * (Uᵀ * L)ᵀ = Z * diagonal (fun i => η i ^ 2) * Zᵀ := by
    calc
      _ = Z * diagonal η * (Yᵀ * Y) * (Z * diagonal η)ᵀ := by
        rw [h, transpose_mul, transpose_transpose]
        simp only [Matrix.mul_assoc]
      _ = Z * (diagonal η * diagonal η) * Zᵀ := by
        rw [hYY, Matrix.mul_one]
        simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = _ := by simp only [diagonal_mul_diagonal, sq]
  calc
    _ = ((Uᵀ * L) * (Uᵀ * L)ᵀ).charpoly := by
      rw [Matrix.mul_assoc, charpoly_mul_comm U]
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = (diagonal (fun i => η i ^ 2) * (Zᵀ * Z)).charpoly := by
      rw [hprod, Matrix.mul_assoc, charpoly_mul_comm Z, Matrix.mul_assoc]
    _ = _ := by rw [hZZ, Matrix.mul_one, charpoly_diagonal]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype m]
  {A : Matrix n n K} {B : Matrix n m K}

/-- Strict positivity of the Hankel singular values for a controllable and observable
realization. Orthogonality of the outer factors is not needed for this part. -/
theorem IsControllable.hankelSingularValues_pos [Fintype p] {C : Matrix p n K}
    (hc : IsControllable A B) (ho : IsObservable A C) {U L Z Y : Matrix n n K} {η : n → K}
    (hP : A * (U * Uᵀ) + U * Uᵀ * Aᵀ + B * Bᵀ = 0)
    (hQ : Aᵀ * (L * Lᵀ) + L * Lᵀ * A + Cᵀ * C = 0)
    (h : Uᵀ * L = Z * diagonal η * Yᵀ) (hη : ∀ i, 0 ≤ η i) (i : n) : 0 < η i := by
  have hU := hc.isUnit_of_lyapunov (isSymm_mul_transpose_self U) hP
  have ht := (isObservable_iff_isControllable_transpose A C).mp ho
  have hL := ht.isUnit_of_lyapunov (isSymm_mul_transpose_self L)
    (by simpa only [transpose_transpose] using hQ)
  have hu := (isUnit_of_mul_isUnit_right hU).mul (isUnit_of_mul_isUnit_left hL)
  rw [h] at hu
  have hd := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
  exact lt_of_le_of_ne (hη i) (Pi.isUnit_iff.mp (isUnit_diagonal.mp hd) i).ne_zero.symm

end Matrix
