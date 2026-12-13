/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Observability

/-!
# Hankel singular values from factored Gramians

Let `P = U * Uᵀ` and `Q = L * Lᵀ` solve the controllability and observability Lyapunov
equations. For a real singular value decomposition `Uᵀ * L = Z * diagonal η * Yᵀ` with square
factors, the Hankel singular values `η i` are the nonnegative square roots of the eigenvalues
of `P * Q`, counted with multiplicity. See `Matrix.charpoly_mul_gramians` in
`TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal` for the characteristic polynomial.

For a controllable and observable system, both Lyapunov solutions have nonzero determinant.
Thus none of the diagonal entries can vanish, even for arbitrary square outer factors
`Z` and `Y`. Without orthogonality these entries need not be singular values.

## Main results

* `Matrix.IsControllable.diagonal_entry_pos_of_gramian_factorization`: each nonnegative
  diagonal entry is positive over a linearly ordered commutative ring.

## References

* P. Benner, S. Gugercin and K. Willcox, *A Survey of Projection-Based Model Reduction Methods
  for Parametric Dynamical Systems*, SIAM Review 57 (2015), pp. 500–501, (3.15)–(3.16).
-/

public section

namespace Matrix

variable {n m p : Type*} [Fintype n] [DecidableEq n]

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype m]
  {A : Matrix n n K} {B : Matrix n m K}

/-- For a controllable and observable system with factored Lyapunov solutions `U * Uᵀ` and
`L * Lᵀ`, each nonnegative diagonal entry in a square factorization
`Uᵀ * L = Z * diagonal η * Yᵀ` is strictly positive. The outer factors need not be orthogonal. -/
theorem IsControllable.diagonal_entry_pos_of_gramian_factorization [Fintype p] {C : Matrix p n K}
    (hc : IsControllable A B) (ho : IsObservable A C) {U L Z Y : Matrix n n K} {η : n → K}
    (hP : A * (U * Uᵀ) + U * Uᵀ * Aᵀ + B * Bᵀ = 0)
    (hQ : Aᵀ * (L * Lᵀ) + L * Lᵀ * A + Cᵀ * C = 0)
    (h : Uᵀ * L = Z * diagonal η * Yᵀ) (i : n) (hη : 0 ≤ η i) : 0 < η i := by
  have hU := hc.isObservable_transpose.det_ne_zero_of_lyapunov (isSymm_mul_transpose_self U)
    (by simpa only [transpose_transpose] using hP)
  have hL := ho.det_ne_zero_of_lyapunov (isSymm_mul_transpose_self L) hQ
  rw [det_mul, det_transpose] at hU hL
  have hd : (Uᵀ * L).det ≠ 0 := by
    rw [det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero_iff.mp hU).1 (mul_ne_zero_iff.mp hL).1
  rw [h, det_mul, det_mul, det_diagonal] at hd
  have hp := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).1).2
  exact lt_of_le_of_ne hη (Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)).symm

end Matrix
