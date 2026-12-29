/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.Control.Observability
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.Gram.Basic

/-!
# Hankel singular values from factored Lyapunov solutions

Let `P = U * Uᵀ` and `Q = L * Lᵀ` solve the controllability and observability Lyapunov
equations. The factors `U` and `L` may have different numbers of columns. In a real singular
value decomposition `Uᵀ * L = Z * diagonal η * Yᵀ` with one diagonal entry per state, the
Hankel singular values `η i` are the nonnegative square roots of the eigenvalues of `P * Q`,
counted with multiplicity. The characteristic polynomial is computed by
`Matrix.charpoly_mul_transpose_self_mul_mul_transpose_self` in
`TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal`.

For a controllable and observable system, both Lyapunov solutions have nonzero determinant.
Since `P * Q = (U * Z) * diagonal η * (Yᵀ * Lᵀ)`, none of the diagonal entries can vanish.
This holds even when `Z` and `Y` do not have orthonormal columns, in which case the entries
need not be singular values.

## Main results

* `Matrix.IsControllable.diagonal_entry_ne_zero_of_lyapunov`: every diagonal entry is nonzero,
  with no sign condition on the diagonal.
* `Matrix.IsControllable.diagonal_entry_pos_of_lyapunov`: each nonnegative
  diagonal entry is positive over a linearly ordered commutative ring.
* `Matrix.charpoly_mul_gramians`: for a controllable and observable system and `Z`, `Y` with
  orthonormal columns, the nonnegative `η i` are positive and the characteristic polynomial of
  `P * Q` is `∏ i, (X - η i ^ 2)`.

## References

* P. Benner, S. Gugercin and K. Willcox, *A Survey of Projection-Based Model Reduction Methods
  for Parametric Dynamical Systems*, SIAM Review 57 (2015), pp. 500–501, (3.15)–(3.16).
-/

public section

namespace Matrix

variable {n m p : Type*} [Fintype n] [DecidableEq n]

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype m]
  {A : Matrix n n K} {B : Matrix n m K}

/-- For a controllable and observable system, a factorization `Uᵀ * L = Z * diagonal η * Yᵀ`
of the cross product of the Lyapunov factors has no zero diagonal entry when there is one
entry per state. Neither orthogonality nor a sign condition on `η` is required. -/
theorem IsControllable.diagonal_entry_ne_zero_of_lyapunov [Fintype p] {C : Matrix p n K}
    (hc : IsControllable A B) (ho : IsObservable A C) {u v : Type*} [Fintype u] [Fintype v]
    {U : Matrix n u K} {L : Matrix n v K} {Z : Matrix u n K} {Y : Matrix v n K} {η : n → K}
    (hP : A * (U * Uᵀ) + U * Uᵀ * Aᵀ + B * Bᵀ = 0)
    (hQ : Aᵀ * (L * Lᵀ) + L * Lᵀ * A + Cᵀ * C = 0)
    (h : Uᵀ * L = Z * diagonal η * Yᵀ) (i : n) : η i ≠ 0 := by
  have hU := hc.det_ne_zero_of_lyapunov (isSymm_mul_transpose_self U) hP
  have hL := ho.det_ne_zero_of_lyapunov (isSymm_mul_transpose_self L) hQ
  have hd : (U * Uᵀ * (L * Lᵀ)).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero hU hL
  rw [U.mul_transpose_self_mul_mul_transpose_self_eq_of_mul_eq h, det_mul, det_mul,
    det_diagonal] at hd
  have hp := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).2).1
  exact Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)

/-- For a controllable and observable system with factored Lyapunov solutions `U * Uᵀ` and
`L * Lᵀ`, each nonnegative entry of `η` in `Uᵀ * L = Z * diagonal η * Yᵀ` is strictly positive
when `η` is indexed by the states. The factors may be rectangular. -/
theorem IsControllable.diagonal_entry_pos_of_lyapunov [Fintype p] {C : Matrix p n K}
    (hc : IsControllable A B) (ho : IsObservable A C) {u v : Type*} [Fintype u] [Fintype v]
    {U : Matrix n u K} {L : Matrix n v K} {Z : Matrix u n K} {Y : Matrix v n K} {η : n → K}
    (hP : A * (U * Uᵀ) + U * Uᵀ * Aᵀ + B * Bᵀ = 0)
    (hQ : Aᵀ * (L * Lᵀ) + L * Lᵀ * A + Cᵀ * C = 0)
    (h : Uᵀ * L = Z * diagonal η * Yᵀ) (i : n) (hη : 0 ≤ η i) : 0 < η i :=
  lt_of_le_of_ne hη (hc.diagonal_entry_ne_zero_of_lyapunov ho hP hQ h i).symm

/-- **Hankel singular values.** Let `P = U * Uᵀ` and `Q = L * Lᵀ` solve the controllability and
observability Lyapunov equations of a controllable and observable system, and let
`Uᵀ * L = Z * diagonal η * Yᵀ` with `η ≥ 0`, one entry per state, and `Z`, `Y` with orthonormal
columns. Then every `η i` is positive and the characteristic polynomial of `P * Q` is
`∏ i, (X - η i ^ 2)`: the eigenvalues of `P * Q` are the `η i ^ 2`, with multiplicity. -/
theorem charpoly_mul_gramians [Fintype p] {C : Matrix p n K} (hc : IsControllable A B)
    (ho : IsObservable A C) {u v : Type*} [Fintype u] [Fintype v] {P Q : Matrix n n K}
    {U : Matrix n u K} {L : Matrix n v K} {Z : Matrix u n K} {Y : Matrix v n K} {η : n → K}
    (hP : A * P + P * Aᵀ + B * Bᵀ = 0) (hQ : Aᵀ * Q + Q * A + Cᵀ * C = 0)
    (hU : P = U * Uᵀ) (hL : Q = L * Lᵀ) (hZ : Zᵀ * Z = 1) (hY : Yᵀ * Y = 1)
    (hsvd : Uᵀ * L = Z * diagonal η * Yᵀ) (hη : ∀ i, 0 ≤ η i) :
    (∀ i, 0 < η i) ∧ (P * Q).charpoly = ∏ i, (Polynomial.X - Polynomial.C (η i ^ 2)) := by
  subst hU hL
  refine ⟨fun i ↦ hc.diagonal_entry_pos_of_lyapunov ho hP hQ hsvd i (hη i), ?_⟩
  rw [charpoly_mul_transpose_self_mul_mul_transpose_self U le_rfl hZ hY hsvd, Nat.sub_self,
    pow_zero, one_mul]

end Matrix
