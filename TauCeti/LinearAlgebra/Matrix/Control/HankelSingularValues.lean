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
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Hankel singular values from factored Gramians

Let `P = U * Uᵀ` and `Q = L * Lᵀ` solve the controllability and observability Lyapunov
equations. Given a singular value decomposition `Uᵀ * L = Z * diagonal η * Yᵀ`, the squares of
the singular values are the roots of the characteristic polynomial of `P * Q`, with multiplicity.
The characteristic polynomial identity uses only the factorization and orthogonality.

For a controllable and observable system these singular values are strictly positive. The key
point is that the kernel of a symmetric solution `P` is invariant under `Aᵀ` and annihilated
by `Bᵀ`. Controllability forces the kernel to vanish. The dual argument applies to `Q`.

## Main results

* `Matrix.charpoly_mul_gramians`: the characteristic polynomial identity over a commutative ring.
* `Matrix.IsControllable.isUnit_of_lyapunov`: invertibility of any symmetric solution.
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
  calc
    _ = ((Uᵀ * L) * (Uᵀ * L)ᵀ).charpoly := by
      rw [Matrix.mul_assoc, charpoly_mul_comm U, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc]
    _ = (Z * diagonal (fun i => η i ^ 2) * Zᵀ).charpoly := by
      rw [h, transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
        Matrix.mul_assoc (Z * diagonal η), (mem_orthogonalGroup_iff' _ _).mp hY,
        Matrix.mul_one, transpose_mul, diagonal_transpose, ← Matrix.mul_assoc,
        Matrix.mul_assoc Z, diagonal_mul_diagonal]
      simp only [sq]
    _ = _ := by
      rw [Matrix.mul_assoc, charpoly_mul_comm Z, Matrix.mul_assoc,
        (mem_orthogonalGroup_iff' _ _).mp hZ, Matrix.mul_one, charpoly_diagonal]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype m]
  {A : Matrix n n K} {B : Matrix n m K}

/-- Every symmetric solution of the controllability Lyapunov equation of a controllable
pair is invertible. No definiteness or stability assumption is needed. -/
theorem IsControllable.isUnit_of_lyapunov (hc : IsControllable A B) {P : Matrix n n K}
    (hs : P.IsSymm) (hP : A * P + P * Aᵀ + B * Bᵀ = 0) : IsUnit P := by
  rw [← mulVec_injective_iff_isUnit, ← coe_mulVecLin, ← LinearMap.ker_eq_bot,
    ker_mulVecLin_eq_bot_iff]
  have step (z : n → K) (hz : P *ᵥ z = 0) :
      Bᵀ *ᵥ z = 0 ∧ P *ᵥ (Aᵀ *ᵥ z) = 0 := by
    have eq := congrArg (fun M => M *ᵥ z) hP
    simp only [add_mulVec, ← mulVec_mulVec, hz, mulVec_zero, zero_add, zero_mulVec] at eq
    have he := congrArg (fun y => z ⬝ᵥ y) eq
    rw [dotProduct_add, dotProduct_mulVec, ← mulVec_transpose, hs.eq, hz, zero_dotProduct,
      zero_add, dotProduct_mulVec, ← mulVec_transpose, dotProduct_zero, dotProduct_self_eq_zero]
      at he
    exact ⟨he, by simpa only [he, mulVec_zero, add_zero] using eq⟩
  intro x hx
  apply (isControllable_iff_forall_vecMul_pow_mul_eq_zero A B).mp hc x
  intro k
  rw [← vecMul_vecMul, ← mulVec_transpose, ← mulVec_transpose, transpose_pow]
  refine (step _ ?_).1
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact (step _ ih).2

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
