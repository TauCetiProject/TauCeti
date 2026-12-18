/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Basic
import Mathlib.Tactic.Abel

/-!
# The Lyapunov operator on matrices

For a square matrix `A` over a commutative star ring, the Lyapunov operator is the map
`X ↦ A * X + X * Aᴴ`. It is the Sylvester map `Matrix.sylvesterMap A (-Aᴴ)`, and it is used in
that form here; `A * X + X * Aᴴ = C` is the (continuous-time) Lyapunov equation.

Over an algebraically closed field with a star operation the spectrum of `-Aᴴ` is the set of the
`-star ν` for `ν` in the spectrum of `A`, so the Lyapunov operator is bijective exactly when
`μ + star ν ≠ 0` for all spectral values `μ` and `ν` of `A`. When the operator is injective, the
solution of the Lyapunov equation with a Hermitian right side is Hermitian, since its conjugate
transpose solves the same equation.

## Main results

* `Matrix.sylvesterMap_neg_conjTranspose_apply`: the Lyapunov operator sends `X` to
  `A * X + X * Aᴴ`.
* `Matrix.bijective_sylvesterMap_neg_conjTranspose_iff`: over an algebraically closed field with
  a star operation, the Lyapunov operator of `A` is bijective if and only if `μ + star ν ≠ 0` for
  all `μ` and `ν` in the spectrum of `A`.
* `Matrix.isHermitian_of_lyapunov`: if the Lyapunov operator of `A` is injective, `C` is Hermitian
  and `A * X + X * Aᴴ = C`, then `X` is Hermitian.
* `Matrix.lyapunov_smul_one_sub_of_star_eq_neg`: if `star s = -s`, the shifted matrix
  `s • 1 - A` satisfies the control and observation identities.
* `Matrix.lyapunov_submatrix_of_diagonal`: common diagonal solutions pass to principal submatrices.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996: §15.2.1, p. 316.
* G. W. Stewart, J.-G. Sun, *Matrix Perturbation Theory*, Academic Press, 1990: Corollary V.1.4,
  p. 223.
-/

public section

open scoped Matrix

namespace Matrix

variable {n R : Type*} [Fintype n]

section CommRing

variable [CommRing R] [StarRing R]

/-- The Lyapunov operator `sylvesterMap A (-Aᴴ)` sends `X` to `A * X + X * Aᴴ`. -/
theorem sylvesterMap_neg_conjTranspose_apply (A X : Matrix n n R) :
    sylvesterMap A (-Aᴴ) X = A * X + X * Aᴴ := by
  rw [sylvesterMap_apply, Matrix.mul_neg, sub_neg_eq_add]

/-- If the Lyapunov operator `X ↦ A * X + X * Aᴴ` is injective, then a solution `X` of the
Lyapunov equation `A * X + X * Aᴴ = C` with a Hermitian right side `C` is Hermitian: its
conjugate transpose solves the same equation. -/
theorem isHermitian_of_lyapunov {A X C : Matrix n n R}
    (hA : Function.Injective (sylvesterMap A (-Aᴴ))) (hC : C.IsHermitian)
    (hX : A * X + X * Aᴴ = C) : X.IsHermitian := by
  have hXH : A * Xᴴ + Xᴴ * Aᴴ = C := by
    simpa [conjTranspose_add, conjTranspose_mul, hC.eq, add_comm] using
      congrArg conjTranspose hX
  exact hA (by simp only [sylvesterMap_neg_conjTranspose_apply, hXH, hX])

/-- For a skew-adjoint scalar `s`, the shift terms cancel in both Lyapunov equations
for the pencil `s • 1 - A`. -/
theorem lyapunov_smul_one_sub_of_star_eq_neg {m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq n]
    {A P Q : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R} {s : R}
    (hs : star s = -s)
    (hc : A * P + P * Aᴴ + B * Bᴴ = 0) (ho : Aᴴ * Q + Q * A + Cᴴ * C = 0) :
    (s • (1 : Matrix n n R) - A) * P + P * (s • (1 : Matrix n n R) - A)ᴴ = B * Bᴴ ∧
    (s • (1 : Matrix n n R) - A)ᴴ * Q + Q * (s • (1 : Matrix n n R) - A) = Cᴴ * C := by
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hs, neg_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  constructor
  · rw [eq_neg_of_add_eq_zero_right hc]
    abel
  · rw [eq_neg_of_add_eq_zero_right ho]
    abel

end CommRing

/-- Restrict a common diagonal solution of the two Lyapunov equations to a principal
submatrix. The state indices can be repeated because the diagonal factors collapse
each sum over the state space to a single entry. -/
theorem lyapunov_submatrix_of_diagonal {S m p r : Type*} [Semiring S] [StarRing S]
    [DecidableEq n] [Fintype m] [Fintype p] [Fintype r] [DecidableEq r]
    {A : Matrix n n S} {B : Matrix n m S} {C : Matrix p n S} (e : r → n) {d : n → S}
    (hc : A * diagonal d + diagonal d * Aᴴ + B * Bᴴ = 0)
    (ho : Aᴴ * diagonal d + diagonal d * A + Cᴴ * C = 0) :
    A.submatrix e e * diagonal (d ∘ e) + diagonal (d ∘ e) * (A.submatrix e e)ᴴ +
      B.submatrix e id * (B.submatrix e id)ᴴ = 0 ∧
    (A.submatrix e e)ᴴ * diagonal (d ∘ e) + diagonal (d ∘ e) * A.submatrix e e +
      (C.submatrix id e)ᴴ * C.submatrix id e = 0 := by
  constructor <;> ext i j : 1 <;>
    [have h := congrFun (congrFun hc (e i)) (e j); have h := congrFun (congrFun ho (e i)) (e j)] <;>
    rw [Matrix.add_apply, Matrix.add_apply, mul_diagonal, diagonal_mul] at h ⊢ <;>
    simpa only [conjTranspose_apply, Matrix.mul_apply, submatrix_apply, Function.comp_apply,
      id_eq, Matrix.zero_apply] using h

variable {K : Type*} [Field K] [IsAlgClosed K] [StarRing K] [DecidableEq n]

/-- **Unique solvability of the Lyapunov equation.** Over an algebraically closed field with a
star operation, the Lyapunov operator `X ↦ A * X + X * Aᴴ` is bijective if and only if
`μ + star ν ≠ 0` for all `μ` and `ν` in the spectrum of `A`. -/
theorem bijective_sylvesterMap_neg_conjTranspose_iff (A : Matrix n n K) :
    Function.Bijective (sylvesterMap A (-Aᴴ)) ↔
      ∀ μ ∈ spectrum K A, ∀ ν ∈ spectrum K A, μ + star ν ≠ 0 := by
  rw [bijective_sylvesterMap_iff, ← spectrum.neg_eq, ← star_eq_conjTranspose, spectrum.map_star,
    Set.disjoint_left]
  refine ⟨fun h μ hμ ν hν hμν ↦ h hμ ?_, fun h μ hμ hμ' ↦ ?_⟩
  · simp only [Set.mem_neg, Set.mem_star, eq_neg_of_add_eq_zero_left hμν, neg_neg, star_star]
    exact hν
  · simp only [Set.mem_neg, Set.mem_star] at hμ'
    exact h μ hμ _ hμ' (by rw [star_star, add_neg_cancel])

end Matrix
