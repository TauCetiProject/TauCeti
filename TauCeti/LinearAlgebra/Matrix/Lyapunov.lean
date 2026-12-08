/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap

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
  -- `X.IsHermitian` is the equation `Xᴴ = X`, and both sides have the same image.
  refine (hA ?_ : Xᴴ = X)
  rw [sylvesterMap_neg_conjTranspose_apply, sylvesterMap_neg_conjTranspose_apply, hX, ← hC.eq,
    ← hX, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    add_comm]

end CommRing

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
  · rw [Set.mem_neg, Set.mem_star, eq_neg_of_add_eq_zero_left hμν, neg_neg, star_star]
    exact hν
  · rw [Set.mem_neg, Set.mem_star] at hμ'
    exact h μ hμ _ hμ' (by rw [star_star, add_neg_cancel])

end Matrix
