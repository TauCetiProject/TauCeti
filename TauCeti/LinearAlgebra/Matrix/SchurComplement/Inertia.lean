/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Inertia of generalized Schur complements

Let `M = [[A, B], [Bᵀ, D]]` be a block matrix with a symmetric block `A` and `A U = B`, for
instance `U = G B` for a generalized inverse `G` of `A` when the columns of `B` lie in the column
space of `A`. The block `D` need not be symmetric. The isometry
`Matrix.isometryEquivFromBlocksOfMulEq` shows that the quadratic form of `M` is equivalent to the
product of the quadratic forms of `A` and of `D - Bᵀ U`. Over a linearly ordered field this gives
Haynsworth's inertia formula: the positive and the negative index of the quadratic form of `M` are
the sums of those of the quadratic forms of `A` and of `D - Bᵀ U`.

## Main statements

* `Matrix.sigPos_sigNeg_fromBlocks_of_mul_eq`: Haynsworth's inertia formula with `A U = B`.
* `Matrix.sigPos_sigNeg_fromBlocks`: Haynsworth's inertia formula with `A G B = B`.

## References

* G. P. H. Styan, *Schur complements and linear statistical models*, Proceedings of the First
  International Tampere Seminar on Linear Statistical Models and their Applications (1983),
  University of Tampere (1985), 37–75: (1.12)–(1.14) and (1.50)–(1.52).
-/

public section

open QuadraticMap

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Haynsworth's inertia formula**, with the block equation. Over a linearly ordered field, if
`A` is symmetric and `A U = B`, then the positive and the negative index of the quadratic form
of `[[A, B], [Bᵀ, D]]` are the sums of those of `A` and of `D - Bᵀ U`. -/
theorem sigPos_sigNeg_fromBlocks_of_mul_eq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (A : Matrix m m K) {B : Matrix m n K} {D : Matrix n n K}
    {U : Matrix m n K} (hA : Aᵀ = A) (hU : A * U = B) :
    sigPos (fromBlocks A B Bᵀ D).toQuadraticForm' =
        sigPos A.toQuadraticForm' + sigPos (D - Bᵀ * U).toQuadraticForm' ∧
      sigNeg (fromBlocks A B Bᵀ D).toQuadraticForm' =
        sigNeg A.toQuadraticForm' + sigNeg (D - Bᵀ * U).toQuadraticForm' := by
  have h : (fromBlocks A B Bᵀ D).toQuadraticForm'.Equivalent
      (A.toQuadraticForm'.prod (D - Bᵀ * U).toQuadraticForm') :=
    ⟨isometryEquivFromBlocksOfMulEq A D hA hU⟩
  rw [h.sigPos_eq, h.sigNeg_eq, QuadraticForm.sigPos_prod, QuadraticForm.sigNeg_prod]
  exact ⟨rfl, rfl⟩

/-- **Haynsworth's inertia formula for generalized Schur complements.** Over a linearly ordered
field, if `A` is symmetric and `A G B = B`, then the positive and the negative index of the
quadratic form of `[[A, B], [Bᵀ, D]]` are the sums of those of `A` and of `D - Bᵀ G B`. -/
theorem sigPos_sigNeg_fromBlocks {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix m m K) {B : Matrix m n K} {D : Matrix n n K} {G : Matrix m m K} (hA : Aᵀ = A)
    (hB : A * G * B = B) :
    sigPos (fromBlocks A B Bᵀ D).toQuadraticForm' =
        sigPos A.toQuadraticForm' + sigPos (D - Bᵀ * G * B).toQuadraticForm' ∧
      sigNeg (fromBlocks A B Bᵀ D).toQuadraticForm' =
        sigNeg A.toQuadraticForm' + sigNeg (D - Bᵀ * G * B).toQuadraticForm' := by
  rw [Matrix.mul_assoc Bᵀ G B]
  exact sigPos_sigNeg_fromBlocks_of_mul_eq A hA (by rw [← Matrix.mul_assoc, hB])

end Matrix
