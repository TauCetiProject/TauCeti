/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Rank and inertia of generalized Schur complements

Let `M = [[A, B], [C, D]]` be a block matrix and `G` a matrix with `A G B = B` and `C G A = C`,
for instance a generalized inverse of `A` (`A G A = A`) when the columns of `B` lie in the column
space of `A` and the rows of `C` in the row space of `A`. Then `M` factors as a lower
unitriangular matrix, the block-diagonal matrix `[[A, 0], [0, D - C G B]]`, and an upper
unitriangular matrix. No block needs to be invertible.

Over a field, Guttman's rank formula `rank M = rank A + rank (D - C G B)` holds. Its proof uses
only the column operation by the upper factor and a row operation on the column space, so the
row index of `C` and `D` need not be finite. For a
symmetric matrix `[[A, B], [Bᵀ, D]]` with `A G B = B` the two triangular factors are transposes
of each other, so the quadratic form of `M` is isometric to the product of the forms of `A` and
of `D - Bᵀ G B`. Over a linearly ordered field this gives Haynsworth's inertia formula: the
positive and the negative index of `M` are the sums of those of `A` and of `D - Bᵀ G B`.

## Main statements

* `Matrix.fromBlocks_eq_mul_fromBlocks_zero_mul`: the triangular factorization of a block matrix
  through a generalized Schur complement.
* `Matrix.rank_fromBlocks_zero₁₂_of_mul_mul_eq`: the rank of `[[A, 0], [C, D]]` when
  `C G A = C`.
* `Matrix.rank_fromBlocks_eq_add_rank_sub`: Guttman's rank formula.
* `Matrix.toQuadraticForm'_fromBlocks_equivalent`: the form of `[[A, B], [Bᵀ, D]]` is
  isometric to the product of the forms of `A` and of `D - Bᵀ G B`.
* `Matrix.sigPos_sigNeg_fromBlocks`: Haynsworth's inertia formula.

## References

* G. P. H. Styan, *Schur complements and linear statistical models*, Proceedings of the First
  International Tampere Seminar on Linear Statistical Models and their Applications (1983),
  University of Tampere (1985), 37–75: (1.4)–(1.5) and (1.43)–(1.46) for the rank,
  (1.12)–(1.14) and (1.50)–(1.52) for the inertia.
-/

public section

open QuadraticMap

namespace Matrix

variable {m n p q R : Type*}

section Factorization

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q] [Ring R]

/-- **Factorization through a generalized Schur complement.** If `A G₂ B = B` and
`C G₁ A = C`, then `[[A, B], [C, D]]` is the product of `[[1, 0], [C G₁, 1]]`,
`[[A, 0], [0, D - C G₂ B]]` and `[[1, G₂ B], [0, 1]]`. For a square invertible `A` and
`G₁ = G₂ = ⅟A` this is Mathlib's `Matrix.fromBlocks_eq_of_invertible₁₁`. -/
theorem fromBlocks_eq_mul_fromBlocks_zero_mul {A : Matrix m p R} {B : Matrix m q R}
    {C : Matrix n p R} (D : Matrix n q R) {G₁ G₂ : Matrix p m R} (hB : A * G₂ * B = B)
    (hC : C * G₁ * A = C) :
    fromBlocks A B C D =
      fromBlocks 1 0 (C * G₁) 1 * fromBlocks A 0 0 (D - C * G₂ * B) *
        fromBlocks 1 (G₂ * B) 0 1 := by
  simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.mul_one, add_zero, zero_add, hC]
  rw [← Matrix.mul_assoc, hB, Matrix.mul_assoc C G₂ B, add_sub_cancel]

end Factorization

section Rank

variable {K : Type*} [Field K]

/-- If `C G A = C`, that is the rows of `C` lie in the row space of `A`, then
`[[A, 0], [C, D]]` has rank `rank A + rank D`. The row indices `n` of `C` and `D` need not be
finite: the matrix is the block-diagonal one followed by the row operation that adds `C G` times
the first block of rows to the second. -/
theorem rank_fromBlocks_zero₁₂_of_mul_mul_eq [Fintype m] [Fintype p] [Finite q]
    {A : Matrix m p K} {C : Matrix n p K} (D : Matrix n q K) {G : Matrix p m K}
    (hC : C * G * A = C) :
    (fromBlocks A 0 C D).rank = A.rank + D.rank := by
  have := Fintype.ofFinite q
  let E : (m ⊕ n → K) →ₗ[K] (m ⊕ n → K) :=
    { toFun y := Sum.elim 0 ((C * G) *ᵥ (y ∘ Sum.inl))
      map_add' y z := by
        ext (i | i)
        · simp
        · exact congrFun (mulVec_add (C * G) (y ∘ Sum.inl) (z ∘ Sum.inl)) i
      map_smul' c y := by
        ext (i | i)
        · simp
        · exact congrFun (mulVec_smul (C * G) c (y ∘ Sum.inl)) i }
  let e : (m ⊕ n → K) ≃ₗ[K] (m ⊕ n → K) :=
    LinearEquiv.ofLinearMap (E + LinearMap.id) (LinearMap.id - E)
      (LinearMap.ext fun y => by ext (i | i) <;> simp [E, Function.comp_def])
      (LinearMap.ext fun y => by ext (i | i) <;> simp [E, Function.comp_def])
  have h : (fromBlocks A 0 C D).mulVecLin = e.toLinearMap ∘ₗ (fromBlocks A 0 0 D).mulVecLin := by
    refine LinearMap.ext fun x => ?_
    ext (i | i) <;> simp [e, E, fromBlocks_mulVec, Function.comp_def, mulVec_mulVec, hC]
  rw [← finrank_range_mulVecLin, h, LinearMap.range_comp, LinearEquiv.finrank_map_eq,
    finrank_range_mulVecLin, rank_fromBlocks_zero₁₂_zero₂₁]

/-- **Guttman's rank formula for generalized Schur complements.** Over a field, if
`A G B = B` and `C G A = C`, then the rank of `[[A, B], [C, D]]` is
`rank A + rank (D - C G B)`. For a square invertible `A` and `G = A⁻¹` this is Guttman's
formula for the Schur complement `D - C A⁻¹ B`. -/
theorem rank_fromBlocks_eq_add_rank_sub [Fintype m] [Fintype p] [Finite q]
    {A : Matrix m p K} {B : Matrix m q K} {C : Matrix n p K} {D : Matrix n q K}
    {G : Matrix p m K} (hB : A * G * B = B) (hC : C * G * A = C) :
    (fromBlocks A B C D).rank = A.rank + (D - C * G * B).rank := by
  classical
  have := Fintype.ofFinite q
  have h : fromBlocks A B C D = fromBlocks A 0 C (D - C * G * B) * fromBlocks 1 (G * B) 0 1 := by
    simp [fromBlocks_multiply, ← Matrix.mul_assoc, hB]
  rw [h, rank_mul_eq_left_of_isUnit_det _ _ (by simp [det_fromBlocks_zero₂₁]),
    rank_fromBlocks_zero₁₂_of_mul_mul_eq _ hC]

end Rank

section Inertia

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- If `A` is symmetric and `A G B = B`, then the quadratic form of `[[A, B], [Bᵀ, D]]` is
isometric to the product of the quadratic forms of `A` and of `D - Bᵀ G B`. -/
theorem toQuadraticForm'_fromBlocks_equivalent [CommRing R] {A : Matrix m m R}
    {B : Matrix m n R} (D : Matrix n n R) {G : Matrix m m R} (hA : Aᵀ = A)
    (hB : A * G * B = B) :
    (fromBlocks A B Bᵀ D).toQuadraticForm'.Equivalent
      (A.toQuadraticForm'.prod (D - Bᵀ * G * B).toQuadraticForm') := by
  have hC : Bᵀ * Gᵀ * A = Bᵀ := by
    simpa [Matrix.transpose_mul, hA, Matrix.mul_assoc] using congrArg transpose hB
  have hP : IsUnit (fromBlocks 1 0 (Bᵀ * Gᵀ) 1 : Matrix (m ⊕ n) (m ⊕ n) R).det := by
    simp [det_fromBlocks_zero₁₂]
  have hPt : (fromBlocks 1 0 (Bᵀ * Gᵀ) 1 : Matrix (m ⊕ n) (m ⊕ n) R)ᵀ =
      fromBlocks 1 (G * B) 0 1 := by
    simp [fromBlocks_transpose, Matrix.transpose_mul]
  rw [fromBlocks_eq_mul_fromBlocks_zero_mul D hB hC, ← hPt]
  exact ⟨(isometryEquivCongr hP _).trans (isometryEquivFromBlocks _ _)⟩

/-- **Haynsworth's inertia formula for generalized Schur complements.** Over a linearly ordered
field, if `A` is symmetric and `A G B = B`, then the positive and the negative index of the
quadratic form of `[[A, B], [Bᵀ, D]]` are the sums of those of `A` and of `D - Bᵀ G B`. -/
theorem sigPos_sigNeg_fromBlocks {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix m m K} {B : Matrix m n K} {D : Matrix n n K} {G : Matrix m m K} (hA : Aᵀ = A)
    (hB : A * G * B = B) :
    sigPos (fromBlocks A B Bᵀ D).toQuadraticForm' =
        sigPos A.toQuadraticForm' + sigPos (D - Bᵀ * G * B).toQuadraticForm' ∧
      sigNeg (fromBlocks A B Bᵀ D).toQuadraticForm' =
        sigNeg A.toQuadraticForm' + sigNeg (D - Bᵀ * G * B).toQuadraticForm' := by
  have h := toQuadraticForm'_fromBlocks_equivalent D hA hB
  rw [h.sigPos_eq, h.sigNeg_eq, QuadraticForm.sigPos_prod, QuadraticForm.sigNeg_prod]
  exact ⟨rfl, rfl⟩

end Inertia

end Matrix
