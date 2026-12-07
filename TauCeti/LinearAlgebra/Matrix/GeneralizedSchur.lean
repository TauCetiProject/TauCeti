/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.LinearMap.Range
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
row index of `C` and `D` need not be finite.

For a symmetric matrix `[[A, B], [Bᵀ, D]]` with `A G B = B`, take `Gᵀ` in the lower factor and
`G` in the upper factor. Then the two triangular factors are transposes of each other, so the
quadratic form of `M` is isometric to the product of the forms of `A` and of `D - Bᵀ G B`. Over
a linearly ordered field this gives Haynsworth's inertia formula: the positive and the negative
index of `M` are the sums of those of `A` and of `D - Bᵀ G B`.

## Main statements

* `Matrix.fromBlocks_eq_mul_fromBlocks_zero_mul`: the triangular factorization of a block matrix
  through a generalized Schur complement.
* `Matrix.rank_fromBlocks_zero₁₂_of_mul_mul_eq`: the rank of `[[A, 0], [C, D]]` when
  `C G A = C`.
* `Matrix.rank_fromBlocks_eq_add_rank_sub`: Guttman's rank formula.
* `Matrix.equivalent_toQuadraticForm'_fromBlocks`: the form of `[[A, B], [Bᵀ, D]]` is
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

/-- **Factorization through a generalized Schur complement.** If `A U = B` and `L A = C`, then
`[[A, B], [C, D]]` is the product of `[[1, 0], [L, 1]]`, `[[A, 0], [0, D - C U]]` and
`[[1, U], [0, 1]]`. For a square invertible `A`, `L = C ⅟A` and `U = ⅟A B` this is Mathlib's
`Matrix.fromBlocks_eq_of_invertible₁₁`. -/
theorem fromBlocks_eq_mul_fromBlocks_zero_mul (A : Matrix m p R) {B : Matrix m q R}
    {C : Matrix n p R} (D : Matrix n q R) {L : Matrix n m R} {U : Matrix p q R}
    (hU : A * U = B) (hL : L * A = C) :
    fromBlocks A B C D =
      fromBlocks 1 0 L 1 * fromBlocks A 0 0 (D - C * U) * fromBlocks 1 U 0 1 := by
  subst hU hL
  simp [fromBlocks_multiply, Matrix.mul_assoc]

end Factorization

section Rank

variable {K : Type*} [Field K]

/-- If `L A = C`, that is the rows of `C` are combinations of the rows of `A` with the
coefficients `L`, then `[[A, 0], [C, D]]` has rank `rank A + rank D`. The column indices `p` and
`q` and the row index `m` are finite; the row index `n` of `C` and `D` need not be finite. -/
theorem rank_fromBlocks_zero₁₂_of_mul_eq [Fintype m] [Finite p] [Finite q] (A : Matrix m p K)
    {C : Matrix n p K} (D : Matrix n q K) {L : Matrix n m K} (hL : L * A = C) :
    (fromBlocks A 0 C D).rank = A.rank + D.rank := by
  have := Fintype.ofFinite p
  have := Fintype.ofFinite q
  subst hL
  -- The row operation that adds `L` times the first block of rows to the second.
  let e : (m ⊕ n → K) ≃ₗ[K] (m ⊕ n → K) :=
    (LinearEquiv.sumArrowLequivProdArrow m n K K).trans
      (((LinearEquiv.refl K (m → K)).skewProd (LinearEquiv.refl K (n → K)) L.mulVecLin).trans
        (LinearEquiv.sumArrowLequivProdArrow m n K K).symm)
  have h : (fromBlocks A 0 (L * A) D).mulVecLin ∘ₗ LinearMap.id =
      e.toLinearMap ∘ₗ (fromBlocks A 0 0 D).mulVecLin := by
    have hfst (y : m ⊕ n → K) : (LinearEquiv.sumArrowLequivProdArrow m n K K y).1 = y ∘ Sum.inl :=
      funext fun a => LinearEquiv.sumArrowLequivProdArrow_apply_fst y a
    refine LinearMap.ext fun x => ?_
    ext (i | i) <;> simp [e, fromBlocks_mulVec, hfst, mulVec_mulVec, add_comm]
  rw [← finrank_range_mulVecLin,
    LinearMap.finrank_range_eq_of_comp_eq _ e Function.surjective_id h,
    finrank_range_mulVecLin, rank_fromBlocks_zero₁₂_zero₂₁]

/-- **Guttman's rank formula for generalized Schur complements**, with the block equations.
Over a field, if `A U = B` and `L A = C`, then the rank of `[[A, B], [C, D]]` is
`rank A + rank (D - C U)`. The indices `m`, `p` and `q` are finite; `n` need not be finite. -/
theorem rank_fromBlocks_eq_add_rank_sub_of_mul_eq [Fintype m] [Fintype p] [Finite q]
    (A : Matrix m p K) {B : Matrix m q K} {C : Matrix n p K} {D : Matrix n q K}
    {L : Matrix n m K} {U : Matrix p q K} (hU : A * U = B) (hL : L * A = C) :
    (fromBlocks A B C D).rank = A.rank + (D - C * U).rank := by
  classical
  have := Fintype.ofFinite q
  have h : fromBlocks A B C D = fromBlocks A 0 C (D - C * U) * fromBlocks 1 U 0 1 := by
    subst hU
    simp [fromBlocks_multiply]
  rw [h, rank_mul_eq_left_of_isUnit_det _ _ (by simp [det_fromBlocks_zero₂₁]),
    rank_fromBlocks_zero₁₂_of_mul_eq A _ hL]

/-- **Guttman's rank formula for generalized Schur complements.** Over a field, if
`A G B = B` and `C G A = C`, then the rank of `[[A, B], [C, D]]` is
`rank A + rank (D - C G B)`. The indices `m`, `p` and `q` are finite; `n` need not be finite.
For a square invertible `A` and `G = A⁻¹` this is Guttman's formula for the Schur complement
`D - C A⁻¹ B`. -/
theorem rank_fromBlocks_eq_add_rank_sub [Fintype m] [Fintype p] [Finite q]
    (A : Matrix m p K) {B : Matrix m q K} {C : Matrix n p K} {D : Matrix n q K}
    {G : Matrix p m K} (hB : A * G * B = B) (hC : C * G * A = C) :
    (fromBlocks A B C D).rank = A.rank + (D - C * G * B).rank := by
  rw [Matrix.mul_assoc C G B]
  exact rank_fromBlocks_eq_add_rank_sub_of_mul_eq A (by rw [← Matrix.mul_assoc, hB]) hC

end Rank

section Inertia

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- If `A` is symmetric and `A U = B`, then the quadratic form of `[[A, B], [Bᵀ, D]]` is
isometric to the product of the quadratic forms of `A` and of `D - Bᵀ U`. -/
theorem equivalent_toQuadraticForm'_fromBlocks [CommRing R] (A : Matrix m m R)
    {B : Matrix m n R} (D : Matrix n n R) {U : Matrix m n R} (hA : Aᵀ = A) (hU : A * U = B) :
    (fromBlocks A B Bᵀ D).toQuadraticForm'.Equivalent
      (A.toQuadraticForm'.prod (D - Bᵀ * U).toQuadraticForm') := by
  have hL : Uᵀ * A = Bᵀ := by rw [← hU, Matrix.transpose_mul, hA]
  have hP : IsUnit (fromBlocks 1 0 Uᵀ 1 : Matrix (m ⊕ n) (m ⊕ n) R).det := by
    simp [det_fromBlocks_zero₁₂]
  have hPt : (fromBlocks 1 0 Uᵀ 1 : Matrix (m ⊕ n) (m ⊕ n) R)ᵀ = fromBlocks 1 U 0 1 := by
    simp [fromBlocks_transpose]
  rw [fromBlocks_eq_mul_fromBlocks_zero_mul A D hU hL, ← hPt]
  exact ⟨(isometryEquivCongr hP _).trans (isometryEquivFromBlocks _ _)⟩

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
  have h := equivalent_toQuadraticForm'_fromBlocks A D hA hU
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

end Inertia

end Matrix
