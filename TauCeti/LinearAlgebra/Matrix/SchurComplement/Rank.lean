/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Rank of generalized Schur complements

Let `M = [[A, B], [C, D]]` be a block matrix with `A U = B` and `L A = C`, for instance
`U = G B` and `L = C G` for a generalized inverse `G` of `A` (`A G A = A`) when the columns of
`B` lie in the column space of `A` and the rows of `C` in the row space of `A`. Over a field,
Guttman's rank formula `rank M = rank A + rank (D - C U)` holds. The column indices `p` and `q`
and the row index `m` of `A` are finite; the row index `n` of `C` and `D` need not be finite.

## Main statements

* `Matrix.rank_fromBlocks_zero₁₂_of_mul_eq`: the rank of `[[A, 0], [C, D]]` when `L A = C`.
* `Matrix.rank_fromBlocks_eq_add_rank_sub_of_mul_eq`: Guttman's rank formula with the block
  equations `A U = B` and `L A = C`.
* `Matrix.rank_fromBlocks_eq_add_rank_sub`: Guttman's rank formula with `A G B = B` and
  `C G A = C`.

## References

* G. P. H. Styan, *Schur complements and linear statistical models*, Proceedings of the First
  International Tampere Seminar on Linear Statistical Models and their Applications (1983),
  University of Tampere (1985), 37–75: (1.4)–(1.5) and (1.43)–(1.46).
-/

public section

namespace Matrix

variable {m n p q : Type*}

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

end Matrix
