/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Observability
public import TauCeti.LinearAlgebra.Matrix.Hankel.Block
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Block Hankel matrices of Markov sequences

A discrete-time linear system `x (k + 1) = A x k + B u k`, `y k = C x k` responds to a unit input
pulse with its *Markov parameters* `C * A ^ k * B`, a sequence of `p × m` matrices. Realization
theory reads the state dimension of such systems off the block Hankel matrices
`TauCeti.blockHankelMatrix` of this sequence.

The basic fact is the factorization of the block Hankel matrices of a Markov sequence: with
`R_t = [B, A B, …, A ^ (t - 1) B]`, the *extended controllability matrix* of `(A, B)` with `t`
block columns, and `O_s = R_s(Aᵀ, Cᵀ)ᵀ`, which stacks `C, C A, …, C A ^ (s - 1)`, the block Hankel
matrix of `k ↦ C * A ^ k * B` is `O_s * R_t`, and that of the shifted sequence
`k ↦ C * A ^ (k + 1) * B` is `O_s * A * R_t`. Over a commutative semiring satisfying the
strong rank condition, this factorization bounds the rank by the state dimension, even with
infinitely many inputs or outputs.

## Main results

* `Matrix.transpose_extendedCtrbMatrix_mul_pow_mul_extendedCtrbMatrix`: the factorization
  `O_s * A ^ j * R_t` of the block Hankel matrix of `k ↦ C * A ^ (k + j) * B`, with the special
  cases `Matrix.transpose_extendedCtrbMatrix_mul_extendedCtrbMatrix` (`j = 0`) and
  `Matrix.transpose_extendedCtrbMatrix_mul_mul_extendedCtrbMatrix` (`j = 1`).
* `Matrix.rank_blockHankelMatrix_le_card`: the state dimension bounds the block Hankel rank
  over a commutative semiring satisfying the strong rank condition.
* `Matrix.isControllable_and_isObservable_of_rank_blockHankelMatrix`: equality at any pair
  of horizons implies controllability and observability over a field.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Texts in Applied Mathematics 6, Springer, 1998: Lemma 6.5.5, Corollary 6.5.6
  and equation (6.20) (p. 285).
-/

public section

namespace Matrix

variable {R : Type*} {m n p : Type*} [Fintype n] [DecidableEq n]

section CommSemiring

variable [CommSemiring R]

/-- **Factorization of block Hankel matrices.** The block Hankel matrix of the Markov sequence
`k ↦ C * A ^ (k + j) * B` is `O_s * A ^ j * R_t`, where `R_t = extendedCtrbMatrix A B t` and
`O_s = (extendedCtrbMatrix Aᵀ Cᵀ s)ᵀ` stacks `C, C A, …, C A ^ (s - 1)`. -/
theorem transpose_extendedCtrbMatrix_mul_pow_mul_extendedCtrbMatrix (A : Matrix n n R)
    (B : Matrix n m R) (C : Matrix p n R) (s t j : ℕ) :
    (extendedCtrbMatrix Aᵀ Cᵀ s)ᵀ * A ^ j * extendedCtrbMatrix A B t =
      TauCeti.blockHankelMatrix (fun k => C * A ^ (k + j) * B) s t := by
  ext ⟨k, a⟩ ⟨l, b⟩
  have hentry : ((extendedCtrbMatrix Aᵀ Cᵀ s)ᵀ * A ^ j * extendedCtrbMatrix A B t) (k, a) (l, b) =
      (C * A ^ (k : ℕ) * A ^ j * (A ^ (l : ℕ) * B)) a b := by
    simp only [Matrix.mul_apply, transpose_extendedCtrbMatrix_apply, extendedCtrbMatrix_apply]
  rw [hentry, TauCeti.blockHankelMatrix_apply, add_right_comm, pow_add, pow_add]
  simp only [Matrix.mul_assoc]

/-- The block Hankel matrix of the Markov sequence `k ↦ C * A ^ k * B` is `O_s * R_t`. -/
theorem transpose_extendedCtrbMatrix_mul_extendedCtrbMatrix (A : Matrix n n R)
    (B : Matrix n m R) (C : Matrix p n R) (s t : ℕ) :
    (extendedCtrbMatrix Aᵀ Cᵀ s)ᵀ * extendedCtrbMatrix A B t =
      TauCeti.blockHankelMatrix (fun k => C * A ^ k * B) s t := by
  simpa using transpose_extendedCtrbMatrix_mul_pow_mul_extendedCtrbMatrix A B C s t 0

/-- Shifting a Markov sequence inserts the state matrix into the factorization: the block Hankel
matrix of `k ↦ C * A ^ (k + 1) * B` is `O_s * A * R_t`. -/
theorem transpose_extendedCtrbMatrix_mul_mul_extendedCtrbMatrix (A : Matrix n n R)
    (B : Matrix n m R) (C : Matrix p n R) (s t : ℕ) :
    (extendedCtrbMatrix Aᵀ Cᵀ s)ᵀ * A * extendedCtrbMatrix A B t =
      TauCeti.blockHankelMatrix (fun k => C * A ^ (k + 1) * B) s t := by
  simpa using transpose_extendedCtrbMatrix_mul_pow_mul_extendedCtrbMatrix A B C s t 1

-- Unlike `rank_mul_le_left`, this only needs the inner index type to be finite.
omit [DecidableEq n] in
private theorem rank_mul_le_left_of_fintype [StrongRankCondition R]
    (X : Matrix p n R) (Y : Matrix n m R) : (X * Y).rank ≤ X.rank := by
  rw [← finrank_span_range_col (X * Y), ← finrank_range_mulVecLin X, span_col_mul,
    LinearMap.restrictScalars_self]
  exact Submodule.finrank_mono LinearMap.map_le_range

/-- Over a commutative semiring satisfying the strong rank condition, the block Hankel matrices
of `k ↦ C * A ^ k * B` have rank at most the state dimension. The input and output index types
may both be infinite. -/
theorem rank_blockHankelMatrix_le_card [StrongRankCondition R]
    (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R) (s t : ℕ) :
    (TauCeti.blockHankelMatrix (fun k => C * A ^ k * B) s t).rank ≤ Fintype.card n := by
  rw [← transpose_extendedCtrbMatrix_mul_extendedCtrbMatrix]
  exact (rank_mul_le_left_of_fintype _ _).trans (rank_le_card_width _)

end CommSemiring

/-- If even one block Hankel matrix has rank equal to the state dimension, then the
realization is controllable and observable. Neither a lower bound on the block horizons
nor finiteness of the output index type is needed. -/
theorem isControllable_and_isObservable_of_rank_blockHankelMatrix {K : Type*} [Field K]
    [Fintype m] {s t : ℕ} {A : Matrix n n K} {B : Matrix n m K} {C : Matrix p n K}
    (h : (TauCeti.blockHankelMatrix (fun k => C * A ^ k * B) s t).rank = Fintype.card n) :
    IsControllable A B ∧ IsObservable A C := by
  rw [← transpose_extendedCtrbMatrix_mul_extendedCtrbMatrix] at h
  refine ⟨isControllable_of_rank_extendedCtrbMatrix (t := t) ?_, ?_⟩
  · exact h.symm.le.trans (rank_mul_le_right _ _)
  have hO := rank_left_factor_eq h (L := (extendedCtrbMatrix Aᵀ Cᵀ s)ᵀ)
    (C := extendedCtrbMatrix A B t) rfl
  rw [isObservable_iff_free_outputs_eq_zero]
  intro x hx
  apply (rank_eq_card_iff_mulVec_injective _).mp hO
  rw [mulVec_zero]
  funext ⟨k, i⟩
  rw [transpose_extendedCtrbMatrix_mulVec, hx]
  rfl

end Matrix
