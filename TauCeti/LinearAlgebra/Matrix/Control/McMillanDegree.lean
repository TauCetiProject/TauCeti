/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.BlockHankel
public import TauCeti.LinearAlgebra.Matrix.Control.Observability
import TauCeti.LinearAlgebra.Matrix.Intertwining
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The McMillan degree as the rank of a block Hankel matrix

The McMillan degree of a Markov sequence is the least number of states in a realization.
Every block Hankel matrix has rank at most this degree. Once both block horizons reach the
degree, its rank is exactly the degree (`Matrix.rank_blockHankelMatrix_of_isLeast`).

A minimal realization must be controllable: choosing a basis of the reachable subspace
gives a realization on just that many states, with no need to extend the basis. Applying
the same argument to the transposed system gives observability. Conversely, for a
controllable and observable system the rank of a sufficiently large block Hankel matrix
rules out any smaller realization.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998, Theorem 27 and Corollaries 6.5.6–6.5.7.
-/

public section

open TauCeti Module

namespace Matrix

variable {K m n p : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype m]

/-- **Restriction to the reachable subspace.** Every Markov sequence can be realized on
as many states as the dimension of the reachable subspace of the given system. -/
theorem exists_mul_pow_mul_eq_finrank_reachableSubspace (A : Matrix n n K) (B : Matrix n m K)
    (C : Matrix p n K) :
    let d := finrank K (reachableSubspace A B)
    ∃ (U : Matrix (Fin d) (Fin d) K) (V : Matrix (Fin d) m K) (W : Matrix p (Fin d) K),
      ∀ k : ℕ, W * U ^ k * V = C * A ^ k * B := by
  obtain ⟨P, _, _, hP⟩ := (reachableSubspace A B).exists_matrix_mul_eq_one_range_mulVecLin_eq
  have hA (j) : (A * P).col j ∈ LinearMap.range P.mulVecLin := by
    rw [col_mul_eq_mulVec_col, hP]
    apply mulVec_mem_reachableSubspace_of_mem
    simpa only [hP] using col_mem_range_mulVecLin P j
  have hB (j) : B.col j ∈ LinearMap.range P.mulVecLin := by
    obtain ⟨v, hv⟩ := col_mem_range_mulVecLin B j
    rw [hP, ← hv]
    exact mulVec_mem_reachableSubspace v
  obtain ⟨U, hu⟩ := exists_mul_eq_of_range_le hA
  obtain ⟨V, hv⟩ := exists_mul_eq_of_range_le hB
  refine ⟨U, V, C * P, fun k => ?_⟩
  rw [Matrix.mul_assoc C P, ← pow_mul_eq_mul_pow_of_mul_eq_mul hu.symm k,
    Matrix.mul_assoc, Matrix.mul_assoc, hv, Matrix.mul_assoc]

private theorem isControllable_of_minimal {A : Matrix n n K} {B : Matrix n m K}
    {C : Matrix p n K}
    (hmin : ∀ (d : ℕ) (U : Matrix (Fin d) (Fin d) K) (V : Matrix (Fin d) m K)
      (W : Matrix p (Fin d) K), (∀ k : ℕ, W * U ^ k * V = C * A ^ k * B) → Fintype.card n ≤ d) :
    IsControllable A B := by
  obtain ⟨U, V, W, h⟩ := exists_mul_pow_mul_eq_finrank_reachableSubspace A B C
  rw [isControllable_iff_rank_ctrbMatrix]
  refine le_antisymm (rank_le_card_height _) ?_
  rw [rank_ctrbMatrix]
  exact hmin _ U V W h

variable [Finite p]

/-- A controllable and observable realization attains its state dimension as the rank of
every block Hankel matrix with enough block rows and block columns. -/
theorem IsControllable.rank_blockHankelMatrix {A : Matrix n n K} {B : Matrix n m K}
    {C : Matrix p n K} (hc : IsControllable A B) (ho : IsObservable A C)
    {s t : ℕ} (hs : Fintype.card n ≤ s) (ht : Fintype.card n ≤ t) :
    (blockHankelMatrix (fun k => C * A ^ k * B) s t).rank = Fintype.card n := by
  let := Fintype.ofFinite p
  rw [← transpose_extendedCtrbMatrix_mul_extendedCtrbMatrix,
    rank_mul_eq_right_of_rank_eq_card]
  · rw [rank_extendedCtrbMatrix A B ht, ← rank_ctrbMatrix]
    exact (isControllable_iff_rank_ctrbMatrix A B).mp hc
  · rw [rank_transpose, rank_extendedCtrbMatrix Aᵀ Cᵀ hs, ← rank_ctrbMatrix,
      ← isControllable_iff_rank_ctrbMatrix, ← isObservable_iff_isControllable_transpose]
    exact ho

/-- **Minimality criterion.** A realization has the least possible number of states
exactly when it is controllable and observable. -/
theorem isLeast_iff_isControllable_and_isObservable {M : ℕ → Matrix p m K} {r : ℕ}
    {A : Matrix (Fin r) (Fin r) K} {B : Matrix (Fin r) m K} {C : Matrix p (Fin r) K}
    (h : ∀ k : ℕ, C * A ^ k * B = M k) :
    IsLeast {d : ℕ | ∃ (U : Matrix (Fin d) (Fin d) K) (V : Matrix (Fin d) m K)
      (W : Matrix p (Fin d) K), ∀ k : ℕ, W * U ^ k * V = M k} r ↔
        IsControllable A B ∧ IsObservable A C := by
  let := Fintype.ofFinite p
  constructor
  · intro hm
    constructor
    · apply isControllable_of_minimal (C := C)
      intro d U V W h'
      rw [Fintype.card_fin]
      exact hm.2 ⟨U, V, W, fun k => (h' k).trans (h k)⟩
    · rw [isObservable_iff_isControllable_transpose]
      apply isControllable_of_minimal (C := Bᵀ)
      intro d U V W h'
      rw [Fintype.card_fin]
      refine hm.2 ⟨Uᵀ, Wᵀ, Vᵀ, fun k => Eq.trans ?_ (h k)⟩
      simpa only [transpose_mul, transpose_pow, transpose_transpose, Matrix.mul_assoc] using
        congrArg Matrix.transpose (h' k)
  · rintro ⟨hc, ho⟩
    refine ⟨⟨A, B, C, h⟩, ?_⟩
    rintro d ⟨U, V, W, h'⟩
    have he := hc.rank_blockHankelMatrix ho (Fintype.card_fin r).le (Fintype.card_fin r).le
    simp only [h, Fintype.card_fin] at he
    have hl := rank_blockHankelMatrix_le_card U V W r r
    simp only [h', Fintype.card_fin] at hl
    exact he.symm.le.trans hl

omit [Fintype m] in
/-- **The McMillan degree is the eventual Hankel rank.** If the least dimension of a
realization of `M` is `r`, every block Hankel matrix has rank at most `r`. Equality holds
as soon as each of the two block horizons reaches `r`. -/
theorem rank_blockHankelMatrix_of_isLeast [Finite m] {M : ℕ → Matrix p m K} {r : ℕ}
    (h : IsLeast {d : ℕ | ∃ (U : Matrix (Fin d) (Fin d) K) (V : Matrix (Fin d) m K)
      (W : Matrix p (Fin d) K), ∀ k : ℕ, W * U ^ k * V = M k} r) :
    (∀ s t : ℕ, (blockHankelMatrix M s t).rank ≤ r) ∧
      ∀ s t : ℕ, r ≤ s → r ≤ t → (blockHankelMatrix M s t).rank = r := by
  let := Fintype.ofFinite m
  obtain ⟨A, B, C, he⟩ := h.1
  obtain ⟨hc, ho⟩ := (isLeast_iff_isControllable_and_isObservable he).mp h
  constructor
  · intro s t
    simpa only [he, Fintype.card_fin] using rank_blockHankelMatrix_le_card A B C s t
  · intro s t hs ht
    rw [← Fintype.card_fin r] at hs ht
    simpa only [he, Fintype.card_fin] using hc.rank_blockHankelMatrix ho hs ht

end Matrix
