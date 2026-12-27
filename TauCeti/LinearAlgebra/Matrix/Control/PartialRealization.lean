/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.BlockHankel
import TauCeti.LinearAlgebra.Matrix.Control.Observability
import TauCeti.LinearAlgebra.Matrix.Rank.Factorization

/-!
# Partial realization of Markov sequences

A prefix of `2 * n` matrices determines at most one Markov sequence realizable in at most
`n` states. To construct it, consider the block Hankel matrix `H` with `n` block rows and
columns. Suppose neither the next block row nor the next block column increases the rank.

Choose a state dimension `r` with `H.rank ≤ r ≤ n`. Only uniqueness needs the upper bound:
`TauCeti.exists_prefix_of_rank_stable` constructs a realization for every `r ≥ H.rank`.
Write an inner inverse as `S * L` through the `r` states and compress the shifted
Hankel matrix `H'` to `A = L * H' * S`. Rank stability ensures the same inner inverse works
across the two extended rectangles. Thus multiplying by `A` advances the compressed block
rows on the right and the compressed block columns on the left. Their products recover the
whole prefix, without using the unknown block at position `(n, n)`.

## Main results

* `TauCeti.markov_eq_of_forall_lt_add`: compare two realizations over a commutative ring
  one input column at a time, with no finiteness assumption on the input or output type.
* `TauCeti.exists_prefix_of_rank_stable`: realize the prefix over a field.
* `TauCeti.existsUnique_of_rank_blockHankelMatrix`: extend the prefix uniquely as a sequence
  realizable on `r` states.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998, Lemma 6.6.9.
-/

public section

open Matrix

namespace TauCeti

variable {K m p : Type*}

/-- Two matrix sequences realized on `n₁` and `n₂` states agree if their first `n₁ + n₂`
terms do. Apply finite observability to the block-diagonal system realizing the difference. -/
theorem markov_eq_of_forall_lt_add [CommRing K] {M₁ M₂ : ℕ → Matrix p m K} {n₁ n₂ : ℕ}
    (h₁ : ∃ (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₁) m K)
      (C : Matrix p (Fin n₁) K), ∀ k : ℕ, C * A ^ k * B = M₁ k)
    (h₂ : ∃ (A : Matrix (Fin n₂) (Fin n₂) K) (B : Matrix (Fin n₂) m K)
      (C : Matrix p (Fin n₂) K), ∀ k : ℕ, C * A ^ k * B = M₂ k)
    (h : ∀ k < n₁ + n₂, M₁ k = M₂ k) : M₁ = M₂ := by
  classical
  obtain ⟨A₁, B₁, C₁, e₁⟩ := h₁
  obtain ⟨A₂, B₂, C₂, e₂⟩ := h₂
  set A := fromBlocks A₁ 0 0 A₂
  set B := fromRows B₁ B₂
  set C := fromCols C₁ (-C₂)
  have hk : ∀ k, C * A ^ k * B = M₁ k - M₂ k := fun k => by
    simp [A, B, C, fromBlocks_diagonal_pow, fromCols_mul_fromBlocks, fromCols_mul_fromRows,
      ← e₁ k, ← e₂ k, sub_eq_add_neg]
  have hmem (j : m) : B.col j ∈ unobservableSubspace A C := by
    rw [unobservableSubspace_eq_iInf_fin_card, Submodule.mem_iInf]
    intro k
    rw [LinearMap.mem_ker, mulVecLin_apply, ← col_mul_eq_mulVec_col, hk,
      h k (by simpa using k.isLt), sub_self, col_zero, Pi.zero_apply]
  funext k
  rw [← sub_eq_zero, ← hk]
  refine col_injective <| funext fun j ↦ ?_
  rw [col_mul_eq_mulVec_col, (mem_unobservableSubspace.1 (hmem j)) k, col_zero, Pi.zero_apply]

variable [Field K] [Fintype m] [Fintype p] {n r : ℕ} {D : ℕ → Matrix p m K}

private def sampleRow (D : ℕ → Matrix p m K) (n i : ℕ) : Matrix p (Fin n × m) K :=
  of fun a y => D (i + y.1) a y.2

private def sampleCol (D : ℕ → Matrix p m K) (n j : ℕ) : Matrix (Fin n × p) m K :=
  of fun x b => D (x.1 + j) x.2 b

private theorem sampleRow_mul_mul_sampleCol
    (hr : (blockHankelMatrix D (n + 1) n).rank = (blockHankelMatrix D n n).rank)
    (hc : (blockHankelMatrix D n (n + 1)).rank = (blockHankelMatrix D n n).rank)
    {Z : Matrix (Fin n × m) (Fin n × p) K}
    (hz : blockHankelMatrix D n n * Z * blockHankelMatrix D n n = blockHankelMatrix D n n)
    {i j : ℕ} (h : i ≤ n ∧ j < n ∨ i < n ∧ j ≤ n) :
    sampleRow D n i * Z * sampleCol D n j = D (i + j) := by
  rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · have e := (blockHankelMatrix D (n + 1) n).mul_mul_eq_self_of_rank_submatrix_eq
      (H := blockHankelMatrix D n n) (f := fun x => (x.1.castSucc, x.2))
      (by ext ⟨i, a⟩ ⟨j, b⟩; simp) hr.symm hz
    ext a b
    simpa only [sampleRow, sampleCol, of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      blockHankelMatrix_apply] using
      congrFun (congrFun e (⟨i, Nat.lt_succ_of_le hi⟩, a)) (⟨j, hj⟩, b)
  · have ht := ((blockHankelMatrix D n (n + 1))ᵀ).mul_mul_eq_self_of_rank_submatrix_eq
      (H := (blockHankelMatrix D n n)ᵀ) (Z := Zᵀ) (f := fun y => (y.1.castSucc, y.2))
      (by ext ⟨i, a⟩ ⟨j, b⟩; simp [add_comm])
      (by rw [rank_transpose, rank_transpose, hc])
      (by simpa only [transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose hz)
    have e := congrArg Matrix.transpose ht
    simp only [transpose_mul, transpose_transpose] at e
    rw [Matrix.mul_assoc]
    ext a b
    simpa only [sampleRow, sampleCol, of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      blockHankelMatrix_apply] using
      congrFun (congrFun e (⟨i, hi⟩, a)) (⟨j, Nat.lt_succ_of_le hj⟩, b)

omit [Fintype m] [Fintype p] in
/-- A rank-stable block Hankel prefix has a realization on any number `r` of states at
least as large as the rank. The bound `r ≤ n` is needed only for uniqueness of the
infinite sequence. -/
theorem exists_prefix_of_rank_stable [Finite m] [Finite p]
    (hr : (blockHankelMatrix D (n + 1) n).rank = (blockHankelMatrix D n n).rank)
    (hc : (blockHankelMatrix D n (n + 1)).rank = (blockHankelMatrix D n n).rank)
    (hd : (blockHankelMatrix D n n).rank ≤ r) :
    ∃ (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) m K) (C : Matrix p (Fin r) K),
      ∀ k < 2 * n, C * A ^ k * B = D k := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite p
  obtain ⟨S, L, hz⟩ :=
    (blockHankelMatrix D n n).exists_innerInverse_factorization_of_rank_le hd
  let T := blockHankelMatrix (fun k => D (k + 1)) n n
  let A := L * T * S
  have hrow (i : ℕ) (hi : i < n) :
      sampleRow D n i * (S * L) * T = sampleRow D n (i + 1) := by
    ext a ⟨j, b⟩
    have e := sampleRow_mul_mul_sampleCol hr hc hz (i := i) (j := j.val + 1)
      (.inr ⟨hi, j.isLt⟩)
    simpa only [sampleRow, sampleCol, T, of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      blockHankelMatrix_apply, Nat.add_assoc, Nat.add_comm 1] using congrFun (congrFun e a) b
  have hcol (j : ℕ) (hj : j < n) :
      T * (S * L) * sampleCol D n j = sampleCol D n (j + 1) := by
    ext ⟨i, a⟩ b
    have e := sampleRow_mul_mul_sampleCol hr hc hz (i := i.val + 1) (j := j)
      (.inl ⟨i.isLt, hj⟩)
    simpa only [sampleRow, sampleCol, T, of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      blockHankelMatrix_apply, Nat.add_assoc, Nat.add_comm 1] using congrFun (congrFun e a) b
  have hC (i : ℕ) (hi : i ≤ n) : sampleRow D n 0 * S * A ^ i = sampleRow D n i * S := by
    induction i with
    | zero => rw [pow_zero, Matrix.mul_one]
    | succ i ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih (by omega), ← hrow i hi]
      simp only [A, Matrix.mul_assoc]
  have hB (j : ℕ) (hj : j ≤ n) : A ^ j * (L * sampleCol D n 0) = L * sampleCol D n j := by
    induction j with
    | zero => rw [pow_zero, Matrix.one_mul]
    | succ j ih =>
      rw [pow_succ', Matrix.mul_assoc, ih (by omega), ← hcol j hj]
      simp only [A, Matrix.mul_assoc]
  refine ⟨A, L * sampleCol D n 0, sampleRow D n 0 * S, fun k hk => ?_⟩
  obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j : ℕ, i < n ∧ j ≤ n ∧ k = i + j :=
    ⟨k - n, min k n, by omega, by omega, by omega⟩
  rw [pow_add, ← Matrix.mul_assoc _ (A ^ i), hC i hi.le, Matrix.mul_assoc, hB j hj,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ S, sampleRow_mul_mul_sampleCol hr hc hz
      (.inr ⟨hi, hj⟩)]

omit [Fintype m] [Fintype p] in
/-- **Partial realization.** If the block Hankel rank is at most `r ≤ n` and stays constant
on adding one block row or one block column, there is exactly one infinite extension of the
first `2 * n` terms realizable on `r` states. Uniqueness concerns the sequence, not the
realizing triple. -/
theorem existsUnique_of_rank_blockHankelMatrix [Finite m] [Finite p]
    (hd : (blockHankelMatrix D n n).rank ≤ r) (hn : r ≤ n)
    (hr : (blockHankelMatrix D (n + 1) n).rank = (blockHankelMatrix D n n).rank)
    (hc : (blockHankelMatrix D n (n + 1)).rank = (blockHankelMatrix D n n).rank) :
    ∃! M : ℕ → Matrix p m K, (∀ k < 2 * n, M k = D k) ∧
      ∃ (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) m K) (C : Matrix p (Fin r) K),
        ∀ k : ℕ, C * A ^ k * B = M k := by
  obtain ⟨A, B, C, he⟩ := exists_prefix_of_rank_stable hr hc hd
  refine ⟨fun k => C * A ^ k * B, ⟨he, A, B, C, fun _ => rfl⟩, ?_⟩
  rintro M ⟨hM, h⟩
  exact markov_eq_of_forall_lt_add (n₂ := r) h ⟨A, B, C, fun _ => rfl⟩
    fun k hk => (hM k (by omega)).trans (he k (by omega)).symm

end TauCeti
