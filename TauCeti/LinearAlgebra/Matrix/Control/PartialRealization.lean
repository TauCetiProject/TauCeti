/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hankel.Block
import TauCeti.LinearAlgebra.Matrix.Control.Observability
import TauCeti.LinearAlgebra.Matrix.Rank.Factorization

/-!
# Partial realization of Markov sequences

Given `s + t` matrices, form the block Hankel matrix `H` with `s` block rows and `t` block
columns. Suppose neither the next block row nor the next block column increases the rank.
Then `TauCeti.exists_mul_pow_mul_eq_of_rank_blockHankelMatrix` constructs a realization of
the prefix on any number `r` of states with `H.rank ≤ r`. If `2 * r ≤ s + t`, all such
realizations on `r` states give the same infinite sequence.

Write an inner inverse as `S * L` through the `r` states and compress the shifted
Hankel matrix `H'` to `A = L * H' * S`. Rank stability ensures the same inner inverse works
across the two extended rectangles. Thus multiplying by `A` advances the compressed block
rows on the right and the compressed block columns on the left. Their products recover the
whole prefix, without using the unknown block at position `(s, t)`.

## Main results

* `TauCeti.markov_eq_of_forall_lt_add`: compare two realizations over a commutative ring
  one input column at a time, with no finiteness assumption on the input or output type.
* `TauCeti.exists_mul_pow_mul_eq_of_rank_blockHankelMatrix`: realize the prefix over a field.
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

/-- Over a commutative ring, two realizations of dimensions `d₁` and `d₂` have identical
Markov parameters if the first `d₁ + d₂` agree. The input and output index types need
not be finite. -/
theorem markov_eq_of_forall_lt_add [CommRing K] {σ₁ : Type*} {σ₂ : Type*}
    [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₂] [DecidableEq σ₂]
    (A₁ : Matrix σ₁ σ₁ K) (B₁ : Matrix σ₁ m K) (C₁ : Matrix p σ₁ K)
    (A₂ : Matrix σ₂ σ₂ K) (B₂ : Matrix σ₂ m K) (C₂ : Matrix p σ₂ K)
    (h : ∀ k < Fintype.card σ₁ + Fintype.card σ₂, C₁ * A₁ ^ k * B₁ = C₂ * A₂ ^ k * B₂) :
    ∀ k : ℕ, C₁ * A₁ ^ k * B₁ = C₂ * A₂ ^ k * B₂ := by
  set A := fromBlocks A₁ 0 0 A₂
  set B := fromRows B₁ B₂
  set C := fromCols C₁ (-C₂)
  have hk (k : ℕ) : C * A ^ k * B = C₁ * A₁ ^ k * B₁ - C₂ * A₂ ^ k * B₂ := by
    simp [A, B, C, fromBlocks_diagonal_pow, fromCols_mul_fromBlocks, fromCols_mul_fromRows,
      sub_eq_add_neg]
  have hmem (j : m) : B.col j ∈ unobservableSubspace A C := by
    rw [unobservableSubspace_eq_iInf_fin_card, Submodule.mem_iInf]
    intro k
    rw [LinearMap.mem_ker, mulVecLin_apply, ← col_mul_eq_mulVec_col, hk,
      h k (by simpa using k.isLt), sub_self, col_zero, Pi.zero_apply]
  intro k
  rw [← sub_eq_zero, ← hk]
  refine col_injective <| funext fun j ↦ ?_
  rw [col_mul_eq_mulVec_col, (mem_unobservableSubspace.1 (hmem j)) k, col_zero, Pi.zero_apply]

variable [Field K] [Fintype m] [Fintype p] {s t r : ℕ} {D : ℕ → Matrix p m K}

private def sampleRow (D : ℕ → Matrix p m K) (n i : ℕ) : Matrix p (Fin n × m) K :=
  of fun a y => D (i + y.1) a y.2

private def sampleCol (D : ℕ → Matrix p m K) (n j : ℕ) : Matrix (Fin n × p) m K :=
  of fun x b => D (x.1 + j) x.2 b

private theorem sampleRow_mul_mul_sampleCol
    (hr : (blockHankelMatrix D (s + 1) t).rank = (blockHankelMatrix D s t).rank)
    (hc : (blockHankelMatrix D s (t + 1)).rank = (blockHankelMatrix D s t).rank)
    {Z : Matrix (Fin t × m) (Fin s × p) K}
    (hz : blockHankelMatrix D s t * Z * blockHankelMatrix D s t = blockHankelMatrix D s t)
    {i j : ℕ} (h : i ≤ s ∧ j < t ∨ i < s ∧ j ≤ t) :
    sampleRow D t i * Z * sampleCol D s j = D (i + j) := by
  rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · have e := (blockHankelMatrix D (s + 1) t).mul_mul_eq_self_of_rank_submatrix_eq
      (H := blockHankelMatrix D s t) (f := fun x => (x.1.castSucc, x.2))
      (by ext ⟨i, a⟩ ⟨j, b⟩; simp) hr.symm hz
    ext a b
    simpa only [sampleRow, sampleCol, of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      blockHankelMatrix_apply] using
      congrFun (congrFun e (⟨i, Nat.lt_succ_of_le hi⟩, a)) (⟨j, hj⟩, b)
  · have ht := ((blockHankelMatrix D s (t + 1))ᵀ).mul_mul_eq_self_of_rank_submatrix_eq
      (H := (blockHankelMatrix D s t)ᵀ) (Z := Zᵀ) (f := fun y => (y.1.castSucc, y.2))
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
/-- Suppose neither one-block extension of the `s` by `t` block Hankel matrix raises
its rank. Then the first `s + t` terms of the sequence admit a realization on any number
of states at least as large as the rank. -/
theorem exists_mul_pow_mul_eq_of_rank_blockHankelMatrix [Finite m] [Finite p]
    (hr : (blockHankelMatrix D (s + 1) t).rank = (blockHankelMatrix D s t).rank)
    (hc : (blockHankelMatrix D s (t + 1)).rank = (blockHankelMatrix D s t).rank)
    (hd : (blockHankelMatrix D s t).rank ≤ r) :
    ∃ (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) m K) (C : Matrix p (Fin r) K),
      ∀ k < s + t, C * A ^ k * B = D k := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite p
  obtain ⟨S, L, hz⟩ :=
    (blockHankelMatrix D s t).exists_mul_mul_mul_eq_self_of_rank_le hd
  let T := blockHankelMatrix (fun k => D (k + 1)) s t
  let A := L * T * S
  have hrow (i : ℕ) (hi : i < s) :
      sampleRow D t i * (S * L) * T = sampleRow D t (i + 1) := by
    ext a ⟨j, b⟩
    have e := sampleRow_mul_mul_sampleCol hr hc hz (i := i) (j := j.val + 1)
      (.inr ⟨hi, j.isLt⟩)
    simpa only [sampleRow, sampleCol, T, of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      blockHankelMatrix_apply, Nat.add_assoc, Nat.add_comm 1] using congrFun (congrFun e a) b
  have hcol (j : ℕ) (hj : j < t) :
      T * (S * L) * sampleCol D s j = sampleCol D s (j + 1) := by
    ext ⟨i, a⟩ b
    have e := sampleRow_mul_mul_sampleCol hr hc hz (i := i.val + 1) (j := j)
      (.inl ⟨i.isLt, hj⟩)
    simpa only [sampleRow, sampleCol, T, of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      blockHankelMatrix_apply, Nat.add_assoc, Nat.add_comm 1] using congrFun (congrFun e a) b
  have hC (i : ℕ) (hi : i ≤ s) : sampleRow D t 0 * S * A ^ i = sampleRow D t i * S := by
    induction i with
    | zero => rw [pow_zero, Matrix.mul_one]
    | succ i ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih (by omega), ← hrow i hi]
      simp only [A, Matrix.mul_assoc]
  have hB (j : ℕ) (hj : j ≤ t) : A ^ j * (L * sampleCol D s 0) = L * sampleCol D s j := by
    induction j with
    | zero => rw [pow_zero, Matrix.one_mul]
    | succ j ih =>
      rw [pow_succ', Matrix.mul_assoc, ih (by omega), ← hcol j hj]
      simp only [A, Matrix.mul_assoc]
  refine ⟨A, L * sampleCol D s 0, sampleRow D t 0 * S, fun k hk => ?_⟩
  obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j : ℕ, i ≤ s ∧ j ≤ t ∧ k = i + j :=
    ⟨min k s, k - s, min_le_right _ _, by omega, by omega⟩
  have h : i ≤ s ∧ j < t ∨ i < s ∧ j ≤ t := by omega
  rw [pow_add, ← Matrix.mul_assoc _ (A ^ i), hC i hi, Matrix.mul_assoc, hB j hj,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ S, sampleRow_mul_mul_sampleCol hr hc hz h]

omit [Fintype m] [Fintype p] in
/-- **Partial realization.** Suppose the `s` by `t` block Hankel matrix has rank at most `r`
and neither one-block extension raises its rank. If `2 * r ≤ s + t`, exactly one infinite
sequence realizable on `r` states agrees with the first `s + t` samples. The realizing
triple need not be unique. -/
theorem existsUnique_of_rank_blockHankelMatrix [Finite m] [Finite p]
    (hd : (blockHankelMatrix D s t).rank ≤ r) (hlen : 2 * r ≤ s + t)
    (hr : (blockHankelMatrix D (s + 1) t).rank = (blockHankelMatrix D s t).rank)
    (hc : (blockHankelMatrix D s (t + 1)).rank = (blockHankelMatrix D s t).rank) :
    ∃! M : ℕ → Matrix p m K, (∀ k < s + t, M k = D k) ∧
      ∃ (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) m K) (C : Matrix p (Fin r) K),
        ∀ k : ℕ, C * A ^ k * B = M k := by
  obtain ⟨A, B, C, he⟩ := exists_mul_pow_mul_eq_of_rank_blockHankelMatrix hr hc hd
  refine ⟨fun k => C * A ^ k * B, ⟨he, A, B, C, fun _ => rfl⟩, ?_⟩
  rintro M ⟨hM, A', B', C', h⟩
  funext k
  rw [← h k]
  refine markov_eq_of_forall_lt_add A' B' C' A B C ?_ k
  intro j hj
  rw [Fintype.card_fin] at hj
  rw [h j, hM j (by omega), he j (by omega)]

end TauCeti
