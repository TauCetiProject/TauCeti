/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Basic

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Matrix mutation

Mutation in direction `k` is the operation on exchange matrices that underlies every cluster
exchange. For a matrix `B` over a linearly ordered ring, usually the integers, with rows `I` and
columns `K`, and an embedding `row : K ↪ I` of the mutable indices, the mutated matrix `B'` has
entries

* `B' i j = -B i j` if `i = row k` or `j = k`,
* `B' i j = B i j + [B i k]₊ * [B (row k) j]₊ - [-B i k]₊ * [-B (row k) j]₊` otherwise,

where `[a]₊ = max a 0`, written `a⁺` below, and `[-a]₊` is `a⁻`. The same formula is used on the
mutable and on the frozen rows; a square matrix is mutated along `Function.Embedding.refl K`.

This file defines the operation on plain matrices, proves that it is an involution and that it
commutes with negation, with passage to submatrices (in particular to the principal block and
along reindexing), and with block diagonal sums. Mutation also commutes with zero extension
of the frozen boundary and acts factorwise on amalgamations along shared frozen vertices.
It then shows that a skew-symmetrizer of a
square matrix is still one after mutation, so mutation acts on exchange matrices.

## Main definitions

* `TauCeti.matrixMutation row B k`: the mutation of the matrix `B` in direction `k`.
* `TauCeti.ExchangeMatrix.mutation`: mutation of an exchange matrix, keeping its symmetrizer.

## Main results

* `TauCeti.matrixMutation_matrixMutation`: mutating twice in the same direction is the
  identity. No hypothesis on the matrix is needed.
* `TauCeti.matrixMutation_submatrix`: mutation commutes with injective restriction and
  relabelling of rows and columns.
* `TauCeti.matrixMutation_fromBlocks_inl`, `TauCeti.matrixMutation_fromBlocks_inr`: mutation
  of a block diagonal matrix mutates one block and fixes the other.
* `Matrix.IsSkewSymmetrizer.matrixMutation_apply_of_row_nonneg_or_nonpos`: source or sink
  mutation reverses only incident entries.
* `TauCeti.matrixMutation_map`: mutation commutes with order-preserving ring homomorphisms, such
  as the cast from the integers to the rationals.
* `TauCeti.matrixMutation_apply_mem`, `TauCeti.forall_matrixMutation_refl_mem_iff`: mutation
  preserves membership of entries in a subring, such as integrality of rational entries, and in
  particular of the row and the column at a vertex.
* `Matrix.IsSkewSymmetrizer.matrixMutation`: a skew-symmetrizer of a square matrix is a
  skew-symmetrizer of each of its mutations.
* `TauCeti.ExchangeMatrix.mutation_mutation`: mutation of exchange matrices is an involution.
* `TauCeti.ExchangeMatrix.submatrix_mutation`, `TauCeti.ExchangeMatrix.principal_mutation`,
  `TauCeti.ExchangeMatrix.mutation_reindex`, `TauCeti.ExchangeMatrix.mutation_sum_inl`,
  `TauCeti.ExchangeMatrix.mutation_sum_inr`: the same compatibilities for exchange matrices.

* `TauCeti.ExchangeMatrix.mutation_extendFrozen`: mutation commutes with zero extension
  of the frozen boundary.
* `TauCeti.ExchangeMatrix.mutation_amalgamate`: mutation acts in its selected amalgamated
  factor and fixes the other factors.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, J. Amer. Math. Soc. 15 (2002),
  §4, for matrix mutation and its invariance properties.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007), §2,
  for the positive-part notation in the mutation formula.
* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double
  Bruhat cells*, Duke Math. J. 126 (2005), §1, for mutation of extended matrices.
-/

public section

open Matrix

namespace TauCeti

variable {I I' K K' I₁ I₂ K₁ K₂ R S : Type*}

section matrixMutation

variable [Ring R] [LinearOrder R] [DecidableEq I] [DecidableEq K] {row : K ↪ I} {B : Matrix I K R}
  {k : K}

/-- The *mutation* in direction `k` of a matrix `B` over a linearly ordered ring, whose columns
are indexed by the mutable indices `K` and whose rows are indexed by `I`, along the embedding
`row : K ↪ I` of the mutable indices: row `row k` and column `k` change sign, and every other
entry `B i j` gains `(B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻`. Exchange matrices
have integer entries; the full matrices of weighted ice quivers have rational ones. -/
def matrixMutation (row : K ↪ I) (B : Matrix I K R) (k : K) : Matrix I K R :=
  of fun i j ↦ if i = row k ∨ j = k then -B i j
    else B i j + (B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻

/-- The entries of a mutated matrix. -/
theorem matrixMutation_apply (i : I) (j : K) :
    matrixMutation row B k i j = if i = row k ∨ j = k then -B i j
      else B i j + (B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻ :=
  (rfl)

/-- Mutation in direction `k` negates the row `row k`. -/
@[simp]
theorem matrixMutation_apply_row (j : K) : matrixMutation row B k (row k) j = -B (row k) j := by
  simp [matrixMutation_apply]

/-- Mutation in direction `k` negates the column `k`. -/
@[simp]
theorem matrixMutation_apply_col (i : I) : matrixMutation row B k i k = -B i k := by
  simp [matrixMutation_apply]

/-- The entries of a mutated matrix away from the row and the column of the direction. -/
theorem matrixMutation_apply_of_ne {i : I} {j : K} (hi : i ≠ row k) (hj : j ≠ k) :
    matrixMutation row B k i j =
      B i j + (B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻ := by
  simp [matrixMutation_apply, hi, hj]

/-- The signed form of the entries of a mutated matrix away from the row and the column of the
direction: for either sign `ε = ±1`, the entry `B i j` gains
`(-ε * B i k)⁺ * B (row k) j + B i k * (ε * B (row k) j)⁺`. -/
theorem matrixMutation_apply_of_ne_eq_signed [IsOrderedAddMonoid R] {i : I} {j : K}
    (hi : i ≠ row k) (hj : j ≠ k) {ε : R} (hε : ε = 1 ∨ ε = -1) :
    matrixMutation row B k i j =
      B i j + (-ε * B i k)⁺ * B (row k) j + B i k * (ε * B (row k) j)⁺ := by
  rw [matrixMutation_apply_of_ne hi hj]
  have ha (c : R) : B i k * c = (B i k)⁺ * c - (B i k)⁻ * c := by
    rw [← sub_mul, posPart_sub_negPart]
  have hb (c : R) : c * B (row k) j = c * (B (row k) j)⁺ - c * (B (row k) j)⁻ := by
    rw [← mul_sub, posPart_sub_negPart]
  rcases hε with rfl | rfl
  · simp only [neg_mul, one_mul, posPart_neg]
    rw [ha, hb]
    abel
  · simp only [neg_neg, one_mul, neg_one_mul, posPart_neg]
    rw [ha, hb]
    abel

/-- Mutation in direction `k` fixes every row, other than `row k`, whose entry in column `k`
vanishes. -/
theorem matrixMutation_apply_of_apply_col_eq_zero {i : I} (hi : i ≠ row k) (h : B i k = 0)
    (j : K) : matrixMutation row B k i j = B i j := by
  obtain rfl | hj := eq_or_ne j k
  · simp [h]
  · simp [matrixMutation_apply_of_ne hi hj, h]

/-- Mutation in direction `k` fixes every column, other than `k`, whose entry in row `row k`
vanishes. -/
theorem matrixMutation_apply_of_apply_row_eq_zero {j : K} (hj : j ≠ k) (h : B (row k) j = 0)
    (i : I) : matrixMutation row B k i j = B i j := by
  obtain rfl | hi := eq_or_ne i (row k)
  · simp [h]
  · simp [matrixMutation_apply_of_ne hi hj, h]

/-- Mutating twice in the same direction gives back the original matrix. -/
@[simp]
theorem matrixMutation_matrixMutation (row : K ↪ I) (B : Matrix I K R) (k : K) :
    matrixMutation row (matrixMutation row B k) k = B := by
  ext i j
  by_cases hi : i = row k
  · simp [hi]
  by_cases hj : j = k
  · simp [hj]
  simp only [matrixMutation_apply_of_ne hi hj, matrixMutation_apply_row,
    matrixMutation_apply_col, posPart_neg, negPart_neg]
  abel

/-- Mutation in a fixed direction is an involution. -/
theorem matrixMutation_involutive (row : K ↪ I) (k : K) :
    Function.Involutive fun B : Matrix I K R ↦ matrixMutation row B k :=
  fun B ↦ matrixMutation_matrixMutation row B k

/-- Mutations in two directions with zero entries between them commute, for any rectangular
integer matrix, including matrices with nonzero diagonal. -/
theorem matrixMutation_matrixMutation_comm (row : K ↪ I) (B : Matrix I K ℤ) (k l : K)
    (hkl : B (row k) l = 0) (hlk : B (row l) k = 0) :
    matrixMutation row (matrixMutation row B k) l =
      matrixMutation row (matrixMutation row B l) k := by
  by_cases h : k = l
  · subst l
    rfl
  have hrow : row k ≠ row l := row.injective.ne h
  have rk (j : K) : matrixMutation row B l (row k) j = B (row k) j :=
    matrixMutation_apply_of_apply_col_eq_zero hrow hkl j
  have ck (i : I) : matrixMutation row B l i k = B i k :=
    matrixMutation_apply_of_apply_row_eq_zero h hlk i
  have rl (j : K) : matrixMutation row B k (row l) j = B (row l) j :=
    matrixMutation_apply_of_apply_col_eq_zero (Ne.symm hrow) hlk j
  have cl (i : I) : matrixMutation row B k i l = B i l :=
    matrixMutation_apply_of_apply_row_eq_zero (Ne.symm h) hkl i
  ext i j
  conv_lhs => rw [matrixMutation_apply]
  conv_rhs => rw [matrixMutation_apply]
  simp only [rk, ck, rl, cl]
  by_cases hik : i = row k
  · subst i
    by_cases hj : j = l <;> simp [matrixMutation_apply, hrow, hkl, hj]
  by_cases hil : i = row l
  · subst i
    by_cases hj : j = k <;> simp [matrixMutation_apply, Ne.symm hrow, hlk, hj]
  by_cases hjk : j = k
  · subst j
    simp [matrixMutation_apply, h, hik, hil, hlk]
  by_cases hjl : j = l
  · subst j
    simp [matrixMutation_apply, Ne.symm h, hik, hil, hkl]
  simp only [hik, hil, hjk, hjl, false_or, ite_false]
  rw [matrixMutation_apply_of_ne hik hjk, matrixMutation_apply_of_ne hil hjl]
  ring

/-- Mutation commutes with negation of the matrix. -/
@[simp]
theorem matrixMutation_neg (row : K ↪ I) (B : Matrix I K R) (k : K) :
    matrixMutation row (-B) k = -matrixMutation row B k := by
  ext i j
  by_cases hi : i = row k
  · simp [hi]
  by_cases hj : j = k
  · simp [hj]
  simp only [matrixMutation_apply_of_ne hi hj, Matrix.neg_apply, posPart_neg, negPart_neg]
  abel

/-- Mutation commutes with injective restriction and relabelling of the rows and columns, along
maps compatible with the mutable embeddings. -/
theorem matrixMutation_submatrix [DecidableEq I'] [DecidableEq K'] {row' : K' ↪ I'}
    {f : I' → I} {g : K' → K} (hf : Function.Injective f)
    (h : ∀ k, f (row' k) = row (g k)) (B : Matrix I K R) (k : K') :
    matrixMutation row' (B.submatrix f g) k = (matrixMutation row B (g k)).submatrix f g := by
  have hg : Function.Injective g := fun _ _ hk ↦
    row'.injective (hf (by rw [h, h, hk]))
  ext i j
  have hi : i = row' k ↔ f i = row (g k) := by rw [← h, hf.eq_iff]
  simp only [matrixMutation_apply, submatrix_apply, h, hi, hg.eq_iff]

/-- Mutation commutes with passage to the principal block: the principal block of the mutated
matrix is the mutation of the principal block as a square matrix. -/
theorem matrixMutation_refl_submatrix_row (row : K ↪ I) (B : Matrix I K R) (k : K) :
    matrixMutation (Function.Embedding.refl K) (B.submatrix row id) k =
      (matrixMutation row B k).submatrix row id :=
  matrixMutation_submatrix row.injective (fun _ ↦ rfl) B k

/-- A mutated column is supported on the union of its old support and the old support of
the mutation column. No skew-symmetrizability hypothesis is needed. -/
theorem support_matrixMutation_subset (row : K ↪ I) (B : Matrix I K R) (k l : K) :
    (Function.support fun i ↦ matrixMutation row B k i l) ⊆
      (Function.support fun i ↦ B i l) ∪ Function.support fun i ↦ B i k := by
  intro i hi
  by_contra h
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
  exact hi (by simp [matrixMutation_apply, h.1, h.2])

/-- A row vanishes after matrix mutation exactly when it vanished before mutation. -/
@[simp]
theorem matrixMutation_row_eq_zero_iff (row : K ↪ I) (B : Matrix I K R) (k : K) (i : I) :
    (∀ l, matrixMutation row B k i l = 0) ↔ ∀ l, B i l = 0 := by
  have hz (C : Matrix I K R) (h : ∀ l, C i l = 0) :
      ∀ l, matrixMutation row C k i l = 0 := by
    intro l
    simp [matrixMutation_apply, h]
  exact ⟨fun h ↦ by simpa using hz (matrixMutation row B k) h, hz B⟩

/-- No finite sequence of matrix mutations creates or removes a nonzero row. -/
@[simp]
theorem foldl_matrixMutation_row_eq_zero_iff (row : K ↪ I) (B : Matrix I K R)
    (w : List K) (i : I) :
    (∀ l, w.foldl (matrixMutation row) B i l = 0) ↔ ∀ l, B i l = 0 := by
  induction w generalizing B with
  | nil => rfl
  | cons k w ih =>
    simpa only [List.foldl_cons] using
      (ih (matrixMutation row B k)).trans (matrixMutation_row_eq_zero_iff row B k i)

/-- Mutation commutes with applying an order-preserving ring homomorphism to the entries. For
the cast `ℤ → ℚ`, this says that mutating an integer matrix and then viewing it as a rational
matrix is the same as mutating the rational matrix. -/
theorem matrixMutation_map [Ring S] [LinearOrder S] (f : R →+* S) (hf : Monotone f)
    (B : Matrix I K R) (k : K) :
    matrixMutation row (B.map f) k = (matrixMutation row B k).map f := by
  have hpos (a : R) : (f a)⁺ = f a⁺ := by
    rw [posPart_def, posPart_def, hf.map_max, map_zero]
  have hneg (a : R) : (f a)⁻ = f a⁻ := by
    rw [negPart_def, negPart_def, hf.map_max, map_neg, map_zero]
  ext i j
  simp only [matrixMutation_apply, map_apply, hpos, hneg]
  split_ifs <;> simp

/-- A mutated entry lies in a subring if the entry and the two entries of the mutation row and
column that it involves do. For the integers in the rationals, this says that a mutated entry
is an integer when these three entries are. -/
theorem matrixMutation_apply_mem {T : Type*} [SetLike T R] [SubringClass T R] {t : T} {i : I}
    {j : K} (hij : B i j ∈ t) (hik : B i k ∈ t) (hkj : B (row k) j ∈ t) :
    matrixMutation row B k i j ∈ t := by
  have hpos {a : R} (ha : a ∈ t) : a⁺ ∈ t := by
    rw [posPart_def]
    rcases max_choice a 0 with h | h <;> rw [h]
    exacts [ha, zero_mem t]
  have hneg {a : R} (ha : a ∈ t) : a⁻ ∈ t := by
    rw [← posPart_neg]
    exact hpos (neg_mem ha)
  rw [matrixMutation_apply]
  split_ifs
  · exact neg_mem hij
  · exact sub_mem (add_mem hij (mul_mem (hpos hik) (hpos hkj)))
      (mul_mem (hneg hik) (hneg hkj))

end matrixMutation

section fromBlocks

variable [Ring R] [LinearOrder R] [DecidableEq I₁] [DecidableEq I₂] [DecidableEq K₁]
  [DecidableEq K₂] (row₁ : K₁ ↪ I₁) (row₂ : K₂ ↪ I₂) (B₁ : Matrix I₁ K₁ R) (B₂ : Matrix I₂ K₂ R)

/-- Mutating a block diagonal matrix in a direction of the first block mutates the first block
and fixes the second. -/
@[simp]
theorem matrixMutation_fromBlocks_inl (k : K₁) :
    matrixMutation (row₁.sumMap row₂) (fromBlocks B₁ 0 0 B₂) (Sum.inl k) =
      fromBlocks (matrixMutation row₁ B₁ k) 0 0 B₂ := by
  ext (i | i) (j | j)
  · simp [matrixMutation_apply]
  · rw [matrixMutation_apply_of_apply_row_eq_zero (by simp) (by simp)]
    simp
  · rw [matrixMutation_apply_of_apply_col_eq_zero (by simp) (by simp)]
    simp
  · rw [matrixMutation_apply_of_apply_col_eq_zero (by simp) (by simp)]
    simp

/-- Mutating a block diagonal matrix in a direction of the second block mutates the second block
and fixes the first. -/
@[simp]
theorem matrixMutation_fromBlocks_inr (k : K₂) :
    matrixMutation (row₁.sumMap row₂) (fromBlocks B₁ 0 0 B₂) (Sum.inr k) =
      fromBlocks B₁ 0 0 (matrixMutation row₂ B₂ k) := by
  ext (i | i) (j | j)
  · rw [matrixMutation_apply_of_apply_col_eq_zero (by simp) (by simp)]
    simp
  · rw [matrixMutation_apply_of_apply_col_eq_zero (by simp) (by simp)]
    simp
  · rw [matrixMutation_apply_of_apply_row_eq_zero (by simp) (by simp)]
    simp
  · simp [matrixMutation_apply]

end fromBlocks

section square

variable [Ring R] [LinearOrder R] [DecidableEq K] {B : Matrix K K R} {k : K}

/-- Mutation of a square matrix in direction `k` negates the row `k`. This is
`TauCeti.matrixMutation_apply_row` along `Function.Embedding.refl K`, in the form `simp` can
use: there the row index is `k` itself and no longer has the shape `row k`. -/
@[simp]
theorem matrixMutation_refl_apply_row (B : Matrix K K R) (k j : K) :
    matrixMutation (Function.Embedding.refl K) B k k j = -B k j :=
  matrixMutation_apply_row j

/-- The entries of a mutated square matrix away from the row and the column of the direction.
This is `TauCeti.matrixMutation_apply_of_ne` along `Function.Embedding.refl K`, stated with the
row index `k` itself. -/
theorem matrixMutation_refl_apply_of_ne {i j : K} (hi : i ≠ k) (hj : j ≠ k) :
    matrixMutation (Function.Embedding.refl K) B k i j =
      B i j + (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ :=
  matrixMutation_apply_of_ne hi hj

end square

section sourceSink

variable [Ring R] [LinearOrder R] [IsStrictOrderedRing R] [DecidableEq K] {B : Matrix K K R}
  {s : K → R}

/-- Away from its incident row and column, mutation at a nonnegative row fixes entries. -/
theorem _root_.Matrix.IsSkewSymmetrizer.matrixMutation_apply_of_row_nonneg
    (h : B.IsSkewSymmetrizer s) {k i j : K}
    (hk : ∀ l, 0 ≤ B k l) (hi : i ≠ k) (hj : j ≠ k) :
    TauCeti.matrixMutation (Function.Embedding.refl K) B k i j = B i j := by
  have hcol : B i k ≤ 0 := by
    exact le_of_not_gt fun hi ↦ (not_lt_of_ge (hk i)) (h.apply_pos_iff.mp hi)
  rw [TauCeti.matrixMutation_apply_of_ne hi hj]
  simp [posPart_eq_zero.mpr hcol, negPart_eq_zero.mpr (hk j)]

/-- Source or sink mutation only reverses the incident entries. -/
theorem _root_.Matrix.IsSkewSymmetrizer.matrixMutation_apply_of_row_nonneg_or_nonpos
    (h : B.IsSkewSymmetrizer s) (k i j : K)
    (hk : (∀ l, 0 ≤ B k l) ∨ ∀ l, B k l ≤ 0) :
    TauCeti.matrixMutation (Function.Embedding.refl K) B k i j =
      if i = k ∨ j = k then -B i j else B i j := by
  split_ifs with hij
  · simp [TauCeti.matrixMutation_apply, hij]
  · obtain ⟨hi, hj⟩ := not_or.mp hij
    rcases hk with hk | hk
    · exact h.matrixMutation_apply_of_row_nonneg hk hi hj
    · have hneg : ∀ l, 0 ≤ (-B) k l := fun l ↦ neg_nonneg.mpr (hk l)
      have heq := h.neg.matrixMutation_apply_of_row_nonneg hneg hi hj
      simpa only [TauCeti.matrixMutation_neg, Matrix.neg_apply, neg_inj] using heq

end sourceSink

section square

variable [Ring R] [LinearOrder R] [DecidableEq K] {B : Matrix K K R} {k : K}

/-- The row and the column of the mutation of a square matrix at a vertex `i` lie in a subring,
provided those of the matrix at `i` and at the direction `k` do. Mutation reverses itself, so
this is an equivalence once the row and the column at `k` lie in the subring. -/
theorem forall_matrixMutation_refl_mem_iff {T : Type*} [SetLike T R] [SubringClass T R] {t : T}
    (hk : ∀ j, B k j ∈ t ∧ B j k ∈ t) (i : K) :
    (∀ j, matrixMutation (Function.Embedding.refl K) B k i j ∈ t ∧
      matrixMutation (Function.Embedding.refl K) B k j i ∈ t) ↔ ∀ j, B i j ∈ t ∧ B j i ∈ t := by
  have H (C : Matrix K K R) (hk : ∀ j, C k j ∈ t ∧ C j k ∈ t) (hi : ∀ j, C i j ∈ t ∧ C j i ∈ t)
      (j : K) : matrixMutation (Function.Embedding.refl K) C k i j ∈ t ∧
        matrixMutation (Function.Embedding.refl K) C k j i ∈ t :=
    ⟨matrixMutation_apply_mem (hi j).1 (hk i).2 (hk j).1,
      matrixMutation_apply_mem (hi j).2 (hk j).2 (hk i).1⟩
  refine ⟨fun hi j ↦ ?_, H B hk⟩
  simpa using H _ (fun j ↦ by simpa using hk j) hi j

end square

section skewSymmetrizer

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [DecidableEq K] {B : Matrix K K R}
  {s : K → R}

/-- A skew-symmetrizer of a square matrix is a skew-symmetrizer of each of its mutations. -/
protected theorem _root_.Matrix.IsSkewSymmetrizer.matrixMutation (h : B.IsSkewSymmetrizer s)
    (k : K) : (matrixMutation (Function.Embedding.refl K) B k).IsSkewSymmetrizer s where
  pos := h.pos
  mul_apply i j := by
    obtain rfl | hi := eq_or_ne i k
    · rw [matrixMutation_refl_apply_row, matrixMutation_apply_col]
      linear_combination -h.mul_apply i j
    obtain rfl | hj := eq_or_ne j k
    · rw [matrixMutation_refl_apply_row, matrixMutation_apply_col]
      linear_combination -h.mul_apply i j
    rw [matrixMutation_refl_apply_of_ne hi hj, matrixMutation_refl_apply_of_ne hj hi]
    linear_combination h.mul_apply i j + (B k j)⁺ * h.mul_posPart i k -
      (B k j)⁻ * h.mul_negPart i k + (B k i)⁻ * h.mul_posPart k j -
      (B k i)⁺ * h.mul_negPart k j

/-- A single matrix mutation preserves skew-symmetrizability. -/
protected theorem _root_.Matrix.IsSkewSymmetrizable.matrixMutation (h : B.IsSkewSymmetrizable)
    (k : K) : (matrixMutation (Function.Embedding.refl K) B k).IsSkewSymmetrizable :=
  ((isSkewSymmetrizable_iff.mp h).choose_spec.matrixMutation k).isSkewSymmetrizable

end skewSymmetrizer

/-- Matrix mutation preserves skew-symmetry of the principal block of a rectangular matrix. -/
theorem matrixMutation_skew [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [DecidableEq I]
    [DecidableEq K] {row : K ↪ I} {B : Matrix I K R}
    (hB : ∀ i j, B (row i) j = -B (row j) i) (k : K) :
    ∀ i j, matrixMutation row B k (row i) j = -matrixMutation row B k (row j) i := by
  have hs : (B.submatrix row id).IsSkewSymmetrizer (fun _ ↦ 1) :=
    ⟨fun _ ↦ zero_lt_one, fun i j ↦ by simpa using hB i j⟩
  have hm := hs.matrixMutation k
  rw [matrixMutation_refl_submatrix_row] at hm
  intro i j
  simpa using hm.mul_apply i j

/-- The matrix with rows `(0, 1)` and `(-2, 0)` is negated by mutation in its first direction. -/
example :
    matrixMutation (Function.Embedding.refl (Fin 2)) !![(0 : ℤ), 1; -2, 0] 0 =
      -!![0, 1; -2, 0] := by
  decide

/-- Mutating the extended matrix with the single column `(0, 1)`, whose first row is mutable,
changes the sign of the frozen row. -/
example : matrixMutation (Fin.castSuccEmb (n := 1)) !![(0 : ℤ); 1] 0 = !![0; -1] := by
  decide

namespace ExchangeMatrix

variable [DecidableEq I] [DecidableEq K] {row : K ↪ I} (B : ExchangeMatrix row)

/-- The *mutation* of an exchange matrix in direction `k`: the underlying matrix is mutated and
the symmetrizer is kept. -/
def mutation (k : K) : ExchangeMatrix row where
  matrix := matrixMutation row B.matrix k
  symmetrizer := B.symmetrizer
  isSkewSymmetrizer := by
    rw [← matrixMutation_refl_submatrix_row]
    exact B.isSkewSymmetrizer.matrixMutation k

@[simp]
theorem mutation_matrix (k : K) : (B.mutation k).matrix = matrixMutation row B.matrix k :=
  (rfl)

@[simp]
theorem mutation_symmetrizer (k : K) : (B.mutation k).symmetrizer = B.symmetrizer :=
  (rfl)

/-- Taking the underlying matrix commutes with a finite sequence of mutations. -/
@[simp]
theorem foldl_mutation_matrix (w : List K) :
    (w.foldl (fun C k ↦ C.mutation k) B).matrix = w.foldl (matrixMutation row) B.matrix :=
  (List.foldl_hom (fun C : ExchangeMatrix row ↦ C.matrix)
    (l := w) (init := B) (fun _ _ ↦ rfl)).symm

/-- Finite mutation sequences retain the chosen principal symmetrizer. -/
@[simp]
theorem foldl_mutation_symmetrizer (w : List K) :
    (w.foldl (fun C k ↦ C.mutation k) B).symmetrizer = B.symmetrizer := by
  induction w generalizing B with
  | nil => rfl
  | cons k w ih => simpa only [List.foldl_cons, mutation_symmetrizer] using ih (B.mutation k)

/-- A row of an exchange matrix vanishes after mutation exactly when it vanished before. -/
theorem mutation_row_eq_zero_iff (k : K) (i : I) :
    (∀ l, (B.mutation k).matrix i l = 0) ↔ ∀ l, B.matrix i l = 0 := by
  simpa only [mutation_matrix] using matrixMutation_row_eq_zero_iff row B.matrix k i

/-- Finite mutation sequences preserve and reflect zero rows of arbitrary exchange matrices.
The simp normal form is supplied by `foldl_mutation_matrix` and the raw matrix row-zero law. -/
theorem foldl_mutation_row_eq_zero_iff (w : List K) (i : I) :
    (∀ l, (w.foldl (fun C k ↦ C.mutation k) B).matrix i l = 0) ↔
      ∀ l, B.matrix i l = 0 := by
  simpa only [foldl_mutation_matrix] using foldl_matrixMutation_row_eq_zero_iff row B.matrix w i

/-- Mutating an exchange matrix twice in the same direction gives back the original exchange
matrix. -/
@[simp]
theorem mutation_mutation (k : K) : (B.mutation k).mutation k = B := by
  ext : 1 <;> simp

/-- Mutation of exchange matrices in a fixed direction is an involution. -/
theorem mutation_involutive (k : K) :
    Function.Involutive fun B : ExchangeMatrix row ↦ B.mutation k :=
  fun B ↦ B.mutation_mutation k

/-- Mutations at nonadjacent mutable indices commute. A single zero entry suffices because
the principal block is skew-symmetrizable. -/
theorem mutation_mutation_comm {row : K ↪ I} (B : ExchangeMatrix row) (k l : K)
    (hkl : B.matrix (row k) l = 0) : (B.mutation k).mutation l = (B.mutation l).mutation k := by
  ext : 1
  · simp only [mutation_matrix]
    exact matrixMutation_matrixMutation_comm row B.matrix k l hkl
      ((B.isSkewSymmetrizer.apply_eq_zero_iff).mp hkl)
  · simp

/-- Mutation of exchange matrices commutes with injective restriction and relabelling of the
rows and columns. -/
theorem submatrix_mutation [DecidableEq I'] [DecidableEq K'] {row' : K' ↪ I'} {f : I' → I}
    {g : K' → K} (hf : Function.Injective f)
    (h : ∀ k, f (row' k) = row (g k)) (k : K') :
    (B.mutation (g k)).submatrix f g h = (B.submatrix f g h).mutation k := by
  ext : 1
  · simp [matrixMutation_submatrix hf h]
  · simp

/-- Mutation commutes with passage to the principal block. -/
@[simp]
theorem principal_mutation (k : K) : (B.mutation k).principal = B.principal.mutation k := by
  ext : 1 <;> simp [matrixMutation_refl_submatrix_row]

/-- Mutation of exchange matrices commutes with reindexing. -/
theorem mutation_reindex [DecidableEq I'] [DecidableEq K'] {row' : K' ↪ I'} (eI : I ≃ I')
    (eK : K ≃ K') (h : ∀ k, eI (row k) = row' (eK k)) (k : K) :
    (reindex eI eK h B).mutation (eK k) = reindex eI eK h (B.mutation k) := by
  have h' (k : K') : eI.symm (row' k) = row (eK.symm k) := by simp [Equiv.symm_apply_eq, h]
  ext : 1
  · simp [matrixMutation_submatrix eI.symm.injective h']
  · simp

section sum

variable [DecidableEq I₁] [DecidableEq I₂] [DecidableEq K₁] [DecidableEq K₂] {row₁ : K₁ ↪ I₁}
  {row₂ : K₂ ↪ I₂} (B₁ : ExchangeMatrix row₁) (B₂ : ExchangeMatrix row₂)

/-- Mutating a block diagonal sum in a direction of the first summand mutates the first summand
and fixes the second. -/
@[simp]
theorem mutation_sum_inl (k : K₁) : (B₁.sum B₂).mutation (Sum.inl k) = (B₁.mutation k).sum B₂ := by
  ext : 1 <;> simp

/-- Mutating a block diagonal sum in a direction of the second summand mutates the second
summand and fixes the first. -/
@[simp]
theorem mutation_sum_inr (k : K₂) : (B₁.sum B₂).mutation (Sum.inr k) = B₁.sum (B₂.mutation k) := by
  ext : 1 <;> simp

end sum

section FrozenExtension

variable {J F : Type*} [DecidableEq J] [DecidableEq F]

/-- Mutation commutes with extending the frozen boundary by zero: original rows mutate as
before, and added frozen rows remain zero. -/
@[simp] theorem mutation_extendFrozen
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) (e : J ↪ F) (k : K) :
    (B.extendFrozen e).mutation k = (B.mutation k).extendFrozen e := by
  classical
  ext : 1
  · ext (i | f) j
    · simp [mutation_matrix, matrixMutation_apply]
    · by_cases hf : f ∈ Set.range e
      · obtain ⟨f, rfl⟩ := hf
        simp [mutation_matrix, matrixMutation_apply]
      · simp [mutation_matrix, matrixMutation_apply, hf]
  · simp

end FrozenExtension

section Amalgamation

variable {A F : Type*} {M L : A → Type*} [DecidableEq A]
  [DecidableEq F] [∀ a, DecidableEq (M a)]
variable (e : ∀ a, L a ↪ F)
  (Bs : ∀ a, ExchangeMatrix (Function.Embedding.inl : M a ↪ M a ⊕ L a))

/-- Mutation replaces the selected factor by its mutation, leaves every other factor's
columns unchanged, and retains one row per common frozen vertex. -/
@[simp] theorem mutation_amalgamate (a : A) [DecidableEq (L a)] (k : M a) :
    (amalgamate e Bs).mutation ⟨a, k⟩ =
      amalgamate e (Function.update Bs a ((Bs a).mutation k)) := by
  have hf : Function.Injective (Sum.map (Sigma.mk (β := M) a) (id : F → F)) :=
    (sigma_mk_injective (β := M)).sumMap Function.injective_id
  have hr : ((amalgamate e Bs).mutation ⟨a, k⟩).submatrix
      (Sum.map (Sigma.mk a) id) (Sigma.mk a) (fun _ ↦ by simp) =
        ((Bs a).mutation k).extendFrozen (e a) := by
    rw [(amalgamate e Bs).submatrix_mutation hf (fun _ ↦ by simp),
      submatrix_amalgamate_all_frozen, mutation_extendFrozen]
  have hc {b : A} (j : M b) (hba : b ≠ a) (i : (Σ a, M a) ⊕ F) :
      ((amalgamate e Bs).mutation ⟨a, k⟩).matrix i ⟨b, j⟩ =
        (amalgamate e Bs).matrix i ⟨b, j⟩ := by
    simpa only [mutation_matrix] using matrixMutation_apply_of_apply_row_eq_zero
      (row := Function.Embedding.inl) (B := (amalgamate e Bs).matrix) (k := ⟨a, k⟩)
      (j := ⟨b, j⟩) (fun h ↦ hba (congrArg Sigma.fst h))
      (amalgamate_matrix_ne e Bs k j hba.symm) i
  apply (eq_amalgamate_iff e (Function.update Bs a ((Bs a).mutation k)) _).2
  constructor
  · intro b
    by_cases hba : b = a
    · subst b
      simpa using hr
    · rw [Function.update_of_ne hba]
      calc
        _ = (amalgamate e Bs).submatrix (Sum.map (Sigma.mk b) id) (Sigma.mk b)
            (fun _ ↦ by simp) := by
          ext : 1
          · ext r j
            simpa only [submatrix_matrix, Matrix.submatrix_apply] using
              hc j hba (Sum.map (Sigma.mk b) id r)
          · funext j
            simp
        _ = _ := submatrix_amalgamate_all_frozen e Bs b
  · intro b c hbc i j
    by_cases hca : c = a
    · subst c
      rw [mutation_matrix, matrixMutation_apply_of_apply_col_eq_zero
        (row := Function.Embedding.inl) (B := (amalgamate e Bs).matrix) (k := ⟨a, k⟩)
        (fun h ↦ hbc (congrArg Sigma.fst (Sum.inl_injective h)))
        (amalgamate_matrix_ne e Bs i k hbc) ⟨a, j⟩]
      exact amalgamate_matrix_ne e Bs i j hbc
    · rw [hc j hca]
      exact amalgamate_matrix_ne e Bs i j hbc

end Amalgamation

end ExchangeMatrix

end TauCeti
