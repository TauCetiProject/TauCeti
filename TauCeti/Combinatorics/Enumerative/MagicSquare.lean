/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Combinatorics.Enumerative.MarginMatrix
import Mathlib.Data.Fintype.Perm
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Magic squares

A *magic square* with line sum `r` is a square matrix of natural numbers all of whose row and column
sums are equal to `r`; nothing is asked of the diagonals, and entries may be repeated. In terms of
`Matrix.HasMarginals` it is a matrix `A` with `A.HasMarginals (fun _ => r) (fun _ => r)`.

The magic squares of a given size, of all line sums together, form an additive monoid, and so do
the symmetric ones. For each line sum `r` there are finitely many: their number is `H_n(r)`, in the
notation of Stanley, and `S_n(r)` is the number of the symmetric ones. This file defines these
monoids and counts, computes the counts for size at most two and for line sum at most one, and
relates magic squares to doubly stochastic matrices.

The number of magic squares with positive entries is again a value of `H_n`: subtracting `1` from
every entry lowers the line sum by `n`, so it is `H_n(r - n)` for `r ≥ n`, and `0` for `r < n`. The
same holds for symmetric magic squares.

## Main definitions

* `TauCeti.magicSquares ι`, `TauCeti.symmetricMagicSquares ι`: the additive monoids of the magic
  squares, and of the symmetric magic squares, with rows and columns indexed by `ι`.
* `TauCeti.magicCount n r`, `TauCeti.symmetricMagicCount n r`: the numbers `H_n(r)` and `S_n(r)` of
  the magic squares, and of the symmetric magic squares, of size `n` and line sum `r`.
* `TauCeti.positiveMagicCount n r`, `TauCeti.positiveSymmetricMagicCount n r`: the numbers of those
  all of whose entries are positive.
* `TauCeti.permEquivHasMarginalsOne`: the matrices of natural numbers with all line sums equal to
  one are the permutation matrices.

## Main results

* `TauCeti.card_marginMatrices_const`: `H_n(r)` counts the magic squares with any labels.
* `TauCeti.finite_setOf_isSymm_and_forall_sum_eq`: there are finitely many symmetric magic squares
  with a given line sum. For all magic squares this is `TauCeti.finite_setOf_hasMarginals`.
* `TauCeti.positiveMagicCount_eq`, `TauCeti.positiveSymmetricMagicCount_eq`: the counts of the
  magic squares with positive entries.
* `Matrix.inv_smul_map_natCast_mem_doublyStochastic_iff`: for `r ≠ 0`, the matrix `A` is a magic
  square with line sum `r` exactly when `A / r` is doubly stochastic.
* `TauCeti.magicCount_one_right`, `TauCeti.symmetricMagicCount_one_right`: `H_n(1) = n!`, and
  `S_n(1)` is the number of permutations of `n` elements that are their own inverse.
* `TauCeti.magicCount_two_left`, `TauCeti.symmetricMagicCount_two_left`:
  `H_2(r) = S_2(r) = r + 1`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd edition, §4.6.1.
* M. Beck and S. Robins, *Computing the Continuous Discretely*, 2nd edition, §6.1.
* The definitions of the counts and monoids, and the counts of the magic squares with positive
  entries, are adapted from `EnumerativeCombinatorics/Definitions.lean` and
  `EnumerativeCombinatorics/Polyhedral/MagicSquare.lean` of
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`).
-/

public section

open Finset Matrix

/-! ### Doubly stochastic matrices -/

namespace Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] {A : Matrix ι ι ℕ} {r : ℕ}

/-- A square matrix of natural numbers has all row and column sums equal to `r` exactly when it is
`r` times a doubly stochastic matrix, over any linearly ordered field. This includes `r = 0`. -/
theorem exists_mem_doublyStochastic_map_natCast_eq_smul_iff :
    (∃ M ∈ doublyStochastic K ι, A.map (Nat.cast : ℕ → K) = (r : K) • M) ↔
      A.HasMarginals (fun _ => r) (fun _ => r) := by
  rw [exists_mem_doublyStochastic_eq_smul_iff r.cast_nonneg]
  simp only [map_apply, Nat.cast_nonneg, implies_true, true_and, hasMarginals_def]
  norm_cast

/-- **Magic squares and doubly stochastic matrices**: for `r ≠ 0`, a square matrix `A` of natural
numbers has all row and column sums equal to `r` exactly when `A / r` is doubly stochastic, over any
linearly ordered field. -/
theorem inv_smul_map_natCast_mem_doublyStochastic_iff (hr : r ≠ 0) :
    (r : K)⁻¹ • A.map (Nat.cast : ℕ → K) ∈ doublyStochastic K ι ↔
      A.HasMarginals (fun _ => r) (fun _ => r) := by
  have hr' : (r : K) ≠ 0 := Nat.cast_ne_zero.2 hr
  rw [← exists_mem_doublyStochastic_map_natCast_eq_smul_iff (K := K)]
  refine ⟨fun h => ⟨_, h, (smul_inv_smul₀ hr' _).symm⟩, ?_⟩
  rintro ⟨M, hM, h⟩
  rwa [h, inv_smul_smul₀ hr']

end Matrix

namespace TauCeti

section Monoids

variable (ι : Type*) [Fintype ι]

/-- The additive monoid `E_n` of **magic squares**: the square matrices of natural numbers whose row
and column sums are all equal to one number, which depends on the matrix. -/
def magicSquares : AddSubmonoid (Matrix ι ι ℕ) where
  carrier := {A | ∃ r, A.HasMarginals (fun _ => r) (fun _ => r)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro A B ⟨r, hA⟩ ⟨s, hB⟩
    rw [hasMarginals_def] at hA hB
    exact ⟨r + s, by simp [sum_add_distrib, hA, hB]⟩

/-- The additive monoid of **symmetric magic squares**: the symmetric matrices of natural numbers
whose row and column sums are all equal to one number, which depends on the matrix. -/
def symmetricMagicSquares : AddSubmonoid (Matrix ι ι ℕ) where
  carrier := {A | A.IsSymm ∧ A ∈ magicSquares ι}
  zero_mem' := ⟨isSymm_zero, zero_mem _⟩
  add_mem' hA hB := ⟨hA.1.add hB.1, add_mem hA.2 hB.2⟩

variable {ι} {A : Matrix ι ι ℕ}

/-- A magic square is a matrix whose row and column sums are all equal to one number. -/
@[simp]
theorem mem_magicSquares :
    A ∈ magicSquares ι ↔ ∃ r, A.HasMarginals (fun _ => r) (fun _ => r) :=
  Iff.rfl

/-- The symmetric magic squares are the magic squares that are symmetric matrices. -/
theorem mem_symmetricMagicSquares_iff :
    A ∈ symmetricMagicSquares ι ↔ A.IsSymm ∧ A ∈ magicSquares ι :=
  Iff.rfl

/-- A symmetric matrix of natural numbers is a magic square as soon as its row sums are equal. -/
@[simp]
theorem mem_symmetricMagicSquares :
    A ∈ symmetricMagicSquares ι ↔ A.IsSymm ∧ ∃ r, ∀ i, ∑ j, A i j = r :=
  mem_symmetricMagicSquares_iff.trans <|
    and_congr_right fun hA => mem_magicSquares.trans <|
      exists_congr fun _ => hA.hasMarginals_const_iff

/-- The symmetric magic squares form a submonoid of the magic squares. -/
theorem symmetricMagicSquares_le_magicSquares : symmetricMagicSquares ι ≤ magicSquares ι :=
  fun _ hA => (mem_symmetricMagicSquares_iff.1 hA).2

/-- The transpose of a magic square is a magic square. -/
theorem transpose_mem_magicSquares_iff : Aᵀ ∈ magicSquares ι ↔ A ∈ magicSquares ι := by
  simp only [mem_magicSquares, hasMarginals_transpose]

/-- The sum of a magic square and its transpose is a symmetric magic square. -/
theorem add_transpose_mem_symmetricMagicSquares (hA : A ∈ magicSquares ι) :
    A + Aᵀ ∈ symmetricMagicSquares ι :=
  mem_symmetricMagicSquares_iff.2
    ⟨isSymm_add_transpose_self A, add_mem hA (transpose_mem_magicSquares_iff.2 hA)⟩

/-- Permutation matrices are magic squares. -/
theorem _root_.Equiv.Perm.permMatrix_mem_magicSquares [DecidableEq ι] (σ : Equiv.Perm ι) :
    σ.permMatrix ℕ ∈ magicSquares ι :=
  mem_magicSquares.2 ⟨1, σ.hasMarginals_toMatrix_toPEquiv⟩

/-- The matrix of a permutation is a symmetric magic square exactly when the permutation is its own
inverse. -/
theorem _root_.Equiv.Perm.permMatrix_mem_symmetricMagicSquares_iff [DecidableEq ι]
    (σ : Equiv.Perm ι) : σ.permMatrix ℕ ∈ symmetricMagicSquares ι ↔ σ⁻¹ = σ := by
  rw [mem_symmetricMagicSquares_iff, IsSymm, transpose_permMatrix,
    Equiv.Perm.permMatrix_inj, and_iff_left σ.permMatrix_mem_magicSquares]

end Monoids

/-! ### The numbers of magic squares -/

/-- `H_n(r)`: the number of **magic squares** of size `n` and line sum `r`, the `n × n` matrices of
natural numbers all of whose row and column sums are equal to `r`. -/
noncomputable def magicCount (n r : ℕ) : ℕ :=
  Nat.card {A : Matrix (Fin n) (Fin n) ℕ // A.HasMarginals (fun _ => r) (fun _ => r)}

/-- `S_n(r)`: the number of **symmetric magic squares** of size `n` and line sum `r`, the symmetric
`n × n` matrices of natural numbers all of whose row sums are equal to `r`. -/
noncomputable def symmetricMagicCount (n r : ℕ) : ℕ :=
  Nat.card {A : Matrix (Fin n) (Fin n) ℕ // A.IsSymm ∧ ∀ i, ∑ j, A i j = r}

/-- The number of magic squares of size `n` and line sum `r` with positive entries. -/
noncomputable def positiveMagicCount (n r : ℕ) : ℕ :=
  Nat.card {A : Matrix (Fin n) (Fin n) ℕ //
    A.HasMarginals (fun _ => r) (fun _ => r) ∧ ∀ i j, 0 < A i j}

/-- The number of symmetric magic squares of size `n` and line sum `r` with positive entries. -/
noncomputable def positiveSymmetricMagicCount (n r : ℕ) : ℕ :=
  Nat.card {A : Matrix (Fin n) (Fin n) ℕ // (A.IsSymm ∧ ∀ i, ∑ j, A i j = r) ∧ ∀ i j, 0 < A i j}

theorem magicCount_def (n r : ℕ) :
    magicCount n r =
      Nat.card {A : Matrix (Fin n) (Fin n) ℕ // A.HasMarginals (fun _ => r) (fun _ => r)} :=
  (rfl)

theorem symmetricMagicCount_def (n r : ℕ) :
    symmetricMagicCount n r =
      Nat.card {A : Matrix (Fin n) (Fin n) ℕ // A.IsSymm ∧ ∀ i, ∑ j, A i j = r} :=
  (rfl)

theorem positiveMagicCount_def (n r : ℕ) :
    positiveMagicCount n r = Nat.card {A : Matrix (Fin n) (Fin n) ℕ //
      A.HasMarginals (fun _ => r) (fun _ => r) ∧ ∀ i j, 0 < A i j} :=
  (rfl)

theorem positiveSymmetricMagicCount_def (n r : ℕ) :
    positiveSymmetricMagicCount n r = Nat.card {A : Matrix (Fin n) (Fin n) ℕ //
      (A.IsSymm ∧ ∀ i, ∑ j, A i j = r) ∧ ∀ i j, 0 < A i j} :=
  (rfl)

/-- `H_n(r)` is the number of matrices of natural numbers with all row and column sums equal to `r`,
for any types of `n` row labels and `n` column labels. -/
theorem card_marginMatrices_const {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {n : ℕ} (hι : Fintype.card ι = n) (hκ : Fintype.card κ = n) (r : ℕ) :
    #(marginMatrices (fun _ : ι => r) fun _ : κ => r) = magicCount n r := by
  rw [magicCount_def, ← card_marginMatrices,
    ← card_marginMatrices_comp_equiv (Fintype.equivFinOfCardEq hι) (Fintype.equivFinOfCardEq hκ)]
  simp only [Function.comp_def]

/-- `S_n(r)` as the number of symmetric matrices in the finite set of all matrices with row and
column sums `r`. -/
theorem symmetricMagicCount_eq_card_filter (n r : ℕ) :
    symmetricMagicCount n r =
      #{A ∈ marginMatrices (fun _ : Fin n => r) (fun _ : Fin n => r) | A.IsSymm} := by
  rw [symmetricMagicCount_def, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun A => ?_)
  rw [mem_filter, mem_marginMatrices, and_comm]
  exact and_congr_left fun hA => hA.hasMarginals_const_iff.symm

/-- There are finitely many symmetric matrices of natural numbers with all row sums equal to `r`. -/
theorem finite_setOf_isSymm_and_forall_sum_eq (ι : Type*) [Fintype ι] (r : ℕ) :
    {A : Matrix ι ι ℕ | A.IsSymm ∧ ∀ i, ∑ j, A i j = r}.Finite :=
  (finite_setOf_hasMarginals (fun _ : ι => r) fun _ : ι => r).subset
    fun _ hA => hA.1.hasMarginals_const_iff.2 hA.2

/-- There are at most as many symmetric magic squares as magic squares. -/
theorem symmetricMagicCount_le_magicCount (n r : ℕ) :
    symmetricMagicCount n r ≤ magicCount n r := by
  rw [symmetricMagicCount_eq_card_filter,
    ← card_marginMatrices_const (Fintype.card_fin n) (Fintype.card_fin n)]
  exact card_filter_le _ _

/-- There is a symmetric magic square of every size and line sum, a multiple of the identity
matrix. -/
theorem symmetricMagicCount_pos (n r : ℕ) : 0 < symmetricMagicCount n r := by
  rw [symmetricMagicCount_eq_card_filter, card_pos]
  refine ⟨diagonal fun _ => r, mem_filter.2 ⟨mem_marginMatrices.2 ?_, isSymm_diagonal _⟩⟩
  simp [diagonal_apply]

/-- There is a magic square of every size and line sum. -/
theorem magicCount_pos (n r : ℕ) : 0 < magicCount n r :=
  (symmetricMagicCount_pos n r).trans_le (symmetricMagicCount_le_magicCount n r)

/-! ### Magic squares with positive entries -/

/-- **Positive matrices**: adding `1` to every entry is a bijection from the matrices of natural
numbers onto those with positive entries. So the matrices with positive entries that satisfy a
condition `P` are as many as the matrices `A` for which `A` with `1` added to every entry satisfies
`P`. -/
theorem natCard_and_forall_pos {ι κ : Type*} (P : Matrix ι κ ℕ → Prop) :
    Nat.card {A : Matrix ι κ ℕ // P A ∧ ∀ i j, 0 < A i j} =
      Nat.card {A : Matrix ι κ ℕ // P (A + of fun _ _ => 1)} := by
  have hsub {A : Matrix ι κ ℕ} (hA : ∀ i j, 0 < A i j) :
      (of fun i j => A i j - 1) + (of fun _ _ => 1) = A := by
    ext i j
    simpa using Nat.sub_add_cancel (hA i j)
  exact Nat.card_congr
    { toFun A := ⟨of fun i j => A.val i j - 1, by rw [hsub A.property.2]; exact A.property.1⟩
      invFun A := ⟨A.val + of fun _ _ => 1, A.property, by simp⟩
      left_inv A := Subtype.ext (hsub A.property.2)
      right_inv A := by ext; simp }

/-- A row with `n` positive entries has sum at least `n`. -/
private theorem le_of_forall_pos {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : ∀ i, ∑ j, A i j = r) (hpos : ∀ i j, 0 < A i j) : n ≤ r := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact r.zero_le
  · simpa [hA] using card_nsmul_le_sum univ (A ⟨0, hn⟩) 1 fun j _ => hpos _ j

/-- **Magic squares with positive entries**: subtracting `1` from every entry shows that there are
`H_n(r - n)` magic squares of size `n` and line sum `r` with positive entries if `r ≥ n`, and none
if `r < n`. -/
theorem positiveMagicCount_eq (n r : ℕ) :
    positiveMagicCount n r = if n ≤ r then magicCount n (r - n) else 0 := by
  rw [positiveMagicCount_def]
  split_ifs with h
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [natCard_and_forall_pos, Nat.add_sub_cancel, magicCount_def]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun A => ?_)
    simpa only [Fintype.card_fin, smul_eq_mul, mul_one] using
      hasMarginals_add_const_iff (P := A) (a := fun _ => s) (b := fun _ => s) (1 : ℕ)
  · exact Nat.card_eq_zero.2 <| .inl ⟨fun A =>
      h (le_of_forall_pos ((hasMarginals_def _ _ _).1 A.property.1).1 A.property.2)⟩

/-- **Symmetric magic squares with positive entries**: subtracting `1` from every entry shows that
there are `S_n(r - n)` symmetric magic squares of size `n` and line sum `r` with positive entries if
`r ≥ n`, and none if `r < n`. -/
theorem positiveSymmetricMagicCount_eq (n r : ℕ) :
    positiveSymmetricMagicCount n r = if n ≤ r then symmetricMagicCount n (r - n) else 0 := by
  rw [positiveSymmetricMagicCount_def]
  split_ifs with h
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [natCard_and_forall_pos, Nat.add_sub_cancel, symmetricMagicCount_def]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun A => ?_)
    simp [IsSymm.ext_iff, sum_add_distrib]
  · exact Nat.card_eq_zero.2 <| .inl ⟨fun A =>
      h (le_of_forall_pos A.property.1.2 A.property.2)⟩

/-! ### Line sum zero and one -/

/-- The zero matrix is the only magic square with line sum `0`. -/
@[simp]
theorem magicCount_zero_right (n : ℕ) : magicCount n 0 = 1 := by
  rw [magicCount_def, Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, by simp⟩, fun A => Subtype.ext <| Matrix.ext fun i j => ?_⟩
  simpa using (A.property.apply_le (fun _ _ => Nat.zero_le _) i j).1

/-- The zero matrix is the only symmetric magic square with line sum `0`. -/
@[simp]
theorem symmetricMagicCount_zero_right (n : ℕ) : symmetricMagicCount n 0 = 1 :=
  le_antisymm ((symmetricMagicCount_le_magicCount n 0).trans_eq (magicCount_zero_right n))
    (symmetricMagicCount_pos n 0)

/-- A matrix of natural numbers with all row and column sums equal to `1` has exactly one nonzero
entry in every row and column: it is a permutation matrix. -/
private theorem exists_permMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℕ}
    (hA : A.HasMarginals 1 1) : ∃ σ : Equiv.Perm ι, σ.permMatrix ℕ = A := by
  obtain ⟨hrow, hcol⟩ := (hasMarginals_def _ _ _).1 hA
  have hsingle (i : ι) : ∃ j, A i = Pi.single j 1 := by
    obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff (Finsupp.equivFunOnFinite.symm (A i))).1
      (by simpa [Finsupp.sum_fintype] using hrow i)
    exact ⟨j, by simpa [Finsupp.coe_single] using congrArg DFunLike.coe hj⟩
  choose f hf using hsingle
  have hbij : Function.Bijective f := (Function.bijective_iff_existsUnique f).2 fun j => by
    have := hcol j
    simp only [hf, Pi.single_apply, sum_boole, Pi.one_apply, Nat.cast_id, card_eq_one] at this
    obtain ⟨i, hi⟩ := this
    simp only [Finset.ext_iff, mem_filter, mem_univ, true_and, mem_singleton] at hi
    exact ⟨i, ((hi i).2 rfl).symm, fun k hk => (hi k).1 hk.symm⟩
  refine ⟨Equiv.ofBijective f hbij, Matrix.ext fun i j => ?_⟩
  simp [hf, Pi.single_apply, eq_comm]

/-- **Line sum one**: the matrices of natural numbers with all row and column sums equal to `1` are
the permutation matrices, one for each permutation. -/
noncomputable def permEquivHasMarginalsOne (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Equiv.Perm ι ≃ {A : Matrix ι ι ℕ // A.HasMarginals 1 1} :=
  Equiv.ofBijective (fun σ => ⟨σ.permMatrix ℕ, σ.hasMarginals_toMatrix_toPEquiv⟩)
    ⟨fun _ _ h => Equiv.Perm.permMatrix_injective (congrArg Subtype.val h),
      fun A => (exists_permMatrix_eq A.property).imp fun _ => Subtype.ext⟩

@[simp]
theorem coe_permEquivHasMarginalsOne_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : (permEquivHasMarginalsOne ι σ).val = σ.permMatrix ℕ :=
  (rfl)

/-- `H_n(1) = n!`: the magic squares with line sum `1` are the permutation matrices. -/
@[simp]
theorem magicCount_one_right (n : ℕ) : magicCount n 1 = n.factorial := by
  rw [magicCount_def]
  refine (Nat.card_congr (permEquivHasMarginalsOne (Fin n))).symm.trans ?_
  rw [Nat.card_perm, Nat.card_fin]

/-- `S_n(1)` is the number of permutations of `n` elements that are their own inverse. -/
theorem symmetricMagicCount_one_right (n : ℕ) :
    symmetricMagicCount n 1 = #{σ : Equiv.Perm (Fin n) | σ⁻¹ = σ} := by
  rw [symmetricMagicCount_eq_card_filter]
  refine (card_nbij (fun σ => σ.permMatrix ℕ) (fun σ hσ => ?_)
    Equiv.Perm.permMatrix_injective.injOn fun A hA => ?_).symm
  · rw [mem_coe, mem_filter_univ] at hσ
    rw [mem_coe, mem_filter, mem_marginMatrices, IsSymm, transpose_permMatrix, hσ]
    exact ⟨σ.hasMarginals_toMatrix_toPEquiv, rfl⟩
  · rw [mem_coe, mem_filter, mem_marginMatrices] at hA
    obtain ⟨σ, rfl⟩ := exists_permMatrix_eq hA.1
    refine ⟨σ, ?_, rfl⟩
    rw [mem_coe, mem_filter_univ, ← Equiv.Perm.permMatrix_inj (R := ℕ), ← transpose_permMatrix]
    exact hA.2

/-! ### Size at most two -/

/-- The empty matrix is the only magic square of size `0`, for every line sum. -/
@[simp]
theorem magicCount_zero_left (r : ℕ) : magicCount 0 r = 1 := by
  rw [magicCount_def, Nat.card_eq_one_iff_exists]
  exact ⟨⟨0, by simp⟩, fun _ => Subsingleton.elim _ _⟩

/-- The empty matrix is the only symmetric magic square of size `0`, for every line sum. -/
@[simp]
theorem symmetricMagicCount_zero_left (r : ℕ) : symmetricMagicCount 0 r = 1 :=
  le_antisymm ((symmetricMagicCount_le_magicCount 0 r).trans_eq (magicCount_zero_left r))
    (symmetricMagicCount_pos 0 r)

/-- `H_1(r) = 1`. -/
@[simp]
theorem magicCount_one_left (r : ℕ) : magicCount 1 r = 1 := by
  rw [magicCount_def, Nat.card_eq_one_iff_exists]
  refine ⟨⟨of fun _ _ => r, by simp⟩, fun A => Subtype.ext <| Matrix.ext fun i j => ?_⟩
  simpa [Subsingleton.elim i 0, Subsingleton.elim j 0] using
    ((hasMarginals_def _ _ _).1 A.property).1 0

/-- `S_1(r) = 1`. -/
@[simp]
theorem symmetricMagicCount_one_left (r : ℕ) : symmetricMagicCount 1 r = 1 :=
  le_antisymm ((symmetricMagicCount_le_magicCount 1 r).trans_eq (magicCount_one_left r))
    (symmetricMagicCount_pos 1 r)

/-- A magic square of size `2` is determined by its first entry, which can be any number up to the
line sum. -/
private theorem hasMarginals_const_fin_two_iff {A : Matrix (Fin 2) (Fin 2) ℕ} {r : ℕ} :
    A.HasMarginals (fun _ => r) (fun _ => r) ↔
      ∃ a ≤ r, !![a, r - a; r - a, a] = A := by
  rw [eta_fin_two A]
  simp only [hasMarginals_def, Fin.forall_fin_two, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one, EmbeddingLike.apply_eq_iff_eq, vecCons_inj,
    and_true]
  exact ⟨fun h => ⟨A 0 0, by omega⟩, fun ⟨a, ha⟩ => by omega⟩

/-- `H_2(r) = r + 1`. -/
@[simp]
theorem magicCount_two_left (r : ℕ) : magicCount 2 r = r + 1 := by
  rw [← card_marginMatrices_const (Fintype.card_fin 2) (Fintype.card_fin 2), ← card_range (r + 1)]
  refine (card_nbij (fun a => !![a, r - a; r - a, a]) (fun a ha => ?_) (fun a _ b _ h => ?_)
    fun A hA => ?_).symm
  · exact mem_marginMatrices.2 (hasMarginals_const_fin_two_iff.2 ⟨a, mem_range_succ_iff.1 ha, rfl⟩)
  · simpa using congrFun₂ h 0 0
  · obtain ⟨a, ha, rfl⟩ := hasMarginals_const_fin_two_iff.1 (mem_marginMatrices.1 hA)
    exact ⟨a, mem_coe.2 (mem_range_succ_iff.2 ha), rfl⟩

/-- `S_2(r) = r + 1`: every magic square of size `2` is symmetric. -/
@[simp]
theorem symmetricMagicCount_two_left (r : ℕ) : symmetricMagicCount 2 r = r + 1 := by
  rw [symmetricMagicCount_eq_card_filter, filter_true_of_mem fun A hA => ?_,
    card_marginMatrices_const (Fintype.card_fin 2) (Fintype.card_fin 2), magicCount_two_left]
  obtain ⟨a, -, rfl⟩ := hasMarginals_const_fin_two_iff.1 (mem_marginMatrices.1 hA)
  exact IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> simp

end TauCeti
