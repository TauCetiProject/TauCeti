/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.LatticePoint.Diophantine.CompletelyFundamental
public import TauCeti.Combinatorics.Enumerative.MagicSquare.Basic
import TauCeti.Data.Matrix.LineSum.PermMatrix
import TauCeti.Data.Matrix.Torsion
import TauCeti.GroupTheory.Perm.LevelMatrix
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Completely fundamental magic squares

The magic squares of a given size form an additive monoid, `TauCeti.magicSquares`, and so do the
symmetric ones, `TauCeti.symmetricMagicSquares`. This file determines the completely fundamental
elements (`TauCeti.IsCompletelyFundamental`) of the first monoid, and restricts those of the second.

The permutation matrices generate the monoid of magic squares, and for a nonempty set of labels they
are exactly its completely fundamental elements. A completely fundamental symmetric magic square is
either the matrix `P_σ` of a permutation with `σ⁻¹ = σ`, or a sum `P_σ + P_σᵀ` with `σ⁻¹ ≠ σ`. The
matrices of the first kind are all completely fundamental. Those of the second kind need not be: if
`σ` is a cycle of length four, then `P_σ + P_σᵀ` is a sum of the matrices of two involutions.

In Stanley's theory of linear Diophantine systems the completely fundamental elements give the
denominators of generating functions, a factor `1 - λ ^ r` for each one of line sum `r`. Here the
line sums are `1` for magic squares, and `1` or `2` for symmetric ones
(`TauCeti.IsCompletelyFundamental.hasMarginals_one_or_two`). From this Stanley deduces that the
number of magic squares is a polynomial in the line sum, and that the number of symmetric ones is a
quasipolynomial whose period divides two; those consequences are not proved in this file.

## Main results

* `TauCeti.closure_range_permMatrix`: the permutation matrices generate the magic squares.
* `TauCeti.isCompletelyFundamental_magicSquares_iff`: the completely fundamental magic squares are
  the permutation matrices; `TauCeti.ncard_setOf_isCompletelyFundamental_magicSquares` counts them.
* `TauCeti.IsCompletelyFundamental.exists_permMatrix_or_exists_permMatrix_add_transpose`: a
  completely fundamental symmetric magic square is `P_σ` with `σ⁻¹ = σ` or `P_σ + P_σᵀ` with
  `σ⁻¹ ≠ σ`.
* `TauCeti.isCompletelyFundamental_symmetricMagicSquares_permMatrix_iff`: `P_σ` is a completely
  fundamental symmetric magic square exactly when `σ⁻¹ = σ`.
* `TauCeti.finite_setOf_isCompletelyFundamental_symmetricMagicSquares`: there are finitely many
  completely fundamental symmetric magic squares.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd edition, §4.6.1, Lemmas 4.6.1 and 4.6.3.
* Both lemmas were formalized before for the labels `Fin n`, as `cfSet_equalLineSumMonoid` and
  `cfSet_symEqualLineSumMonoid_subset` in `EnumerativeCombinatorics/Polyhedral/MagicSquare.lean` of
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`). The proofs here follow the same argument.
-/

public section

open Finset Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℕ}

/-! ### Magic squares -/

/-- **The permutation matrices generate the magic squares**: every magic square is a sum of
permutation matrices. -/
@[simp]
theorem closure_range_permMatrix [DecidableEq ι] :
    AddSubmonoid.closure (Set.range fun σ : Equiv.Perm ι => σ.permMatrix ℕ) = magicSquares ι := by
  refine le_antisymm (AddSubmonoid.closure_le.2 <| Set.range_subset_iff.2
    Equiv.Perm.permMatrix_mem_magicSquares) fun A hA => ?_
  obtain ⟨r, hA⟩ := mem_magicSquares.1 hA
  obtain ⟨σ, rfl⟩ := hasMarginals_iff_exists_eq_sum_permMatrix.1 hA
  exact sum_mem fun k _ => AddSubmonoid.subset_closure ⟨σ k, rfl⟩

/-- A nonzero magic square is the sum of a permutation matrix and a magic square. -/
theorem exists_eq_permMatrix_add_of_mem_magicSquares [DecidableEq ι] (hA : A ∈ magicSquares ι)
    (hA0 : A ≠ 0) : ∃ σ : Equiv.Perm ι, ∃ B ∈ magicSquares ι, A = σ.permMatrix ℕ + B := by
  obtain ⟨r, hA⟩ := mem_magicSquares.1 hA
  obtain ⟨σ, rfl⟩ := hasMarginals_iff_exists_eq_sum_permMatrix.1 hA
  cases r with
  | zero => simp at hA0
  | succ r =>
    exact ⟨σ 0, _, sum_mem fun k _ => (σ k.succ).permMatrix_mem_magicSquares, Fin.sum_univ_succ _⟩

/-- Permutation matrices are completely fundamental magic squares. -/
private theorem isCompletelyFundamental_permMatrix [DecidableEq ι] [Nonempty ι]
    (σ : Equiv.Perm ι) : IsCompletelyFundamental (magicSquares ι : Set (Matrix ι ι ℕ))
      (σ.permMatrix ℕ) := by
  refine ⟨σ.permMatrix_mem_magicSquares, fun h => ?_, fun m _ B C hB hC h => ?_⟩
  · simpa using congrFun₂ h (Classical.arbitrary ι) (σ (Classical.arbitrary ι))
  -- Both summands vanish off the diagonal of `σ`, so they are multiples of the matrix of `σ`.
  have hzero (i j : ι) (hij : σ i ≠ j) : B i j = 0 ∧ C i j = 0 := by
    simpa [hij] using (congrFun₂ h i j).symm
  obtain ⟨s, hB⟩ := mem_magicSquares.1 hB
  obtain ⟨t, hC⟩ := mem_magicSquares.1 hC
  obtain rfl := eq_smul_permMatrix_of_apply_eq_zero ((hasMarginals_def _ _ _).1 hB).1
    fun i j hij => (hzero i j hij).1
  obtain rfl := eq_smul_permMatrix_of_apply_eq_zero ((hasMarginals_def _ _ _).1 hC).1
    fun i j hij => (hzero i j hij).2
  have hm : m = s + t := by
    simpa [-nsmul_eq_mul, Matrix.smul_apply] using
      congrFun₂ h (Classical.arbitrary ι) (σ (Classical.arbitrary ι))
  exact ⟨s, by omega, rfl, by rw [hm, Nat.add_sub_cancel_left]⟩

/-- **The completely fundamental magic squares are the permutation matrices.** The labels have to be
nonempty: the empty matrix is a permutation matrix, but it is zero. -/
@[simp]
theorem isCompletelyFundamental_magicSquares_iff [DecidableEq ι] [Nonempty ι] :
    IsCompletelyFundamental (magicSquares ι : Set (Matrix ι ι ℕ)) A ↔
      ∃ σ : Equiv.Perm ι, σ.permMatrix ℕ = A := by
  refine ⟨fun hA => ?_, ?_⟩
  · obtain ⟨σ, B, hB, h⟩ := exists_eq_permMatrix_add_of_mem_magicSquares hA.mem hA.ne_zero
    obtain ⟨i, hi, hσ, -⟩ := hA.exists_eq_nsmul one_pos σ.permMatrix_mem_magicSquares hB
      (by rw [one_nsmul, h])
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 hi
    · exact absurd (by rw [hσ, zero_nsmul]) (isCompletelyFundamental_permMatrix σ).ne_zero
    · exact ⟨σ, by rw [hσ, one_nsmul]⟩
  · rintro ⟨σ, rfl⟩
    exact isCompletelyFundamental_permMatrix σ

/-- There are `n!` completely fundamental magic squares of size `n ≥ 1`. -/
theorem ncard_setOf_isCompletelyFundamental_magicSquares [Nonempty ι] :
    {A | IsCompletelyFundamental (magicSquares ι : Set (Matrix ι ι ℕ)) A}.ncard =
      (Fintype.card ι).factorial := by
  classical
  simp only [isCompletelyFundamental_magicSquares_iff]
  rw [← Fintype.card_perm, ← Nat.card_eq_fintype_card]
  exact Set.ncard_range_of_injective Equiv.Perm.permMatrix_injective

/-! ### Symmetric magic squares -/

/-- **Completely fundamental symmetric magic squares**: they are matrices `P_σ` of permutations with
`σ⁻¹ = σ`, or sums `P_σ + P_σᵀ` for permutations with `σ⁻¹ ≠ σ`. Not all sums of the second kind are
completely fundamental. -/
theorem IsCompletelyFundamental.exists_permMatrix_or_exists_permMatrix_add_transpose
    [DecidableEq ι]
    (hA : IsCompletelyFundamental (symmetricMagicSquares ι : Set (Matrix ι ι ℕ)) A) :
    (∃ σ : Equiv.Perm ι, σ⁻¹ = σ ∧ A = σ.permMatrix ℕ) ∨
      ∃ σ : Equiv.Perm ι, σ⁻¹ ≠ σ ∧ A = σ.permMatrix ℕ + (σ.permMatrix ℕ)ᵀ := by
  obtain ⟨hsymm, hmagic⟩ := mem_symmetricMagicSquares_iff.1 hA.mem
  obtain ⟨σ, B, hB, h⟩ := exists_eq_permMatrix_add_of_mem_magicSquares hmagic hA.ne_zero
  -- Adding `A = P_σ + B` to its transpose writes `2 • A` as a sum of symmetric magic squares.
  have h2 : 2 • A = (σ.permMatrix ℕ + (σ.permMatrix ℕ)ᵀ) + (B + Bᵀ) := by
    rw [two_nsmul]
    nth_rw 2 [← hsymm.eq]
    rw [h, transpose_add, add_add_add_comm]
  obtain ⟨i, hi, hσ, -⟩ := hA.exists_eq_nsmul two_pos
    (add_transpose_mem_symmetricMagicSquares σ.permMatrix_mem_magicSquares)
    (add_transpose_mem_symmetricMagicSquares hB) h2
  have hσ2 : (σ.permMatrix ℕ + (σ.permMatrix ℕ)ᵀ).HasMarginals (fun _ => 2) (fun _ => 2) := by
    rw [transpose_permMatrix]
    exact hasMarginals_permMatrix_add_permMatrix
  obtain ⟨a, -⟩ := Function.ne_iff.1 hA.ne_zero
  rw [hσ] at hσ2
  interval_cases i
  · exact absurd (((hasMarginals_def _ _ _).1 hσ2).1 a) (by simp)
  · rw [one_nsmul] at hσ
    refine .inr ⟨σ, fun hinv => ?_, hσ.symm⟩
    -- If `σ⁻¹ = σ`, then `A` is twice a symmetric magic square.
    have := hA.eq_one_of_eq_nsmul (σ.permMatrix_mem_symmetricMagicSquares_iff.2 hinv)
      (m := 2) (by rw [← hσ, transpose_permMatrix, hinv, two_nsmul])
    omega
  · -- The line sums of `A` are half of those of `P_σ + P_σᵀ`, so `A` is a permutation matrix.
    have hA1 : A.HasMarginals 1 1 := by
      simpa [-nsmul_eq_mul, Matrix.smul_apply, ← mul_sum] using hσ2
    obtain ⟨τ, rfl⟩ := hasMarginals_one_iff_exists_permMatrix_eq.1 hA1
    exact .inl ⟨τ, τ.permMatrix_mem_symmetricMagicSquares_iff.1 hA.mem, rfl⟩

/-- The matrix of a permutation is a completely fundamental symmetric magic square exactly when the
permutation is its own inverse. -/
@[simp]
theorem isCompletelyFundamental_symmetricMagicSquares_permMatrix_iff [DecidableEq ι] [Nonempty ι]
    {σ : Equiv.Perm ι} : IsCompletelyFundamental (symmetricMagicSquares ι : Set (Matrix ι ι ℕ))
      (σ.permMatrix ℕ) ↔ σ⁻¹ = σ := by
  rw [← σ.permMatrix_mem_symmetricMagicSquares_iff]
  exact ⟨fun h => h.mem, (isCompletelyFundamental_permMatrix σ).anti
    symmetricMagicSquares_le_magicSquares⟩

/-- The line sum of a completely fundamental symmetric magic square is `1` or `2`. -/
theorem IsCompletelyFundamental.hasMarginals_one_or_two
    (hA : IsCompletelyFundamental (symmetricMagicSquares ι : Set (Matrix ι ι ℕ)) A) :
    A.HasMarginals (fun _ => 1) (fun _ => 1) ∨ A.HasMarginals (fun _ => 2) (fun _ => 2) := by
  classical
  obtain ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩ := hA.exists_permMatrix_or_exists_permMatrix_add_transpose
  · exact .inl σ.hasMarginals_toMatrix_toPEquiv
  · rw [transpose_permMatrix]
    exact .inr hasMarginals_permMatrix_add_permMatrix

/-- There are finitely many completely fundamental symmetric magic squares. -/
theorem finite_setOf_isCompletelyFundamental_symmetricMagicSquares :
    {A | IsCompletelyFundamental (symmetricMagicSquares ι : Set (Matrix ι ι ℕ)) A}.Finite :=
  ((finite_setOf_hasMarginals _ _).union (finite_setOf_hasMarginals _ _)).subset fun _ hA =>
    hA.hasMarginals_one_or_two

end TauCeti
