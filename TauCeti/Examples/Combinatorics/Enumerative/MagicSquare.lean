/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.Combinatorics.Enumerative.MagicSquare.CompletelyFundamental

/-!
# Regression examples: small magic squares

The numbers `H_3(r)` and `S_3(r)` of magic squares, and of symmetric magic squares, of size `3` for
line sums `1` and `2`, and the numbers of magic squares of size `2` with positive entries for line
sums `1` and `2`. The values `H_3(2)` and `S_3(2)` are computed by listing the matrices. The values
`H_3(1)` and `S_3(1)` come from `H_n(1) = n!` and from counting the permutations that are their own
inverse.

The completely fundamental symmetric magic squares of size `3` are the matrices of the four
permutations that are their own inverse and the matrix with zeros on the diagonal and ones off it,
which is `P_σ + P_σᵀ` for a cycle `σ` of length three. For the cycle `σ` of length four in size `4`
the matrix `P_σ + P_σᵀ` is not completely fundamental. In size `0` no matrix is completely
fundamental, although the empty matrix is a permutation matrix.
-/

open Finset Matrix TauCeti

-- `H_3(1) = 6`, the permutation matrices.
example : magicCount 3 1 = 6 := by
  rw [magicCount_one_right]
  decide

-- `H_3(2) = 21`.
example : magicCount 3 2 = 21 := by
  rw [← card_marginMatrices_const (Fintype.card_fin 3) (Fintype.card_fin 3), marginMatrices_def]
  decide +kernel

-- `S_3(1) = 4`, the identity and the three transpositions.
example : symmetricMagicCount 3 1 = 4 := by
  rw [symmetricMagicCount_one_right]
  decide

-- `S_3(2) = 11`.
example : symmetricMagicCount 3 2 = 11 := by
  rw [← card_filter_isSymm_marginMatrices_const (Fintype.card_fin 3), marginMatrices_def]
  decide +kernel

-- With line sum `2`, only the all-ones matrix of size `2` has positive entries.
example : positiveMagicCount 2 2 = 1 := by simp [positiveMagicCount_eq]

-- With line sum `1`, no matrix of size `2` has positive entries.
example : positiveMagicCount 2 1 = 0 := by simp [positiveMagicCount_eq]

-- The matrix with zeros on the diagonal and ones off it is a completely fundamental symmetric magic
-- square of size `3`: the three entries off the diagonal of a summand of a multiple are equal.
example : IsCompletelyFundamental (symmetricMagicSquares (Fin 3) : Set (Matrix (Fin 3) (Fin 3) ℕ))
    !![0, 1, 1; 1, 0, 1; 1, 1, 0] := by
  have key (B : Matrix (Fin 3) (Fin 3) ℕ) (hB : B ∈ symmetricMagicSquares (Fin 3))
      (h : ∀ i, B i i = 0) : B = B 0 1 • !![0, 1, 1; 1, 0, 1; 1, 1, 0] := by
    obtain ⟨hs, r, hr⟩ := mem_symmetricMagicSquares.1 hB
    have h0 := hr 0
    have h1 := hr 1
    have h2 := hr 2
    simp only [Fin.sum_univ_three, h, hs.apply 0 1, hs.apply 0 2, hs.apply 1 2] at h0 h1 h2
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [h, hs.apply 0 1, hs.apply 0 2, hs.apply 1 2] <;> omega
  refine ⟨mem_symmetricMagicSquares.2 ⟨by decide, 2, by decide⟩, by decide,
    fun n _ B C hB hC h => ?_⟩
  have hdiag (i : Fin 3) : B i i = 0 ∧ C i i = 0 := by
    have h0 := congrFun₂ h i i
    have hz : (!![0, 1, 1; 1, 0, 1; 1, 1, 0] : Matrix (Fin 3) (Fin 3) ℕ) i i = 0 := by
      fin_cases i <;> rfl
    rw [Matrix.smul_apply, hz, smul_zero, Matrix.add_apply] at h0
    omega
  have hn : n = B 0 1 + C 0 1 := by simpa using congrFun₂ h 0 1
  refine ⟨B 0 1, by omega, key B hB fun i => (hdiag i).1, ?_⟩
  rw [hn, Nat.add_sub_cancel_left]
  exact key C hC fun i => (hdiag i).2

-- Together with the matrices of the permutations that are their own inverse, it is the only one.
example (A : Matrix (Fin 3) (Fin 3) ℕ)
    (hA : IsCompletelyFundamental (symmetricMagicSquares (Fin 3) : Set _) A) :
    (∃ σ : Equiv.Perm (Fin 3), σ⁻¹ = σ ∧ A = σ.permMatrix ℕ) ∨
      A = !![0, 1, 1; 1, 0, 1; 1, 1, 0] := by
  refine hA.exists_permMatrix_or_exists_permMatrix_add_transpose.imp_right ?_
  rintro ⟨σ, hσ, rfl⟩
  clear hA
  revert σ
  decide

-- For a cycle `σ` of length four, `P_σ + P_σᵀ` is the sum of the matrices of two involutions, so it
-- is not completely fundamental.
example : ¬IsCompletelyFundamental
    (symmetricMagicSquares (Fin 4) : Set (Matrix (Fin 4) (Fin 4) ℕ))
    ((finRotate 4).permMatrix ℕ + ((finRotate 4).permMatrix ℕ)ᵀ) := by
  intro h
  obtain ⟨i, hi, h1, -⟩ := h.exists_eq_nsmul one_pos
    (a := (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)).permMatrix ℕ)
    (a' := (Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)).permMatrix ℕ)
    ((Equiv.Perm.permMatrix_mem_symmetricMagicSquares_iff _).2 (by decide))
    ((Equiv.Perm.permMatrix_mem_symmetricMagicSquares_iff _).2 (by decide)) (by decide)
  interval_cases i <;> revert h1 <;> decide

-- The empty matrix is a permutation matrix, but it is zero, so it is not completely fundamental.
example (A : Matrix (Fin 0) (Fin 0) ℕ) :
    ¬IsCompletelyFundamental (magicSquares (Fin 0) : Set (Matrix (Fin 0) (Fin 0) ℕ)) A :=
  fun h => h.ne_zero (Subsingleton.elim _ _)
