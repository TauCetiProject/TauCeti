/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# A counterexample to Guttman's rank formula

Over a nontrivial commutative ring, a singular pivot with a generalized inverse
shows why the row condition `C G A = C` matters even when `A G B = B`.

## References

For the formula, see G. P. H. Styan, *Schur complements and linear statistical models*
(1985), (1.43)–(1.46).
-/

public section

open Matrix

namespace TauCeti.SchurComplementExamples

/-- Without `C G A = C`, Guttman's formula can give one for a matrix of rank two,
even with `A G A = A` and `A G B = B`. -/
theorem rank_fromBlocks_ne_add_rank_sub (R : Type*) [CommRing R] [Nontrivial R] :
    let +zeta A : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, 0]
    let +zeta B : Matrix (Fin 2) (Fin 1) R := 0
    let +zeta C : Matrix (Fin 1) (Fin 2) R := !![0, 1]
    let +zeta D : Matrix (Fin 1) (Fin 1) R := 0
    let +zeta G : Matrix (Fin 2) (Fin 2) R := 1
    A * G * A = A ∧ A * G * B = B ∧ C * G * A ≠ C ∧
      (fromBlocks A B C D).rank = 2 ∧ A.rank + (D - C * G * B).rank = 1 ∧
      (fromBlocks A B C D).rank ≠ A.rank + (D - C * G * B).rank := by
  set A : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, 0]
  set C : Matrix (Fin 1) (Fin 2) R := !![0, 1]
  refine ⟨?_, by simp, ?_, ?_⟩
  · simp only [A, Matrix.mul_one, Matrix.mul_fin_two, one_mul, zero_mul, add_zero]
  · intro h
    simpa [A, C, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 1
  -- The last column vanishes, and rows one and three contain an identity minor.
  set M := fromBlocks A _ C _
  have hM : M.rank = 2 := by
    refine le_antisymm ?_ ?_
    · let P : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) R := fromCols 1 0
      have h := rank_mul_le_left (fromRows A C) P
      simpa only [M, P, fromRows_mul_fromCols, Matrix.mul_one, Matrix.mul_zero,
        Fintype.card_fin] using h.trans (rank_le_card_width _)
    · let r : Fin 2 → Fin 2 ⊕ Fin 1 := ![Sum.inl 0, Sum.inr 0]
      have h : M.submatrix r Sum.inl = 1 := by
        rw [eta_fin_two (M.submatrix r Sum.inl), one_fin_two]
        simp [M, r, A, C]
      simpa [h] using rank_submatrix_le_of_finite_width M r Sum.inl
  have hA : A.rank = 1 := by
    have h : A = vecMulVec ![1, 0] ![1, 0] := by
      rw [eta_fin_two (vecMulVec _ _)]
      simp [A]
    rw [h]
    exact rank_vecMulVec_eq_one_of_isUnit (i := 0) (j := 0) (by simp)
  simp [hM, hA]

end TauCeti.SchurComplementExamples
