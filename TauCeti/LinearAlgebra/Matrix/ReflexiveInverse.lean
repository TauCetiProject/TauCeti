/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Block

/-!
# Reflexive generalized inverses of matrices

A matrix `X` is a *generalized inverse* (a `{1}`-inverse) of `A` when `A * X * A = A`, and a
*reflexive* generalized inverse (a `{1,2}`-inverse) when moreover `X * A * X = X`. Over an integral
domain, Bjerhammar's rank test says that a generalized inverse is reflexive exactly when it has the
same rank as `A`.

## Main results

* `Matrix.mul_mul_eq_self_iff_rank_eq`: a generalized inverse `X` of `A` is reflexive if and only if
  `X.rank = A.rank` (Bjerhammar).

## References

* A. Ben-Israel, T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, Chapter 1, Section 4, Theorem 2.
-/

public section

namespace Matrix

variable {K m n : Type*} [CommRing K] [IsDomain K] [Fintype m] [Fintype n]

/-- **Bjerhammar's rank test.** Over an integral domain, a generalized inverse `X` of `A`
(so `A * X * A = A`) is reflexive, `X * A * X = X`, if and only if it has the same rank as `A`. -/
theorem mul_mul_eq_self_iff_rank_eq {A : Matrix m n K} {X : Matrix n m K} (h : A * X * A = A) :
    X * A * X = X ↔ X.rank = A.rank := by
  constructor
  · intro hX
    refine le_antisymm ?_ ?_
    · rw [← rank_mul_eq_left_of_mul_mul_eq_self hX]
      exact rank_mul_le_right _ _
    · rw [← rank_mul_eq_left_of_mul_mul_eq_self h]
      exact rank_mul_le_right _ _
  · intro hr
    classical
    -- The difference `D` is annihilated by right multiplication by `A`.
    obtain ⟨D, hD⟩ : ∃ D : Matrix n m K, D = X - X * A * X := ⟨_, rfl⟩
    have hDA : D * A = 0 := by
      rw [hD, Matrix.sub_mul, sub_eq_zero]
      symm
      calc X * A * X * A = X * (A * X * A) := by simp only [Matrix.mul_assoc]
        _ = X * A := by rw [h]
    -- The direct sum of `A` and `D` factors through `X`, so their ranks add up to at most `X.rank`.
    have hleft : fromRows A (1 - X * A) * X = fromRows (A * X) D := by
      rw [fromRows_mul, hD, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    have hright : fromRows (A * X) D * fromCols A (1 - A * X) = fromBlocks A 0 0 D := by
      rw [fromRows_mul_fromCols]
      congr 1
      · rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero]
        symm
        calc A * X * (A * X) = (A * X * A) * X := by simp only [Matrix.mul_assoc]
          _ = A * X := by rw [h]
      · rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hDA, Matrix.zero_mul, sub_zero]
    have hle : (fromBlocks A 0 0 D).rank ≤ X.rank := by
      rw [← hright, ← hleft]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    rw [rank_fromBlocks_zero₁₂_zero₂₁, hr] at hle
    have hzero : D = 0 := rank_eq_zero_iff.mp (by omega)
    rw [hD, sub_eq_zero] at hzero
    exact hzero.symm

end Matrix
