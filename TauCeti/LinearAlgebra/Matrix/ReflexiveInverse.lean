/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank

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
    -- The block matrix factors through `X`, so Guttman's rank formula bounds the rank of the
    -- difference `X - X * A * X` by zero.
    have hfac : fromRows A (1 : Matrix n n K) * X * fromCols A (1 : Matrix m m K) =
        fromBlocks A (A * X) (X * A) X := by
      rw [fromRows_mul, fromRows_mul_fromCols]
      simp [h]
    have hle : (fromBlocks A (A * X) (X * A) X).rank ≤ X.rank := by
      rw [← hfac]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    rw [rank_fromBlocks_eq_add_rank_sub_of_mul_eq A (U := X) (L := X) rfl rfl, hr] at hle
    have hzero : X - X * A * X = 0 := rank_eq_zero_iff.mp (by omega)
    exact (sub_eq_zero.mp hzero).symm

end Matrix
