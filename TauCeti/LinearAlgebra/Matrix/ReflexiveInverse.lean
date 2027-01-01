/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.InnerInverse

/-!
# Reflexive generalized inverses of matrices

A matrix `X` is a *generalized inverse* (a `{1}`-inverse) of `A` when `A * X * A = A`, and a
*reflexive* generalized inverse (a `{1,2}`-inverse) when moreover `X * A * X = X`. Over a field
every matrix has a reflexive generalized inverse, and Bjerhammar's rank test says that a
generalized inverse is reflexive exactly when it has the same rank as `A`.

## Main results

* `Matrix.exists_mul_mul_eq_and_mul_mul_eq`: every matrix over a field has a reflexive
  generalized inverse, namely `D * A * D` for any generalized inverse `D`.
* `Matrix.mul_mul_eq_iff_rank_eq`: a generalized inverse `X` of `A` is reflexive if and only if
  `X.rank = A.rank` (Bjerhammar).

## References

* A. Ben-Israel, T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, Chapter 1, Section 4, Theorem 2.
-/

public section

namespace Matrix

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]

/-- Every matrix over a field has a reflexive generalized inverse: a matrix `X` with
`A * X * A = A` and `X * A * X = X`. -/
theorem exists_mul_mul_eq_and_mul_mul_eq (A : Matrix m n K) :
    ∃ X : Matrix n m K, A * X * A = A ∧ X * A * X = X := by
  obtain ⟨D, hD⟩ := exists_mul_mul_eq_self A
  refine ⟨D * A * D, ?_, ?_⟩
  · calc A * (D * A * D) * A = A * D * A * D * A := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hD, hD]
  · calc D * A * D * A * (D * A * D) = D * (A * D * A) * (D * A * D) := by
          simp only [Matrix.mul_assoc]
      _ = D * A * (D * A * D) := by rw [hD]
      _ = D * (A * D * A) * D := by simp only [Matrix.mul_assoc]
      _ = D * A * D := by rw [hD]

/-- **Bjerhammar's rank test.** A generalized inverse `X` of `A` (so `A * X * A = A`) is
reflexive, `X * A * X = X`, if and only if it has the same rank as `A`. -/
theorem mul_mul_eq_iff_rank_eq {A : Matrix m n K} {X : Matrix n m K} (h : A * X * A = A) :
    X * A * X = X ↔ X.rank = A.rank := by
  classical
  have hXA : A.rank ≤ (X * A).rank :=
    calc A.rank = (A * (X * A)).rank := by rw [← Matrix.mul_assoc, h]
      _ ≤ (X * A).rank := rank_mul_le_right _ _
  have hAX : A.rank ≤ X.rank :=
    calc A.rank = (A * X * A).rank := by rw [h]
      _ ≤ (A * X).rank := rank_mul_le_left _ _
      _ ≤ X.rank := rank_mul_le_right _ _
  constructor
  · intro hX
    refine le_antisymm ?_ hAX
    calc X.rank = (X * A * X).rank := by rw [hX]
      _ ≤ (X * A).rank := rank_mul_le_left _ _
      _ ≤ A.rank := rank_mul_le_right _ _
  · intro hr
    have hle : LinearMap.range (X * A).mulVecLin ≤ LinearMap.range X.mulVecLin := by
      rw [mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by
      rw [finrank_range_mulVecLin, finrank_range_mulVecLin]
      exact le_antisymm (rank_mul_le_left _ _) (by rw [hr]; exact hXA))
    have hXAXA : X * A * (X * A) = X * A := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A X A, h]
    have key : ∀ v, (X * A * X) *ᵥ v = X *ᵥ v := fun v => by
      have hv : X *ᵥ v ∈ LinearMap.range X.mulVecLin := ⟨v, by simp⟩
      rw [← heq] at hv
      obtain ⟨w, hw⟩ := hv
      simp only [mulVecLin_apply] at hw
      rw [← mulVec_mulVec, ← hw, mulVec_mulVec, hXAXA]
    exact ext_of_mulVec_single fun i => key _

end Matrix
