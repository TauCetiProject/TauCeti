/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Matrix.Mul
/-!
# Row-support equalities and remainder bounds for matrix-vector products

A coordinate of a matrix-vector product only reads the vector at the nonzero entries of the
corresponding row. Over a nonunital seminormed ring, componentwise bounds on a remainder at the
nonzero entries of a row bound the norm of the transformed remainder by the sum of the entry
norms times those bounds.
-/
public section
open scoped BigOperators Matrix
namespace Matrix

/-- A coordinate of a matrix-vector product only reads the vector at the nonzero entries of
that row. -/
theorem mulVec_apply_congr_of_ne_zero {R ι κ : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype ι] (A : Matrix κ ι R) (x y : ι → R) (j : κ)
    (h : ∀ i, A j i ≠ 0 → x i = y i) :
    (A *ᵥ x) j = (A *ᵥ y) j := by
  rw [mulVec_apply_eq_sum, mulVec_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : A j i = 0
  · simp [hz]
  · rw [h i hz]

/-- Componentwise remainder bounds at nonzero entries bound the norm of a matrix-transformed
remainder by the row sum of the entry norms times those bounds. -/
theorem norm_mulVec_sub_le {R ι κ : Type*} [NonUnitalSeminormedRing R] [Fintype ι]
    (A : Matrix κ ι R) (x y : ι → R) (E : ι → ℝ) (j : κ)
    (h : ∀ i, A j i ≠ 0 → ‖x i - y i‖ ≤ E i) :
    ‖(A *ᵥ x) j - (A *ᵥ y) j‖ ≤ ∑ i, ‖A j i‖ * E i := by
  rw [← Pi.sub_apply, ← mulVec_sub, mulVec_apply_eq_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases hz : A j i = 0
  · simp [hz]
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h i hz) (norm_nonneg _))

end Matrix
