/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Matrix.Mul
/-!
# Remainder bounds for coordinates of matrix-vector products

Over a nonunital seminormed ring, componentwise bounds on a remainder at the nonzero entries of a
row bound the difference of the corresponding coordinates of two matrix-vector products by the
sum of the entry norms times those bounds.
-/
public section
open scoped BigOperators Matrix
namespace Matrix

/-- Componentwise remainder bounds at the nonzero entries of row `j` bound the difference of the
`j`-th coordinates of two matrix-vector products by the row sum of the entry norms times those
bounds. -/
theorem norm_mulVec_apply_sub_mulVec_apply_le {R ι κ : Type*} [NonUnitalSeminormedRing R]
    [Fintype ι] (A : Matrix κ ι R) (x y : ι → R) (E : ι → ℝ) (j : κ)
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
