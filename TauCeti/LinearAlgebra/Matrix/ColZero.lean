/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# A column-zero matrix ideal

`Matrix.colZero` is the left `Ideal` of matrices vanishing in a fixed column.
`Matrix.not_isTwoSided_colZero` shows that over a nontrivial semiring this ideal is
not two-sided if there is another column.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]

/-- The left ideal of matrices whose column `j` vanishes. -/
def colZero (j : n) : Ideal (Matrix n n R) :=
  Ideal.torsionOf _ _ (Matrix.single j j (1 : R))

/-- Membership in `colZero j` means that column `j` vanishes. -/
@[simp] theorem mem_colZero_iff {j : n} {A : Matrix n n R} : A ∈ colZero j ↔ ∀ i, A i j = 0 := by
  rw [colZero, Ideal.mem_torsionOf_iff, smul_eq_mul]
  constructor
  · intro h i
    have hi := congrFun (congrFun h i) j
    simpa only [Matrix.mul_single_apply_same, mul_one, Matrix.zero_apply] using hi
  · intro h
    ext i k
    by_cases hk : k = j
    · subst k
      simp only [Matrix.mul_single_apply_same, mul_one, h, Matrix.zero_apply]
    · simpa only [Matrix.zero_apply] using Matrix.mul_single_apply_of_ne 1 j j i k hk A

/-- The underlying set of `colZero j` consists of matrices with zero column `j`. -/
@[simp] theorem coe_colZero (j : n) :
    (colZero (R := R) j : Set (Matrix n n R)) = {A | ∀ i, A i j = 0} := by
  ext A
  simp only [SetLike.mem_coe, mem_colZero_iff, Set.mem_ofPred_eq]

/-- A matrix unit in a different column belongs to the column-zero ideal. -/
theorem single_mem_colZero_of_ne {j k : n} (h : j ≠ k) (i : n) (a : R) :
    Matrix.single i k a ∈ colZero j := by
  rw [mem_colZero_iff]
  intro x
  exact Matrix.single_apply_of_col_ne i x (Ne.symm h) a

/-- With distinct columns `j` and `k`, the unit in entry `(i, k)` belongs to `colZero j`,
but its right product with the unit in entry `(k, j)` does not. -/
theorem single_mem_colZero_and_mul_notMem [Nontrivial R] {j k : n} (h : j ≠ k) (i : n) :
    Matrix.single i k (1 : R) ∈ colZero j ∧
      Matrix.single i k (1 : R) * Matrix.single k j 1 ∉ colZero j := by
  refine ⟨single_mem_colZero_of_ne h i 1, ?_⟩
  rw [Matrix.single_mul_single_same, mul_one, mem_colZero_iff]
  intro hz
  exact one_ne_zero (by simpa only [Matrix.single_apply_same] using hz i)

/-- If there is a second index, the ideal of matrices vanishing in column `j` is
not two-sided. -/
theorem not_isTwoSided_colZero [Nontrivial R] {j k : n} (h : j ≠ k) :
    ¬ (colZero (R := R) j).IsTwoSided := by
  intro ht
  obtain ⟨hm, hn⟩ := single_mem_colZero_and_mul_notMem (R := R) h j
  exact hn (Ideal.mul_mem_right (Matrix.single k j 1) (colZero j) hm)

end Matrix

