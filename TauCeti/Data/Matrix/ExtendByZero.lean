/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic

/-!
# Extension of matrices by zero

A rectangular matrix extends by zero along independent embeddings of its row and column
indices. Entries on the embedded rectangle are unchanged; a row or column outside that
rectangle vanishes. No finiteness, algebraic operations beyond zero, or decidable equality
of the index types are required.
-/

public section

namespace Matrix

variable {m n m' n' R : Type*} [Zero R]
  (M : Matrix m n R) (er : m ↪ m') (ec : n ↪ n')

/-- Extend a matrix by zero along independent row and column embeddings. -/
noncomputable def extendByZero : Matrix m' n' R :=
  of fun i j ↦ Function.extend er (fun x ↦ Function.extend ec (M x) 0 j) 0 i

/-- A row at an embedded index is the original row extended by zero. -/
theorem extendByZero_apply_row (i : m) (j : n') :
    M.extendByZero er ec (er i) j = Function.extend ec (M i) 0 j := by
  rw [extendByZero, of_apply, er.injective.extend_apply]

/-- Extension by zero retains every entry in the embedded rectangle. -/
@[simp]
theorem extendByZero_apply (i : m) (j : n) :
    M.extendByZero er ec (er i) (ec j) = M i j := by
  rw [extendByZero_apply_row, ec.injective.extend_apply]

/-- Rows outside the row embedding's image vanish. -/
@[simp]
theorem extendByZero_apply_of_notMem_range_left {i : m'} (hi : i ∉ Set.range er) (j : n') :
    M.extendByZero er ec i j = 0 := by
  rw [extendByZero, of_apply, Function.extend_apply' _ _ _ hi, Pi.zero_apply]

/-- Columns outside the column embedding's image vanish. -/
@[simp]
theorem extendByZero_apply_of_notMem_range_right (i : m') {j : n'}
    (hj : j ∉ Set.range ec) : M.extendByZero er ec i j = 0 := by
  by_cases hi : i ∈ Set.range er
  · obtain ⟨i, rfl⟩ := hi
    rw [extendByZero_apply_row, Function.extend_apply' _ _ _ hj, Pi.zero_apply]
  · exact M.extendByZero_apply_of_notMem_range_left er ec hi j

/-- A column at an embedded index is the original column extended by zero. -/
theorem extendByZero_apply_col (i : m') (j : n) :
    M.extendByZero er ec i (ec j) = Function.extend er (fun x ↦ M x j) 0 i := by
  by_cases hi : i ∈ Set.range er
  · obtain ⟨i, rfl⟩ := hi
    rw [extendByZero_apply, er.injective.extend_apply]
  · rw [extendByZero_apply_of_notMem_range_left _ _ _ hi,
      Function.extend_apply' _ _ _ hi, Pi.zero_apply]

/-- Restricting a zero extension to its original rectangle recovers the matrix. -/
@[simp]
theorem submatrix_extendByZero : (M.extendByZero er ec).submatrix er ec = M := by
  ext i j
  simp only [submatrix_apply, extendByZero_apply]

/-- Extension along identity embeddings leaves a matrix unchanged. -/
@[simp]
theorem extendByZero_refl :
    M.extendByZero (Function.Embedding.refl m) (Function.Embedding.refl n) = M := by
  ext i j
  simpa only [Function.Embedding.refl_apply] using
    M.extendByZero_apply (Function.Embedding.refl m) (Function.Embedding.refl n) i j

/-- Successive zero extensions combine into extension along the composite embeddings. -/
@[simp]
theorem extendByZero_extendByZero {m'' n'' : Type*} (er' : m' ↪ m'') (ec' : n' ↪ n'') :
    (M.extendByZero er ec).extendByZero er' ec' =
      M.extendByZero (er.trans er') (ec.trans ec') := by
  ext i j
  by_cases hi : i ∈ Set.range er'
  · obtain ⟨i, rfl⟩ := hi
    by_cases hj : j ∈ Set.range ec'
    · obtain ⟨j, rfl⟩ := hj
      rw [extendByZero_apply]
      by_cases hi : i ∈ Set.range er
      · obtain ⟨i, rfl⟩ := hi
        by_cases hj : j ∈ Set.range ec
        · obtain ⟨j, rfl⟩ := hj
          rw [extendByZero_apply]
          simpa only [Function.Embedding.trans_apply] using
            (extendByZero_apply M (er.trans er') (ec.trans ec') i j).symm
        · have hc : ec' j ∉ Set.range (ec.trans ec') := by
            simpa only [Set.mem_range, Function.Embedding.trans_apply, ec'.injective.eq_iff]
              using hj
          rw [M.extendByZero_apply_of_notMem_range_right er ec _ hj,
            M.extendByZero_apply_of_notMem_range_right (er.trans er') (ec.trans ec') _ hc]
      · have hc : er' i ∉ Set.range (er.trans er') := by
          simpa only [Set.mem_range, Function.Embedding.trans_apply, er'.injective.eq_iff]
            using hi
        rw [M.extendByZero_apply_of_notMem_range_left er ec hi,
          M.extendByZero_apply_of_notMem_range_left (er.trans er') (ec.trans ec') hc]
    · have hc : j ∉ Set.range (ec.trans ec') := by
        exact fun h ↦ hj (Set.range_comp_subset_range ec ec' h)
      rw [(M.extendByZero er ec).extendByZero_apply_of_notMem_range_right er' ec' _ hj,
        M.extendByZero_apply_of_notMem_range_right (er.trans er') (ec.trans ec') _ hc]
  · have hc : i ∉ Set.range (er.trans er') := by
      exact fun h ↦ hi (Set.range_comp_subset_range er er' h)
    rw [(M.extendByZero er ec).extendByZero_apply_of_notMem_range_left er' ec' hi,
      M.extendByZero_apply_of_notMem_range_left (er.trans er') (ec.trans ec') hc]

/-- Extension by zero commutes with finite sums of matrices. -/
@[simp]
theorem extendByZero_sum {A S : Type*} [AddCommMonoid S] (s : Finset A)
    (N : A → Matrix m n S) :
    (∑ a ∈ s, N a).extendByZero er ec = ∑ a ∈ s, (N a).extendByZero er ec := by
  ext i j
  by_cases hi : i ∈ Set.range er
  · obtain ⟨i, rfl⟩ := hi
    by_cases hj : j ∈ Set.range ec
    · obtain ⟨j, rfl⟩ := hj
      simp only [extendByZero_apply, Matrix.sum_apply]
    · simp [Matrix.sum_apply, hj]
  · simp [Matrix.sum_apply, hi]

end Matrix
