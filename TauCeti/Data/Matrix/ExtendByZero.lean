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

end Matrix
