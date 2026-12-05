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
  of (Function.extend er (fun x ↦ Function.extend ec (M x) 0) 0)

/-- Extension by zero sends the zero matrix to the zero matrix. -/
@[simp]
theorem extendByZero_zero : (0 : Matrix m n R).extendByZero er ec = 0 := by
  have hrow (x : m) : (0 : Matrix m n R) x = 0 := by
    funext y
    exact Matrix.zero_apply x y
  ext i j
  simp only [extendByZero, of_apply, hrow, Pi.zero_def, Function.extend_const,
    Matrix.zero_apply]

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
  rw [extendByZero, of_apply, Function.extend_apply' _ _ _ hi]
  simp only [Pi.zero_apply]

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
  have hz : Function.extend ec' (0 : n' → R) 0 = 0 := by
    simpa only [Pi.zero_def] using Function.extend_const ec' (0 : R)
  have hzComp : (fun v : n' → R ↦ Function.extend ec' v 0) ∘
      (0 : m' → n' → R) = (0 : m' → n'' → R) := by
    funext _
    exact hz
  have hr (x : m') :
      Function.extend ec' (Function.extend er (fun a ↦ Function.extend ec (M a) 0) 0 x) 0 =
        Function.extend er
          (fun a ↦ Function.extend ec' (Function.extend ec (M a) 0) 0) 0 x := by
    have h := Function.apply_extend (g := fun a ↦ Function.extend ec (M a) 0)
      (fun v : n' → R ↦ Function.extend ec' v 0) er 0 x
    rw [hzComp] at h
    exact h
  have hrow (x : m') : (M.extendByZero er ec) x =
      Function.extend er (fun a ↦ Function.extend ec (M a) 0) 0 x := by
    funext y
    rw [extendByZero, of_apply]
  ext i j
  rw [extendByZero, of_apply]
  simp_rw [hrow, hr]
  simp only [extendByZero, of_apply, Function.Embedding.coe_trans,
    er.injective.extend_comp er'.injective, ec.injective.extend_comp ec'.injective,
    Pi.zero_comp]

/-- Extension by zero preserves addition without requiring associativity or commutativity. -/
@[simp]
theorem extendByZero_add {S : Type*} [AddZeroClass S] (M N : Matrix m n S) :
    (M + N).extendByZero er ec = M.extendByZero er ec + N.extendByZero er ec := by
  ext i j
  by_cases hi : i ∈ Set.range er
  · obtain ⟨i, rfl⟩ := hi
    by_cases hj : j ∈ Set.range ec
    · obtain ⟨j, rfl⟩ := hj
      simp only [extendByZero_apply, Matrix.add_apply]
    · simp [Matrix.add_apply, hj]
  · simp [Matrix.add_apply, hi]

/-- Extension by zero commutes with finite sums of matrices. -/
@[simp]
theorem extendByZero_sum {A S : Type*} [AddCommMonoid S] (s : Finset A)
    (N : A → Matrix m n S) :
    (∑ a ∈ s, N a).extendByZero er ec = ∑ a ∈ s, (N a).extendByZero er ec := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, extendByZero_zero]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, extendByZero_add, ih]

end Matrix
