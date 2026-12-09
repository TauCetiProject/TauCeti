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

/-- Entries of a zero-extended matrix are obtained by extension along the product embedding. -/
theorem extendByZero_apply_eq_extend (i : m') (j : n') :
    M.extendByZero er ec i j =
      Function.extend (er.prodMap ec) (fun p ↦ M p.1 p.2) 0 (i, j) := by
  by_cases hi : i ∈ Set.range er
  · obtain ⟨i, rfl⟩ := hi
    by_cases hj : j ∈ Set.range ec
    · obtain ⟨j, rfl⟩ := hj
      rw [extendByZero_apply]
      exact ((er.prodMap ec).injective.extend_apply (fun p ↦ M p.1 p.2) 0 (i, j)).symm
    · have hp : (er i, j) ∉ Set.range (er.prodMap ec) := by
        rintro ⟨⟨a, b⟩, h⟩
        exact hj ⟨b, congrArg Prod.snd h⟩
      rw [extendByZero_apply_of_notMem_range_right _ _ _ _ hj,
        Function.extend_apply' _ _ _ hp, Pi.zero_apply]
  · have hp : (i, j) ∉ Set.range (er.prodMap ec) := by
      rintro ⟨⟨a, b⟩, h⟩
      exact hi ⟨a, congrArg Prod.fst h⟩
    rw [extendByZero_apply_of_notMem_range_left _ _ _ hi,
      Function.extend_apply' _ _ _ hp, Pi.zero_apply]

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
  simp_rw [extendByZero_apply_eq_extend]
  simpa only [Function.Embedding.coe_prodMap, Function.Embedding.coe_trans,
    Prod.map_comp_map, Pi.zero_comp] using
    congrFun ((er.prodMap ec).injective.extend_comp (er'.prodMap ec').injective
      (fun p ↦ M p.1 p.2) (0 : m'' × n'' → R)).symm (i, j)

omit er ec in
/-- Extending by zero along equivalences is reindexing by the inverse equivalences. -/
@[simp]
theorem extendByZero_equiv (em : m ≃ m') (en : n ≃ n') :
    M.extendByZero em.toEmbedding en.toEmbedding = M.submatrix em.symm en.symm := by
  ext i j
  simpa using M.extendByZero_apply em.toEmbedding en.toEmbedding (em.symm i) (en.symm j)

/-- Relabelling a zero-extended matrix by equivalences composes the embeddings. -/
theorem submatrix_extendByZero_equiv {m'' n'' : Type*} (em' : m' ≃ m'') (en' : n' ≃ n'') :
    (M.extendByZero er ec).submatrix em'.symm en'.symm =
      M.extendByZero (er.trans em'.toEmbedding) (ec.trans en'.toEmbedding) := by
  rw [← extendByZero_equiv, extendByZero_extendByZero]

omit er ec in
/-- Extending a relabelled matrix by zero composes the equivalences with the embeddings. -/
theorem extendByZero_submatrix_equiv {m₀ n₀ : Type*} (em : m ≃ m₀) (en : n ≃ n₀)
    (er' : m₀ ↪ m') (ec' : n₀ ↪ n') :
    (M.submatrix em.symm en.symm).extendByZero er' ec' =
      M.extendByZero (em.toEmbedding.trans er') (en.toEmbedding.trans ec') := by
  rw [← extendByZero_equiv, extendByZero_extendByZero]

/-- Extension by zero preserves addition without requiring associativity or commutativity. -/
@[simp]
theorem extendByZero_add {S : Type*} [AddZeroClass S] (M N : Matrix m n S) :
    (M + N).extendByZero er ec = M.extendByZero er ec + N.extendByZero er ec := by
  ext i j
  simp only [extendByZero_apply_eq_extend, Matrix.add_apply]
  simpa only [add_zero, Pi.add_def] using
    congrFun (Function.extend_add (er.prodMap ec) (fun p ↦ M p.1 p.2)
      (fun p ↦ N p.1 p.2) (0 : m' × n' → S) 0) (i, j)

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
