/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.Logic.Function.Extend

/-!
# Extension of matrices by zero

A rectangular matrix extends by zero along independent embeddings of its row and column
indices. Entries on the embedded rectangle are unchanged; a row or column outside that
rectangle vanishes. No finiteness, algebraic operations beyond zero, or decidable equality
of the index types are required.

A square matrix with no entries from the coordinates satisfying `p` to the others acts on the
extension by zero of a vector on those coordinates through its block on them
(`Matrix.mulVec_extend_val_zero_of_apply_eq_zero`).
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

/-- The entries of a zero extension lie in a set containing `0` exactly when the entries of the
original matrix do. -/
@[simp]
theorem extendByZero_mem_matrix_iff {S : Set R} (h0 : 0 ∈ S) :
    M.extendByZero er ec ∈ S.matrix ↔ M ∈ S.matrix := by
  refine ⟨fun h ↦ ?_, fun h ↦ Set.mem_matrix.2 fun i j ↦ ?_⟩
  · rw [← M.submatrix_extendByZero er ec]
    exact submatrix_mem_matrix h
  · rw [extendByZero_apply_eq_extend]
    refine Function.extend_mem (S := fun _ ↦ S) _ (fun p ↦ ?_) (fun p ↦ ?_) _
    · exact Set.mem_matrix.1 h p.1 p.2
    · rwa [Pi.zero_apply]

/-- Transposing a zero extension extends the transpose along the swapped embeddings. -/
@[simp]
theorem transpose_extendByZero : (M.extendByZero er ec)ᵀ = Mᵀ.extendByZero ec er := by
  ext j i
  rw [transpose_apply]
  by_cases hi : i ∈ Set.range er
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : j ∈ Set.range ec
    · obtain ⟨b, rfl⟩ := hj
      rw [extendByZero_apply, extendByZero_apply, transpose_apply]
    · rw [extendByZero_apply_of_notMem_range_right _ _ _ _ hj,
        extendByZero_apply_of_notMem_range_left _ _ _ hj]
  · rw [extendByZero_apply_of_notMem_range_left _ _ _ hi,
      extendByZero_apply_of_notMem_range_right _ _ _ _ hi]

/-- Applying an entrywise map that preserves zero commutes with extension by zero. -/
@[simp]
theorem extendByZero_map {S : Type*} [Zero S] {f : R → S} (hf : f 0 = 0) :
    (M.extendByZero er ec).map f = (M.map f).extendByZero er ec := by
  ext i j
  rw [map_apply]
  by_cases hi : i ∈ Set.range er
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : j ∈ Set.range ec
    · obtain ⟨b, rfl⟩ := hj
      rw [extendByZero_apply, extendByZero_apply, map_apply]
    · rw [extendByZero_apply_of_notMem_range_right _ _ _ _ hj,
        extendByZero_apply_of_notMem_range_right _ _ _ _ hj, hf]
  · rw [extendByZero_apply_of_notMem_range_left _ _ _ hi,
      extendByZero_apply_of_notMem_range_left _ _ _ hi, hf]

/-- Extension along identity embeddings leaves a matrix unchanged. -/
@[simp]
theorem extendByZero_refl :
    M.extendByZero (Function.Embedding.refl m) (Function.Embedding.refl n) = M := by
  ext i j
  simpa only [Function.Embedding.refl_apply] using
    M.extendByZero_apply (Function.Embedding.refl m) (Function.Embedding.refl n) i j

/-- Extension by zero along bijections reindexes the rows and columns by their inverses. -/
@[simp]
theorem extendByZero_toEmbedding (er : m ≃ m') (ec : n ≃ n') :
    M.extendByZero er.toEmbedding ec.toEmbedding = M.submatrix er.symm ec.symm := by
  ext i j
  simpa only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply, submatrix_apply] using
    M.extendByZero_apply er.toEmbedding ec.toEmbedding (er.symm i) (ec.symm j)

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

/-- Extension by zero commutes with scalar multiplication. -/
@[simp]
theorem extendByZero_smul {α : Type*} [SMulZeroClass α R] (c : α) :
    (c • M).extendByZero er ec = c • M.extendByZero er ec := by
  -- Scalar multiplication is the entrywise map `x ↦ c • x`, which preserves zero.
  have h : c • M = M.map fun x ↦ c • x := ext fun i j ↦ by rw [Matrix.smul_apply, map_apply]
  rw [h, ← extendByZero_map _ _ _ (smul_zero c)]
  ext i j
  rw [map_apply, Matrix.smul_apply]

/-- Extension by zero is multiplicative: extending the factors along embeddings that agree on the
inner index extends the product. -/
theorem extendByZero_mul {l o l' o' S : Type*} [Fintype n] [Fintype n']
    [NonUnitalNonAssocSemiring S] (M : Matrix l n S) (N : Matrix n o S) (el : l ↪ l')
    (en : n ↪ n') (eo : o ↪ o') :
    (M * N).extendByZero el eo = M.extendByZero el en * N.extendByZero en eo := by
  ext i j
  by_cases hi : i ∈ Set.range el
  swap
  · simp [Matrix.mul_apply, extendByZero_apply_of_notMem_range_left _ _ _ hi]
  by_cases hj : j ∈ Set.range eo
  swap
  · simp [Matrix.mul_apply, extendByZero_apply_of_notMem_range_right _ _ _ _ hj]
  obtain ⟨a, rfl⟩ := hi
  obtain ⟨b, rfl⟩ := hj
  have h := submatrix_mul_of_injective (M.extendByZero el en) (N.extendByZero en eo) el en eo
    en.injective fun _ k hk ↦ by_contra fun hk' ↦
      hk (extendByZero_apply_of_notMem_range_right _ _ _ _ hk')
  rw [submatrix_extendByZero, submatrix_extendByZero] at h
  rw [extendByZero_apply, ← h, submatrix_apply]

/-- Multiplying a zero extension on both sides only sees the rows and columns of the outer factors
along the embeddings: `L * N.extendByZero er ec * K = L.submatrix id er * N * K.submatrix ec id`. -/
theorem mul_extendByZero_mul {l p S : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    [NonUnitalNonAssocSemiring S] (L : Matrix l m' S) (N : Matrix m n S) (K : Matrix n' p S) :
    L * N.extendByZero er ec * K = L.submatrix id er * N * K.submatrix ec id := by
  have hr := submatrix_mul_of_injective_right L (N.extendByZero er ec) id er ec er.injective
    fun _ _ h ↦ by_contra fun h' ↦ h (extendByZero_apply_of_notMem_range_left _ _ _ h' _)
  have hc := submatrix_mul_of_injective (L * N.extendByZero er ec) K id ec id ec.injective
    fun _ k h ↦ by_contra fun h' ↦ h <| by
      simp [Matrix.mul_apply, extendByZero_apply_of_notMem_range_right _ _ _ _ h']
  rwa [hr, submatrix_extendByZero, submatrix_id_id] at hc

/-- The conjugate transpose of a zero extension extends the conjugate transpose along the swapped
embeddings. -/
@[simp]
theorem conjTranspose_extendByZero {S : Type*} [AddMonoid S] [StarAddMonoid S]
    (M : Matrix m n S) : (M.extendByZero er ec)ᴴ = Mᴴ.extendByZero ec er := by
  rw [conjTranspose, transpose_extendByZero, extendByZero_map _ _ _ (star_zero _), conjTranspose]

/-- If a square matrix `M` has no entries in the rows outside `p` and the columns in `p`, then
it acts on the extension by zero of a vector `v` on the coordinates in `p` through its block on
them. -/
theorem mulVec_extend_val_zero_of_apply_eq_zero {n S : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring S] {p : n → Prop} [DecidablePred p] {M : Matrix n n S}
    (hM : ∀ i j, ¬ p i → p j → M i j = 0) (v : {i // p i} → S) :
    M *ᵥ Function.extend Subtype.val v 0 = Function.extend Subtype.val (M.toBlock p p *ᵥ v) 0 := by
  rw [mulVec_extend_zero Subtype.val_injective]
  have hcomp : (M.submatrix id Subtype.val *ᵥ v) ∘ Subtype.val = M.toBlock p p *ᵥ v := by
    ext i
    rw [Function.comp_apply, ← submatrix_mulVec_apply, toBlock]
  rw [← hcomp]
  refine (Function.extend_comp_eq_of_forall_notMem_range fun i hi ↦ ?_).symm
  have hni : ¬ p i := fun h ↦ hi ⟨⟨i, h⟩, rfl⟩
  rw [mulVec_apply_eq_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [submatrix_apply, id_eq, hM i j hni j.property, zero_mul]

end Matrix
