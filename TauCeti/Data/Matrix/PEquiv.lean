/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.PEquiv

/-!
# Matrices of bijections

A bijection `σ : m ≃ n` has the matrix `σ.toPEquiv.toMatrix` (Mathlib's `PEquiv.toMatrix`), whose
entry in row `i` and column `j` is `1` when `σ i = j` and `0` otherwise; for `m = n` this is the
permutation matrix `Equiv.Perm.permMatrix`. This file recognises these matrices from their entries,
with no finiteness assumption on the index types: a matrix is the matrix of a bijection exactly
when its entries are `0` or `1` and each row and each column contains exactly one entry `1`
(`Matrix.exists_toMatrix_toPEquiv_eq_iff`). The bijection sends a row to the column of its entry
`1`.

The recognition is what identifies the operators between spaces of null families whose matrices
have this shape with the reindexings of the index set.

The entries must have `1 ≠ 0` for the forward direction: over the zero ring every entry is `1`,
and the matrix of the identity of a two-element type has two entries `1` in each row.
The converse direction needs no such hypothesis (`Matrix.exists_toMatrix_toPEquiv_eq`).
-/

public section

namespace Matrix

variable {m n α : Type*} [DecidableEq n] [Zero α] [One α]

/-- A matrix whose entries are `0` or `1`, with exactly one entry `1` in each row and in each
column, is the matrix `σ.toPEquiv.toMatrix` of a bijection `σ` from the rows to the columns. -/
theorem exists_toMatrix_toPEquiv_eq {A : Matrix m n α} (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hrow : ∀ i, ∃! j, A i j = 1) (hcol : ∀ j, ∃! i, A i j = 1) :
    ∃ σ : m ≃ n, σ.toPEquiv.toMatrix = A := by
  choose f hf hfu using hrow
  choose g hg hgu using hcol
  refine ⟨⟨f, g, fun i ↦ (hgu (f i) i (hf i)).symm, fun j ↦ (hfu (g j) j (hg j)).symm⟩,
    ext fun i j ↦ ?_⟩
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.coe_fn_mk, Option.mem_def,
    Option.some.injEq]
  by_cases h : f i = j
  · subst h
    simp [hf]
  · simp only [h, ite_false]
    exact ((h01 i j).resolve_right fun h1 ↦ h (hfu i j h1).symm).symm

/-- **Matrices of bijections.** When `1 ≠ 0`, a matrix is the matrix `σ.toPEquiv.toMatrix` of a
bijection `σ` exactly when its entries are `0` or `1` and each row and each column contains
exactly one entry `1`. -/
theorem exists_toMatrix_toPEquiv_eq_iff [NeZero (1 : α)] {A : Matrix m n α} :
    (∃ σ : m ≃ n, σ.toPEquiv.toMatrix = A) ↔
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i, ∃! j, A i j = 1) ∧ ∀ j, ∃! i, A i j = 1 := by
  refine ⟨?_, fun ⟨h01, hrow, hcol⟩ ↦ exists_toMatrix_toPEquiv_eq h01 hrow hcol⟩
  rintro ⟨σ, rfl⟩
  have hentry (i : m) (j : n) : σ.toPEquiv.toMatrix i j = (1 : α) ↔ σ i = j := by
    by_cases h : σ i = j <;> simp [PEquiv.toMatrix_apply, h]
  refine ⟨fun i j ↦ ?_, fun i ↦ ⟨σ i, (hentry i _).2 rfl, fun j hj ↦ ((hentry i j).1 hj).symm⟩,
    fun j ↦ ⟨σ.symm j, (hentry _ j).2 (σ.apply_symm_apply j),
      fun i hi ↦ σ.eq_symm_apply.2 ((hentry i j).1 hi)⟩⟩
  by_cases h : σ i = j <;> simp [PEquiv.toMatrix_apply, h]

end Matrix
