/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Blocks of a square matrix along a finite set of indices and its complement

Let `M` be a square matrix and `X` a finite set of its indices. Reindexed along `X` and its
complement, the shifted matrix `θ • 1 - M` is the block matrix built from the blocks
`Matrix.toBlock` of `M`: the shifted principal blocks on the diagonal and the negated mixed blocks
off the diagonal.

## Main results

* `Matrix.exists_submatrix_toBlock`: reindexed along a finite set `X` of indices and its
  complement, any square matrix is the block matrix of its `Matrix.toBlock` blocks along `X`,
  `Xᶜ`, with a reindexing equivalence that restricts to the inclusions of `X` and of `Xᶜ`.
* `Matrix.exists_submatrix_smul_one_sub`: the same decomposition for the shifted matrix
  `θ • 1 - M`, with negated mixed blocks.

## Provenance

The block decomposition is from Vilin97's formalization of star complements in
[TauCetiProject/TauCeti#58416](https://github.com/TauCetiProject/TauCeti/pull/58416), where it is
stated for the adjacency matrix of a graph.
-/

public section

namespace Matrix

variable {V R : Type*}

/-- Reindexed along a finite set `X` of indices and its complement, any square matrix is the
block matrix of its `Matrix.toBlock` blocks along `X` and `Xᶜ`. The reindexing equivalence
restricts to the inclusions of `X` and of `Xᶜ`. This is a plain reindexing fact, involving no
algebraic structure. -/
theorem exists_submatrix_toBlock [Fintype V] [DecidableEq V] (M : Matrix V V R) (X : Finset V) :
    ∃ e : X ⊕ ↥Xᶜ ≃ V, (∀ x : X, e (.inl x) = x) ∧ (∀ x : ↥Xᶜ, e (.inr x) = x) ∧
      M.submatrix e e =
        fromBlocks (M.toBlock (· ∈ X) (· ∈ X))
          (M.toBlock (· ∈ X) (· ∈ Xᶜ))
          (M.toBlock (· ∈ Xᶜ) (· ∈ X))
          (M.toBlock (· ∈ Xᶜ) (· ∈ Xᶜ)) := by
  let e : X ⊕ ↥Xᶜ ≃ V :=
    ((Equiv.refl X).sumCongr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)).trans
      (Equiv.sumCompl (· ∈ X))
  have hinl (x : X) : e (.inl x) = x := by simp [e]
  have hinr (x : ↥Xᶜ) : e (.inr x) = x := by simp [e]
  refine ⟨e, hinl, hinr, ?_⟩
  ext (x | x) (y | y) <;>
    simp only [submatrix_apply, hinl, hinr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂]

/-- Reindexed along a finite set `X` of indices and its complement, the shifted matrix `θ • 1 - M`
is the block matrix whose diagonal blocks are the shifted principal blocks of `M` and whose
off-diagonal blocks are the negated mixed blocks of `M`. The blocks are Mathlib's `Matrix.toBlock`
of `M`. The reindexing equivalence restricts to the inclusions of `X` and of `Xᶜ`. -/
theorem exists_submatrix_smul_one_sub [Fintype V] [DecidableEq V] [NonAssocRing R]
    (θ : R) (M : Matrix V V R) (X : Finset V) :
    ∃ e : X ⊕ ↥Xᶜ ≃ V, (∀ x : X, e (.inl x) = x) ∧ (∀ x : ↥Xᶜ, e (.inr x) = x) ∧
      (θ • (1 : Matrix V V R) - M).submatrix e e =
        fromBlocks (θ • 1 - M.toBlock (· ∈ X) (· ∈ X))
          (-M.toBlock (· ∈ X) (· ∈ Xᶜ))
          (-M.toBlock (· ∈ Xᶜ) (· ∈ X))
          (θ • 1 - M.toBlock (· ∈ Xᶜ) (· ∈ Xᶜ)) := by
  let e : X ⊕ ↥Xᶜ ≃ V :=
    ((Equiv.refl X).sumCongr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)).trans
      (Equiv.sumCompl (· ∈ X))
  have hinl (x : X) : e (.inl x) = x := by simp [e]
  have hinr (x : ↥Xᶜ) : e (.inr x) = x := by simp [e]
  refine ⟨e, hinl, hinr, ?_⟩
  have hne (x : X) (y : ↥Xᶜ) : (x : V) ≠ y :=
    fun h ↦ (Finset.mem_compl.mp y.property) (h ▸ x.property)
  have hne' (x : ↥Xᶜ) (y : X) : (x : V) ≠ y := (hne y x).symm
  ext (x | x) (y | y) <;>
    simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, hinl, hinr,
      Matrix.one_apply, Subtype.ext_iff, hne, hne', ite_false, smul_zero, zero_sub,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]

end Matrix
