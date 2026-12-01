/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Analysis.Matrix.LDL

/-!
# Block-triangular Gram–Schmidt orthonormalization for matrices

For an `n × k` matrix `X` over `𝕜 = ℝ` or `ℂ` (`[RCLike 𝕜]`) with linearly independent columns
(`Function.Injective X.mulVec`) and a column weight `wt : k → α` valued in a preorder `α`,
normalizing the positive-definite Gram matrix `Xᴴ * X` in a linear order refining `wt` produces an
invertible `k × k` matrix `b : GL k 𝕜` that is block upper triangular for `wt`
(`b.val.BlockTriangular wt`, i.e. `b.val i j = 0` whenever `wt j < wt i`) and renders the columns
of `X * b.val` orthonormal (`(X * b.val)ᴴ * (X * b.val) = 1`).

## Main results

* `Matrix.exists_blockTriangular_conjTranspose_mul_self_eq_one_of_injective`: if
  `X : Matrix n k 𝕜` has injective `X.mulVec` and `wt : k → α` is a column weight into a preorder,
  there is `b : GL k 𝕜` with `b.val.BlockTriangular wt` and `(X * b.val)ᴴ * (X * b.val) = 1`.

## Provenance

Adapted from `New.exists_orthonormal_mul` in
`grh/src/Lib/General/LinearAlgebra/PolarDecomposition.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/LinearAlgebra/PolarDecomposition.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), which builds on Mathlib's `LDL.lowerInv`
and `IsWellFounded.wellOrderExtension`. Here the result is generalized from `ℂ` to `[RCLike 𝕜]`,
from left-invertibility to injectivity of `X.mulVec`, and from a linear order to any `[Preorder α]`,
using `Matrix.PosDef.exists_isUpperTriangular_conjTranspose_mul_mul_eq_one` with a lexicographic
order refinement combining the strict-predecessor count and a `Fin` tie-breaker.
-/

public section

namespace Matrix

open scoped ComplexOrder

variable {𝕜 n k α : Type*} [RCLike 𝕜] [Fintype n] [Fintype k] [DecidableEq k] [Preorder α]

/-- **Block-triangular Gram–Schmidt orthonormalization.** If `X : Matrix n k 𝕜` over `ℝ` or `ℂ` has
injective `X.mulVec` and `wt : k → α` is a column weight into a preorder, then there is an
invertible `b : GL k 𝕜`, block upper triangular for `wt`, such that the columns of `X * b.val` are
orthonormal: `(X * b.val)ᴴ * (X * b.val) = 1`. -/
theorem exists_blockTriangular_conjTranspose_mul_self_eq_one_of_injective (wt : k → α)
    {X : Matrix n k 𝕜} (hX : Function.Injective X.mulVec) :
    ∃ b : GL k 𝕜, b.val.BlockTriangular wt ∧ (X * b.val)ᴴ * (X * b.val) = 1 := by
  classical
  -- Refine the preorder `wt` to a linear order on `k` via `(strict-predecessor count, Fin index)`.
  let rank : k → ℕ := fun i ↦ (Finset.univ.filter fun j : k ↦ wt j < wt i).card
  let e : k ≃ Fin (Fintype.card k) := Fintype.equivFin k
  let key : k → ℕ ×ₗ Fin (Fintype.card k) := fun i ↦ toLex (rank i, e i)
  have hkey_inj : Function.Injective key := fun i j h ↦
    e.injective (congrArg (fun p ↦ (ofLex p).2) h)
  let _ : LinearOrder k := LinearOrder.lift' key hkey_inj
  have h_lt_iff (i j : k) : i < j ↔ key i < key j := Iff.rfl
  obtain ⟨P, hP_tri, hP⟩ :=
    (PosDef.conjTranspose_mul_self X hX).exists_isUpperTriangular_conjTranspose_mul_mul_eq_one
  have h_orth : (X * P)ᴴ * (X * P) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc]
    convert (by simpa only [Matrix.mul_assoc] using hP)
  have h_tri : P.BlockTriangular wt := by
    intro i j hij
    have hrank : rank j < rank i := by
      refine Finset.card_lt_card ⟨fun l hl ↦ ?_, fun hsub ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact hl.trans hij
      · have hj : j ∈ Finset.univ.filter fun l : k ↦ wt l < wt i := by simp [hij]
        have := hsub hj
        simp at this
    have h_lt : j < i := (h_lt_iff j i).mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hrank))
    exact hP_tri h_lt
  have h_inv : (X * P)ᴴ * X * P = 1 := by rw [Matrix.mul_assoc, h_orth]
  refine ⟨Units.mkOfMulEqOne P _ (mul_eq_one_symm h_inv), ?_, ?_⟩
  · simpa only [Units.val_mkOfMulEqOne] using h_tri
  · simpa only [Units.val_mkOfMulEqOne] using h_orth

end Matrix
