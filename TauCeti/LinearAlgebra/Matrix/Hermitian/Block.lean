/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Blocks of Hermitian block matrices

A Hermitian matrix indexed by `m ⊕ n` has its lower-left block equal to the conjugate transpose
of its upper-right block, so it is the block matrix `fromBlocks P u uᴴ D` of its blocks.

## Main results

* `Matrix.IsHermitian.toBlocks₂₁_eq`: `M.toBlocks₂₁ = M.toBlocks₁₂ᴴ`.
* `Matrix.IsHermitian.fromBlocks_toBlocks`:
  `fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ M.toBlocks₂₂ = M`.
-/

public section

namespace Matrix

variable {m n α : Type*} [Star α] {M : Matrix (m ⊕ n) (m ⊕ n) α}

/-- The lower-left block of a Hermitian block matrix is the conjugate transpose of its upper-right
block. -/
theorem IsHermitian.toBlocks₂₁_eq (hM : M.IsHermitian) : M.toBlocks₂₁ = M.toBlocks₁₂ᴴ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, hM.apply]

/-- A Hermitian block matrix is the block matrix of its diagonal blocks, its upper-right block and
the conjugate transpose of that block. -/
theorem IsHermitian.fromBlocks_toBlocks (hM : M.IsHermitian) :
    Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ M.toBlocks₂₂ = M := by
  rw [← hM.toBlocks₂₁_eq, Matrix.fromBlocks_toBlocks]

end Matrix
