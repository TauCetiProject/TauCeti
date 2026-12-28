/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block

/-!
# Multiplying a vector by a block diagonal matrix

The coordinate formula for blocks of varying sizes lets one project a matrix action onto a
single block. In particular it identifies the semilinear action on a block after applying a
ring homomorphism to the coordinates of the vector.
-/

public section

namespace Matrix

/-- The component of a block diagonal matrix product in row block `i` uses only the
corresponding column block of the input vector. -/
@[simp]
theorem blockDiagonal'_mulVec_apply {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NonUnitalNonAssocSemiring R] {η κ : ι → Type*} [∀ i, Fintype (κ i)]
    (M : ∀ i, Matrix (η i) (κ i) R) (x : (Σ i, κ i) → R) (i : ι) (j : η i) :
    (blockDiagonal' M *ᵥ x) ⟨i, j⟩ = (M i *ᵥ (x ∘ Sigma.mk i)) j := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma, blockDiagonal'_apply', Function.comp_apply]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
  simp

end Matrix
