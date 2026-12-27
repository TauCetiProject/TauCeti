/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.Algebra.Resolvent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal

/-!
# Inverses and resolvents of block diagonal matrices

The inverse of a block diagonal matrix with invertible blocks is block diagonal with the inverse
blocks. Consequently the resolvent of a matrix that is block diagonal after a change of basis is
computed block by block.

## Main results

* `Matrix.inv_blockDiagonal'`: the inverse of a block diagonal matrix with invertible blocks.
* `TauCeti.inv_smul_one_sub_conj_reindex_blockDiagonal'`: the resolvent of a matrix in block
  diagonal form after a change of basis.
-/

public section

open Matrix

variable {n ι K : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι] {m : ι → Type*}
  [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)] [CommRing K]

/-- The inverse of a block diagonal matrix with invertible blocks is block diagonal with the
inverse blocks. -/
theorem Matrix.inv_blockDiagonal' [Fintype ι] {M : ∀ k, Matrix (m k) (m k) K}
    (hM : ∀ k, IsUnit (M k)) : (blockDiagonal' M)⁻¹ = blockDiagonal' fun k ↦ (M k)⁻¹ := by
  simpa only [coe_units_inv, TauCeti.coe_blockDiagonal'GL, IsUnit.unit_spec] using
    TauCeti.coe_blockDiagonal'GL_inv fun k ↦ (hM k).unit

namespace TauCeti

/-- **The resolvent after a change of basis.** If `A = Z (⊕ₖ Jₖ) Z⁻¹` for an invertible `Z` and
blocks `Jₖ` with `z I - Jₖ` invertible, then `(z I - A)⁻¹ = Z (⊕ₖ (z I - Jₖ)⁻¹) Z⁻¹`. -/
theorem inv_smul_one_sub_conj_reindex_blockDiagonal' [Finite ι] (e : (Σ k, m k) ≃ n)
    {Z : Matrix n n K} (hZ : IsUnit Z) (J : ∀ k, Matrix (m k) (m k) K) {z : K}
    (hJ : ∀ k, IsUnit (z • (1 : Matrix (m k) (m k) K) - J k)) :
    (z • (1 : Matrix n n K) - Z * reindex e e (blockDiagonal' J) * Z⁻¹)⁻¹ =
      Z * reindex e e (blockDiagonal' fun k ↦ (z • (1 : Matrix (m k) (m k) K) - J k)⁻¹) * Z⁻¹ := by
  have := Fintype.ofFinite ι
  have hconj := spectrum.resolvent_units_conjugate (reindex e e (blockDiagonal' J)) hZ.unit z
  simp only [resolvent, ← nonsing_inv_eq_ringInverse, Algebra.algebraMap_eq_smul_one,
    coe_units_inv, IsUnit.unit_spec] at hconj
  have hsub : z • (1 : Matrix n n K) - reindex e e (blockDiagonal' J) =
      reindex e e (blockDiagonal' fun k ↦ z • (1 : Matrix (m k) (m k) K) - J k) := by
    have h : (fun k ↦ z • (1 : Matrix (m k) (m k) K) - J k) =
        z • 1 - J := funext fun k ↦ by simp
    rw [h, blockDiagonal'_sub, blockDiagonal'_smul, blockDiagonal'_one]
    simp [submatrix_sub, submatrix_smul]
  rw [hconj, hsub, inv_reindex, inv_blockDiagonal' hJ]

end TauCeti
