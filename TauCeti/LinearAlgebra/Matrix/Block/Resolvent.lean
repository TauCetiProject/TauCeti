/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.Block.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Algebra.Algebra.Resolvent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal

/-!
# Inverses and resolvents of block matrices

The inverse of a block diagonal matrix with invertible blocks is block diagonal with the inverse
blocks. Consequently the resolvent of a matrix that is block diagonal after a change of basis is
computed block by block.

For a block upper triangular matrix with diagonal blocks `A`, `D` and upper right block `H`,
the upper right block of the resolvent at `z` is `resolvent A z * H * resolvent D z` whenever
`z` lies in both resolvent sets or in neither. This includes equal diagonal blocks at every `z`.

## Main results

* `Matrix.resolvent_fromBlocks_zero₂₁_of_mem_resolventSet_iff`: the block formula for a
  rectangular upper right block when the diagonal blocks agree on resolvent membership at `z`.
* `Matrix.resolvent_fromBlocks_zero₂₁_self`: the formula for equal diagonal blocks at any `z`.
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

/-- If `z` belongs to both diagonal resolvent sets or to neither, the resolvent of the
block upper triangular matrix has upper right block `resolvent A z * H * resolvent D z`.
At a common spectral point all three resolvents vanish. -/
theorem Matrix.resolvent_fromBlocks_zero₂₁_of_mem_resolventSet_iff {R m : Type*}
    [CommSemiring R] [Algebra R K] [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (H : Matrix m n K) (D : Matrix n n K) (z : R)
    (hz : z ∈ resolventSet R A ↔ z ∈ resolventSet R D) :
    resolvent (fromBlocks A H 0 D) z =
      fromBlocks (resolvent A z) (resolvent A z * H * resolvent D z) 0 (resolvent D z) := by
  simp only [spectrum.mem_resolventSet_iff] at hz
  simp only [resolvent, ← nonsing_inv_eq_ringInverse, algebraMap_sub_fromBlocks, neg_zero]
  rw [inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ hz, Matrix.mul_neg, Matrix.neg_mul, neg_neg]

/-- With equal diagonal blocks, the upper right block of the resolvent inserts `H` between
two copies of the diagonal resolvent. On the spectrum both resolvents are zero. -/
theorem Matrix.resolvent_fromBlocks_zero₂₁_self {R : Type*} [CommSemiring R] [Algebra R K]
    (A H : Matrix n n K) (z : R) :
    resolvent (fromBlocks A H 0 A) z =
      fromBlocks (resolvent A z) (resolvent A z * H * resolvent A z) 0 (resolvent A z) :=
  A.resolvent_fromBlocks_zero₂₁_of_mem_resolventSet_iff H A z Iff.rfl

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
