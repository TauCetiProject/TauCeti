/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Positive-semidefinite block matrices

For a positive-semidefinite matrix `S` on a sum of two finite coordinate types, the kernel of
each diagonal block is contained in the kernel of the off-diagonal block in the same column.
Dually, the range of each off-diagonal block is contained in the range of the diagonal block
in the same row. These constraints allow singular covariance blocks in Schur complements
and Gaussian conditioning.

The kernel and range statements use `Matrix.toEuclideanLin` and apply over both real and
complex scalars. All statements include zero blocks and empty coordinate types.

The block matrix `[[1, c • 1], [c • 1, 1]]`, the covariance of two standard vectors whose
corresponding coordinates have correlation `c`, is positive semidefinite for every real `c` with
`|c| ≤ 1` and every index type (`Matrix.posSemidef_fromBlocks_one_smul_one`).

## References

* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, 3rd ed., 2003,
  Chapter 2 (partitioned covariance matrices and conditional Gaussian distributions).
-/

public section

open Matrix
open scoped ComplexOrder

namespace Matrix.PosSemidef

variable {ι κ 𝕜 : Type*} [RCLike 𝕜] {S : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜}

/-- In a positive-semidefinite block matrix, the kernel of the lower-right block is
contained in the kernel of the upper-right block. No invertibility is required. -/
theorem ker_toEuclideanLin_toBlocks₂₂_le [Fintype κ] [DecidableEq κ]
    (hS : S.PosSemidef) :
    LinearMap.ker S.toBlocks₂₂.toEuclideanLin ≤ LinearMap.ker S.toBlocks₁₂.toEuclideanLin := by
  intro x hx
  simp only [LinearMap.mem_ker, toEuclideanLin, toLpLin_apply, WithLp.toLp_eq_zero] at hx ⊢
  exact hS.toBlocks₁₂_mulVec_eq_zero hx

/-- In a positive-semidefinite block matrix, the kernel of the upper-left block is
contained in the kernel of the lower-left block. -/
theorem ker_toEuclideanLin_toBlocks₁₁_le [Fintype ι] [DecidableEq ι]
    (hS : S.PosSemidef) :
    LinearMap.ker S.toBlocks₁₁.toEuclideanLin ≤ LinearMap.ker S.toBlocks₂₁.toEuclideanLin := by
  intro x hx
  simp only [LinearMap.mem_ker, toEuclideanLin, toLpLin_apply, WithLp.toLp_eq_zero] at hx ⊢
  exact hS.toBlocks₂₁_mulVec_eq_zero hx

/-- In a positive-semidefinite block matrix, the range of the lower-left block is
contained in the range of the lower-right block, including when that block is singular. -/
theorem range_toEuclideanLin_toBlocks₂₁_le [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (hS : S.PosSemidef) :
    LinearMap.range S.toBlocks₂₁.toEuclideanLin ≤ LinearMap.range S.toBlocks₂₂.toEuclideanLin := by
  have hD : S.toBlocks₂₂.IsHermitian := hS.isHermitian.submatrix Sum.inr
  have hB : S.toBlocks₁₂ᴴ = S.toBlocks₂₁ := by
    ext i j
    exact hS.isHermitian.apply _ _
  -- Taking orthogonal complements reverses the kernel inclusion; adjoints exchange the blocks.
  simpa only [LinearMap.orthogonal_ker, ← toEuclideanLin_conjTranspose_eq_adjoint,
    hD.eq, hB] using Submodule.orthogonal_le hS.ker_toEuclideanLin_toBlocks₂₂_le

/-- In a positive-semidefinite block matrix, the range of the upper-right block is
contained in the range of the upper-left block. -/
theorem range_toEuclideanLin_toBlocks₁₂_le [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (hS : S.PosSemidef) :
    LinearMap.range S.toBlocks₁₂.toEuclideanLin ≤ LinearMap.range S.toBlocks₁₁.toEuclideanLin := by
  have h := (hS.submatrix Sum.swap).range_toEuclideanLin_toBlocks₂₁_le
  rw [← fromBlocks_toBlocks S, fromBlocks_submatrix_sum_swap_sum_swap,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂] at h
  exact h

end Matrix.PosSemidef

namespace Matrix

/-- For a real `c` with `|c| ≤ 1`, the block matrix `[[1, c • 1], [c • 1, 1]]` is positive
semidefinite. The index type may be infinite. -/
theorem posSemidef_fromBlocks_one_smul_one {ι : Type*} [DecidableEq ι] {c : ℝ} (hc : |c| ≤ 1) :
    (fromBlocks (1 : Matrix ι ι ℝ) (c • 1) (c • 1) (1 : Matrix ι ι ℝ)).PosSemidef := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hc
  -- The covariance `E` of two equal vectors, and its Schur product with signs, which is the
  -- covariance of two opposite vectors.
  let E : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
    (1 : Matrix ι ι ℝ).submatrix (Sum.elim id id) (Sum.elim id id)
  let d : ι ⊕ ι → ℝ := Sum.elim 1 (-1)
  have hE : E.PosSemidef := PosSemidef.one.submatrix _
  have h : fromBlocks (1 : Matrix ι ι ℝ) (c • 1) (c • 1) 1 =
      ((1 + c) / 2) • E + ((1 - c) / 2) • (E ⊙ vecMulVec d d) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [E, d, Matrix.one_apply, vecMulVec_apply, hij] <;> ring
  rw [h]
  exact (hE.smul (by linarith)).add
    ((hE.hadamard (posSemidef_vecMulVec_self d)).smul (by linarith))

end Matrix
