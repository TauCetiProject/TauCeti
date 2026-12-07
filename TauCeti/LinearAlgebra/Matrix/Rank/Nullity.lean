/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Data.Matrix.Block

/-!
# The nullity theorem

Let `M` on `m ⊕ n` by `p ⊕ q` and `N` on `p ⊕ q` by `m ⊕ n` be inverse to each other over a
field. The corner `M₁₂` of `M` (rows `m`, columns `q`) and the complementary corner `N₁₂` of `N`
(rows `p`, columns `n`) have the same nullity. For `x` in the kernel of `M₁₂`, the vector
`M₂₂ x` lies in the kernel of `N₁₂`, and `N₂₂ (M₂₂ x) = x`; this gives one inequality, and the
symmetric argument the other.

## Main statements

* `Matrix.finrank_ker_toBlocks₁₂_le`: if `N * M = 1`, the kernel of `M₁₂` has dimension at most
  that of the kernel of `N₁₂`.
* `Matrix.rank_toBlocks₁₂_add_card`: the nullity theorem, `rank M₁₂ + |n| = rank N₁₂ + |q|`.

## References

* S. H. Kulkarni, *The null space theorem*, Linear Algebra Appl. 472 (2015), 97–105,
  Theorem 1.1.
* G. Strang, T. Nguyen, *The interplay of ranks of submatrices*, SIAM Rev. 46 (2004), 637–646.
-/

public section

open Module

namespace Matrix

variable {m n p q K : Type*} [Fintype m] [Fintype n] [Fintype q] [Field K]

/-- If `N * M = 1`, then `x ↦ M₂₂ x` embeds the kernel of the corner `M₁₂` into the kernel of
the complementary corner `N₁₂`, so the first kernel has dimension at most the second. -/
theorem finrank_ker_toBlocks₁₂_le [DecidableEq p] [DecidableEq q]
    (M : Matrix (m ⊕ n) (p ⊕ q) K) {N : Matrix (p ⊕ q) (m ⊕ n) K} (hNM : N * M = 1) :
    finrank K (LinearMap.ker M.toBlocks₁₂.mulVecLin) ≤
      finrank K (LinearMap.ker N.toBlocks₁₂.mulVecLin) := by
  have h₁₂ : N.toBlocks₁₁ * M.toBlocks₁₂ + N.toBlocks₁₂ * M.toBlocks₂₂ = 0 := by
    rw [← toBlocks₁₂_mul, hNM, toBlocks₁₂_one]
  have h₂₂ : N.toBlocks₂₁ * M.toBlocks₁₂ + N.toBlocks₂₂ * M.toBlocks₂₂ = 1 := by
    rw [← toBlocks₂₂_mul, hNM, toBlocks₂₂_one]
  have hker {x : q → K} (hx : x ∈ LinearMap.ker M.toBlocks₁₂.mulVecLin) :
      M.toBlocks₁₂ *ᵥ x = 0 := by
    simpa only [LinearMap.mem_ker, mulVecLin_apply] using hx
  have hmem (x : q → K) (hx : x ∈ LinearMap.ker M.toBlocks₁₂.mulVecLin) :
      M.toBlocks₂₂.mulVecLin x ∈ LinearMap.ker N.toBlocks₁₂.mulVecLin := by
    have := congrArg (· *ᵥ x) h₁₂
    simpa only [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, ← mulVec_mulVec, hker hx,
      mulVec_zero, zero_add, zero_mulVec] using this
  refine LinearMap.finrank_le_finrank_of_injective
    (f := M.toBlocks₂₂.mulVecLin.restrict hmem) fun x y hxy => ?_
  have hxy' : M.toBlocks₂₂ *ᵥ (x : q → K) = M.toBlocks₂₂ *ᵥ (y : q → K) := by
    simpa only [LinearMap.coe_restrict_apply, mulVecLin_apply] using congrArg Subtype.val hxy
  have key (z : q → K) : z = N.toBlocks₂₁ *ᵥ (M.toBlocks₁₂ *ᵥ z) +
      N.toBlocks₂₂ *ᵥ (M.toBlocks₂₂ *ᵥ z) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, h₂₂, one_mulVec]
  ext1
  rw [key x, key y, hker x.property, hker y.property, hxy']

/-- **The nullity theorem.** If `M` on `m ⊕ n` by `p ⊕ q` and `N` on `p ⊕ q` by `m ⊕ n` are
inverse to each other, the corner `M₁₂` (rows `m`, columns `q`) and the complementary corner
`N₁₂` (rows `p`, columns `n`) have the same nullity: `rank M₁₂ + |n| = rank N₁₂ + |q|`. -/
theorem rank_toBlocks₁₂_add_card [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p]
    [DecidableEq q] (M : Matrix (m ⊕ n) (p ⊕ q) K) {N : Matrix (p ⊕ q) (m ⊕ n) K}
    (hMN : M * N = 1) (hNM : N * M = 1) :
    M.toBlocks₁₂.rank + Fintype.card n = N.toBlocks₁₂.rank + Fintype.card q := by
  have h₁ := finrank_ker_toBlocks₁₂_le M hNM
  have h₂ := finrank_ker_toBlocks₁₂_le N hMN
  rw [finrank_ker_mulVecLin, finrank_ker_mulVecLin] at h₁ h₂
  have := M.toBlocks₁₂.rank_le_card_width
  have := N.toBlocks₁₂.rank_le_card_width
  omega

end Matrix
