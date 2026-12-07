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
commutative semiring. For `x` in the kernel of the corner `M₁₂` of `M` (rows `m`, columns `q`),
the vector `M₂₂ x` lies in the kernel of the complementary corner `N₁₂` of `N` (rows `p`,
columns `n`), and `N₂₂ (M₂₂ x) = x`. So the two kernels are linearly equivalent, and over a field
the two corners have the same nullity.

## Main definitions

* `Matrix.kerToBlocks₁₂Equiv`: the linear equivalence `x ↦ M₂₂ x` of the two kernels.

## Main statements

* `Matrix.toBlocks₂₂_mulVec_mem_ker`, `Matrix.toBlocks₂₂_mulVec_toBlocks₂₂_mulVec`: if
  `N * M = 1`, `M₂₂` maps the kernel of `M₁₂` into the kernel of `N₁₂`, and `N₂₂` is a left
  inverse there.
* `Matrix.rank_toBlocks₁₂_add_card`: the nullity theorem, `rank M₁₂ + |n| = rank N₁₂ + |q|`.

## References

* S. H. Kulkarni, *The null space theorem*, Linear Algebra Appl. 472 (2015), 97–105,
  Theorem 1.1.
* G. Strang, T. Nguyen, *The interplay of ranks of submatrices*, SIAM Rev. 46 (2004), 637–646.
-/

public section

open Module

namespace Matrix

variable {m n p q R : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

section CommSemiring

variable [CommSemiring R]

omit [Fintype p] [DecidableEq m] [DecidableEq n] in
/-- If `N * M = 1` and `M₁₂ x = 0`, then `M₂₂ x` lies in the kernel of `N₁₂`. -/
theorem toBlocks₂₂_mulVec_mem_ker {M : Matrix (m ⊕ n) (p ⊕ q) R}
    {N : Matrix (p ⊕ q) (m ⊕ n) R} (hNM : N * M = 1) {x : q → R}
    (hx : x ∈ LinearMap.ker M.toBlocks₁₂.mulVecLin) :
    M.toBlocks₂₂ *ᵥ x ∈ LinearMap.ker N.toBlocks₁₂.mulVecLin := by
  have h₁₂ : N.toBlocks₁₁ * M.toBlocks₁₂ + N.toBlocks₁₂ * M.toBlocks₂₂ = 0 := by
    rw [← toBlocks₁₂_mul, hNM, toBlocks₁₂_one]
  rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
  have := congrArg (· *ᵥ x) h₁₂
  simpa only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, zero_mulVec] using this

omit [Fintype p] [DecidableEq m] [DecidableEq n] in
/-- If `N * M = 1` and `M₁₂ x = 0`, then `N₂₂ (M₂₂ x) = x`. -/
theorem toBlocks₂₂_mulVec_toBlocks₂₂_mulVec {M : Matrix (m ⊕ n) (p ⊕ q) R}
    {N : Matrix (p ⊕ q) (m ⊕ n) R} (hNM : N * M = 1) {x : q → R}
    (hx : x ∈ LinearMap.ker M.toBlocks₁₂.mulVecLin) :
    N.toBlocks₂₂ *ᵥ (M.toBlocks₂₂ *ᵥ x) = x := by
  have h₂₂ : N.toBlocks₂₁ * M.toBlocks₁₂ + N.toBlocks₂₂ * M.toBlocks₂₂ = 1 := by
    rw [← toBlocks₂₂_mul, hNM, toBlocks₂₂_one]
  rw [LinearMap.mem_ker, mulVecLin_apply] at hx
  have := congrArg (· *ᵥ x) h₂₂
  simpa only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, one_mulVec] using this

/-- If `M * N = 1` and `N * M = 1`, then `x ↦ M₂₂ x` is a linear equivalence from the kernel of
the corner `M₁₂` onto the kernel of the complementary corner `N₁₂`, with inverse
`y ↦ N₂₂ y`. -/
@[expose]
def kerToBlocks₁₂Equiv (M : Matrix (m ⊕ n) (p ⊕ q) R) {N : Matrix (p ⊕ q) (m ⊕ n) R}
    (hMN : M * N = 1) (hNM : N * M = 1) :
    LinearMap.ker M.toBlocks₁₂.mulVecLin ≃ₗ[R] LinearMap.ker N.toBlocks₁₂.mulVecLin :=
  LinearEquiv.ofLinearMap
    (M.toBlocks₂₂.mulVecLin.restrict fun _ hx => toBlocks₂₂_mulVec_mem_ker hNM hx)
    (N.toBlocks₂₂.mulVecLin.restrict fun _ hy => toBlocks₂₂_mulVec_mem_ker hMN hy)
    (LinearMap.ext fun y => Subtype.ext <| by
      -- `LinearMap.restrict` of `mulVecLin` has the value `M₂₂ *ᵥ x` by definition.
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      exact toBlocks₂₂_mulVec_toBlocks₂₂_mulVec hMN y.property)
    (LinearMap.ext fun x => Subtype.ext <| by
      -- `LinearMap.restrict` of `mulVecLin` has the value `M₂₂ *ᵥ x` by definition.
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      exact toBlocks₂₂_mulVec_toBlocks₂₂_mulVec hNM x.property)

/-- The equivalence `Matrix.kerToBlocks₁₂Equiv` sends `x` to `M₂₂ x`. -/
@[simp]
theorem coe_kerToBlocks₁₂Equiv_apply (M : Matrix (m ⊕ n) (p ⊕ q) R)
    {N : Matrix (p ⊕ q) (m ⊕ n) R} (hMN : M * N = 1) (hNM : N * M = 1)
    (x : LinearMap.ker M.toBlocks₁₂.mulVecLin) :
    (kerToBlocks₁₂Equiv M hMN hNM x : n → R) = M.toBlocks₂₂ *ᵥ (x : q → R) :=
  rfl

/-- The inverse of `Matrix.kerToBlocks₁₂Equiv` sends `y` to `N₂₂ y`. -/
@[simp]
theorem coe_kerToBlocks₁₂Equiv_symm_apply (M : Matrix (m ⊕ n) (p ⊕ q) R)
    {N : Matrix (p ⊕ q) (m ⊕ n) R} (hMN : M * N = 1) (hNM : N * M = 1)
    (y : LinearMap.ker N.toBlocks₁₂.mulVecLin) :
    ((kerToBlocks₁₂Equiv M hMN hNM).symm y : q → R) = N.toBlocks₂₂ *ᵥ (y : n → R) :=
  rfl

end CommSemiring

/-- **The nullity theorem.** If `M` on `m ⊕ n` by `p ⊕ q` and `N` on `p ⊕ q` by `m ⊕ n` are
inverse to each other over a field, the corner `M₁₂` (rows `m`, columns `q`) and the
complementary corner `N₁₂` (rows `p`, columns `n`) have the same nullity:
`rank M₁₂ + |n| = rank N₁₂ + |q|`. -/
theorem rank_toBlocks₁₂_add_card {K : Type*} [Field K] (M : Matrix (m ⊕ n) (p ⊕ q) K)
    {N : Matrix (p ⊕ q) (m ⊕ n) K} (hMN : M * N = 1) (hNM : N * M = 1) :
    M.toBlocks₁₂.rank + Fintype.card n = N.toBlocks₁₂.rank + Fintype.card q := by
  have h := (kerToBlocks₁₂Equiv M hMN hNM).finrank_eq
  rw [finrank_ker_mulVecLin, finrank_ker_mulVecLin] at h
  have := M.toBlocks₁₂.rank_le_card_width
  have := N.toBlocks₁₂.rank_le_card_width
  omega

end Matrix
