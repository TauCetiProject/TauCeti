/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Data.Matrix.Block

/-!
# Kernels and injectivity of block matrices

Let `M` on `m ⊕ n` by `p ⊕ q` and `N` on `p ⊕ q` by `m ⊕ n` be matrices over a commutative
semiring, with the finite index types `m`, `n`, `p` and `q`. If `N * M = 1` and `x` lies in the
kernel of the corner `M₁₂` of `M` (rows `m`, columns `q`), then `M₂₂ x` lies in the kernel of the
complementary corner `N₁₂` of `N` (rows `p`, columns `n`), and `N₂₂ (M₂₂ x) = x`. If also
`M * N = 1`, the two kernels are linearly equivalent.

Over a semiring with cancellative addition, the block triangular matrix `(1 W; 0 Z)` is injective
exactly when `Z` is. So if `(P | K)` is injective, the columns `P * W + K * Z` are independent of
the columns `P` exactly when `Z` is injective.

## Main definitions

* `Matrix.kerToBlocks₁₂Equiv`: the linear equivalence `x ↦ M₂₂ x` of the two kernels.

## Main statements

* `Matrix.toBlocks₂₂_mulVec_mem_ker`, `Matrix.toBlocks₂₂_mulVec_toBlocks₂₂_mulVec`: if
  `N * M = 1`, `M₂₂` maps the kernel of `M₁₂` into the kernel of `N₁₂`, and `N₂₂` is a left
  inverse there.
* `Matrix.coe_kerToBlocks₁₂Equiv_apply`, `Matrix.coe_kerToBlocks₁₂Equiv_symm_apply`: the
  equivalence and its inverse are `x ↦ M₂₂ x` and `y ↦ N₂₂ y`.
* `Matrix.mulVec_injective_fromBlocks_one_zero_iff`: `(1 W; 0 Z)` is injective exactly when `Z` is.
* `Matrix.mulVec_injective_fromCols_fromCols_mul_fromRows_iff`: if `(P | K)` is injective, then
  `(P | P * W + K * Z)` is injective exactly when `Z` is.

## References

* S. H. Kulkarni, *The null space theorem*, Linear Algebra Appl. 472 (2015), 97–105,
  Theorem 1.1.
-/

public section

namespace Matrix

section Corners

variable {m n p q R : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q] [CommSemiring R]

omit [Fintype p] [DecidableEq m] [DecidableEq n] in
/-- If `N * M = 1` and `M₁₂ x = 0`, then `M₂₂ x` lies in the kernel of `N₁₂`. -/
theorem toBlocks₂₂_mulVec_mem_ker (M : Matrix (m ⊕ n) (p ⊕ q) R)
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
theorem toBlocks₂₂_mulVec_toBlocks₂₂_mulVec (M : Matrix (m ⊕ n) (p ⊕ q) R)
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
def kerToBlocks₁₂Equiv (M : Matrix (m ⊕ n) (p ⊕ q) R) {N : Matrix (p ⊕ q) (m ⊕ n) R}
    (hMN : M * N = 1) (hNM : N * M = 1) :
    LinearMap.ker M.toBlocks₁₂.mulVecLin ≃ₗ[R] LinearMap.ker N.toBlocks₁₂.mulVecLin :=
  LinearEquiv.ofLinearMap
    (M.toBlocks₂₂.mulVecLin.restrict fun _ hx => by
      rw [mulVecLin_apply]
      exact M.toBlocks₂₂_mulVec_mem_ker hNM hx)
    (N.toBlocks₂₂.mulVecLin.restrict fun _ hy => by
      rw [mulVecLin_apply]
      exact N.toBlocks₂₂_mulVec_mem_ker hMN hy)
    (LinearMap.ext fun y => Subtype.ext <| by
      simpa using N.toBlocks₂₂_mulVec_toBlocks₂₂_mulVec hMN y.property)
    (LinearMap.ext fun x => Subtype.ext <| by
      simpa using M.toBlocks₂₂_mulVec_toBlocks₂₂_mulVec hNM x.property)

/-- The equivalence `Matrix.kerToBlocks₁₂Equiv` sends `x` to `M₂₂ x`. -/
@[simp]
theorem coe_kerToBlocks₁₂Equiv_apply (M : Matrix (m ⊕ n) (p ⊕ q) R)
    {N : Matrix (p ⊕ q) (m ⊕ n) R} (hMN : M * N = 1) (hNM : N * M = 1)
    (x : LinearMap.ker M.toBlocks₁₂.mulVecLin) :
    (kerToBlocks₁₂Equiv M hMN hNM x : n → R) = M.toBlocks₂₂ *ᵥ (x : q → R) := by
  rw [kerToBlocks₁₂Equiv, LinearEquiv.coe_ofLinearMap, LinearMap.coe_restrict_apply,
    mulVecLin_apply]

/-- The inverse of `Matrix.kerToBlocks₁₂Equiv` sends `y` to `N₂₂ y`. -/
@[simp]
theorem coe_kerToBlocks₁₂Equiv_symm_apply (M : Matrix (m ⊕ n) (p ⊕ q) R)
    {N : Matrix (p ⊕ q) (m ⊕ n) R} (hMN : M * N = 1) (hNM : N * M = 1)
    (y : LinearMap.ker N.toBlocks₁₂.mulVecLin) :
    ((kerToBlocks₁₂Equiv M hMN hNM).symm y : q → R) = N.toBlocks₂₂ *ᵥ (y : n → R) := by
  rw [kerToBlocks₁₂Equiv, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    LinearMap.coe_restrict_apply, mulVecLin_apply]

end Corners

section Injective

variable {R m k n c : Type*} [Fintype k] [Fintype n]

/-- The block triangular matrix `(1 W; 0 Z)` is injective exactly when `Z` is. -/
@[simp]
theorem mulVec_injective_fromBlocks_one_zero_iff [NonAssocSemiring R] [IsCancelAdd R]
    [DecidableEq k] (W : Matrix k n R) {Z : Matrix c n R} :
    Function.Injective (fromBlocks (1 : Matrix k k R) W 0 Z).mulVec ↔
      Function.Injective Z.mulVec := by
  refine ⟨fun h z z' hz ↦ ?_, fun h v v' hv ↦ ?_⟩
  · have := @h (Sum.elim (W *ᵥ z') z) (Sum.elim (W *ᵥ z) z') (by
      simp [fromBlocks_mulVec, hz, add_comm])
    exact funext fun i ↦ congrFun this (.inr i)
  · rw [fromBlocks_mulVec, fromBlocks_mulVec, Sum.elim_eq_iff] at hv
    have hr : v ∘ Sum.inr = v' ∘ Sum.inr := h (by simpa using hv.2)
    have hl : v ∘ Sum.inl = v' ∘ Sum.inl := by simpa [hr] using hv.1
    rw [← Sum.elim_comp_inl_inr v, ← Sum.elim_comp_inl_inr v', hl, hr]

/-- If `(P | K)` is injective, then `(P | P * W + K * Z)` is injective exactly when `Z` is. -/
theorem mulVec_injective_fromCols_fromCols_mul_fromRows_iff [Semiring R] [IsCancelAdd R]
    [Fintype c] {P : Matrix m k R} {K : Matrix m c R}
    (hK : Function.Injective (fromCols P K).mulVec) (W : Matrix k n R) {Z : Matrix c n R} :
    Function.Injective (fromCols P (fromCols P K * fromRows W Z)).mulVec ↔
      Function.Injective Z.mulVec := by
  classical
  -- the matrix is `(P | K)` times a block triangular matrix with diagonal blocks `1` and `Z`
  have h : fromCols P (fromCols P K * fromRows W Z) = fromCols P K * fromBlocks 1 W 0 Z := by
    rw [fromCols_mul_fromRows, fromCols_mul_fromBlocks]
    simp
  have hcomp : (fromCols P K * fromBlocks (1 : Matrix k k R) W 0 Z).mulVec =
      (fromCols P K).mulVec ∘ (fromBlocks (1 : Matrix k k R) W 0 Z).mulVec :=
    funext fun v ↦ (mulVec_mulVec v _ _).symm
  rw [h, hcomp, hK.of_comp_iff, mulVec_injective_fromBlocks_one_zero_iff]

end Injective

end Matrix
