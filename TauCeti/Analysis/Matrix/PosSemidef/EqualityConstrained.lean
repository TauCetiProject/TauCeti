/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Order.Filter.Extr
import TauCeti.Analysis.Matrix.EqualityConstrained
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Convex quadratics under linear equality constraints

For a real positive semidefinite matrix `K`, a real matrix `F` and vectors `k`, `f₀`, this file
treats the minimization of the convex quadratic `v ↦ vᵀ K v - 2 vᵀ k` over the affine set
`Fᵀ v = f₀`, through the bordered linear system

  `K w + F μ = k`, `Fᵀ w = f₀`

in the unknowns `w` and the multiplier `μ`. No assumption is made on the ranks of `K` and `F`.
In statistics this is the system of generalized least squares and of universal kriging.

## Main results

* `Matrix.PosSemidef.isMinOn_dotProduct_mulVec_sub_iff`: a point `w` of the affine set
  `Fᵀ v = f₀` minimizes the quadratic on that set if and only if `K w + F μ = k` for some `μ`.
* `Matrix.PosSemidef.exists_mulVec_add_mulVec_eq_and_transpose_mulVec_eq`: the bordered system
  has a solution whenever `k` is in the range of `K` and `f₀` in the range of `Fᵀ`.

The proofs are adapted from `isBLUP_iff` and `exists_krigingSystem` in
`MSSS/Geostatistics/Kriging.lean` of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), where they are stated for covariance matrices.

The first-order condition follows from `Matrix.isMinOn_dotProduct_mulVec_sub_iff`, the criterion
for an arbitrary square matrix, by symmetry and positive semidefiniteness.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer Series in
  Statistics, Springer, 1999, §1.5, pp. 7–8.
-/

public section

open Matrix

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace PosSemidef

variable {K : Matrix ι ι ℝ}

/-- **First-order condition for a convex quadratic under linear equality constraints**: for a
real positive semidefinite matrix `K` and a point `w` of the affine set `Fᵀ v = f₀`, the
quadratic `v ↦ vᵀ K v - 2 vᵀ k` is least at `w` on that set if and only if `K w + F μ = k` for
some multiplier `μ`. -/
theorem isMinOn_dotProduct_mulVec_sub_iff (hK : K.PosSemidef) (F : Matrix ι κ ℝ) (k : ι → ℝ)
    {f₀ : κ → ℝ} {w : ι → ℝ} (hw : Fᵀ *ᵥ w = f₀) :
    IsMinOn (fun v ↦ v ⬝ᵥ K *ᵥ v - 2 * (v ⬝ᵥ k)) {v | Fᵀ *ᵥ v = f₀} w ↔
      ∃ μ, K *ᵥ w + F *ᵥ μ = k := by
  have hKt : Kᵀ = K := hK.isHermitian.isSymm.eq
  rw [_root_.Matrix.isMinOn_dotProduct_mulVec_sub_iff K F k hw, hKt]
  constructor
  · intro h
    -- the residual `k - K w` is orthogonal to each direction of the affine set
    obtain ⟨μ, hμ⟩ := (mem_range_mulVecLin_iff_forall_vecMul_eq_zero F (k - K *ᵥ w)).2
      fun d hd ↦ by
        have h₁ := (h d (by rwa [mulVec_transpose])).1
        rw [add_mulVec, dotProduct_add] at h₁
        rw [dotProduct_sub]
        linarith
    rw [mulVecLin_apply] at hμ
    exact ⟨μ, by rw [hμ, add_sub_cancel]⟩
  · rintro ⟨μ, hμ⟩ d hd
    have hF : d ⬝ᵥ F *ᵥ μ = 0 := by rw [← dotProduct_transpose_mulVec, hd, dotProduct_zero]
    refine ⟨?_, by simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg d⟩
    rw [add_mulVec, dotProduct_add, ← hμ, dotProduct_add, hF]
    ring

/-- The kernel of a symmetric bordered matrix with positive semidefinite leading block
consists of vectors whose components are annihilated separately by `K`, `F` and `Fᵀ`. -/
theorem fromBlocks_mulVec_eq_zero_iff (hK : K.PosSemidef) (F : Matrix ι κ ℝ)
    (u : ι → ℝ) (m : κ → ℝ) :
    fromBlocks K F Fᵀ 0 *ᵥ Sum.elim u m = 0 ↔
      K *ᵥ u = 0 ∧ F *ᵥ m = 0 ∧ Fᵀ *ᵥ u = 0 := by
  constructor
  · intro h
    have hl : K *ᵥ u + F *ᵥ m = 0 := by
      simpa [fromBlocks_mulVec] using congrArg (fun v ↦ v ∘ Sum.inl) h
    have hr : Fᵀ *ᵥ u = 0 := by
      simpa [fromBlocks_mulVec] using congrArg (fun v ↦ v ∘ Sum.inr) h
    have huF : u ⬝ᵥ F *ᵥ m = 0 := by
      rw [← dotProduct_transpose_mulVec, hr, dotProduct_zero]
    have hu : K *ᵥ u = 0 := hK.dotProduct_mulVec_zero_iff.1 (by
      simpa [dotProduct_add, huF] using congrArg (u ⬝ᵥ ·) hl)
    exact ⟨hu, by simpa [hu] using hl, hr⟩
  · rintro ⟨hu, hm, hr⟩
    simp [fromBlocks_mulVec, hu, hm, hr]

/-- **Solvability of the bordered system**: for a real positive semidefinite matrix `K`, the
system `K w + F μ = k`, `Fᵀ w = f₀` has a solution whenever `k` is in the range of `K` and `f₀`
in the range of `Fᵀ`, whatever the ranks of `K` and `F`. -/
theorem exists_mulVec_add_mulVec_eq_and_transpose_mulVec_eq (hK : K.PosSemidef)
    (F : Matrix ι κ ℝ) {k : ι → ℝ} {f₀ : κ → ℝ} (hk : ∃ v, K *ᵥ v = k)
    (hf : ∃ w, Fᵀ *ᵥ w = f₀) : ∃ w μ, K *ᵥ w + F *ᵥ μ = k ∧ Fᵀ *ᵥ w = f₀ := by
  obtain ⟨v₀, rfl⟩ := hk
  obtain ⟨w₀, rfl⟩ := hf
  have hKt : Kᵀ = K := hK.isHermitian.isSymm.eq
  -- the right side is orthogonal to the kernel of the symmetric bordered matrix
  obtain ⟨y, hy⟩ := (mem_range_mulVecLin_iff_forall_vecMul_eq_zero (fromBlocks K F Fᵀ 0)
    (Sum.elim (K *ᵥ v₀) (Fᵀ *ᵥ w₀))).2 fun d hd ↦ by
      rw [← mulVec_transpose] at hd
      have hB : (fromBlocks K F Fᵀ 0)ᵀ = fromBlocks K F Fᵀ 0 := by
        simp [fromBlocks_transpose, hKt]
      rw [hB, ← Sum.elim_comp_inl_inr d] at hd
      obtain ⟨hu, hm, _⟩ := (hK.fromBlocks_mulVec_eq_zero_iff F _ _).1 hd
      rw [← Sum.elim_comp_inl_inr d, sumElim_dotProduct_sumElim]
      have horth : (d ∘ Sum.inl) ⬝ᵥ K *ᵥ v₀ = 0 := by
        rw [← dotProduct_transpose_mulVec]
        simp [hKt, hu]
      simp [horth, dotProduct_transpose_mulVec, hm]
  rw [mulVecLin_apply, fromBlocks_mulVec, zero_mulVec, add_zero, Sum.elim_eq_iff] at hy
  exact ⟨y ∘ Sum.inl, y ∘ Sum.inr, hy⟩

end PosSemidef

end Matrix
