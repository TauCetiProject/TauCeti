/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Euclidean.Matrix
public import TauCeti.LinearAlgebra.TotallyReal.Euclidean

/-!
# Real matrices acting on frames of real subspaces of `ℂⁿ`

A real `(n ⊕ n) × (n ⊕ n)` matrix `P` acts on `ℂⁿ` as a real-linear map, through the real
coordinates `(Re z, Im z)` of `TauCeti.complexToRealPi` (`Matrix.realCoordLin`). It moves the
columns of a frame `U` to the columns of `Matrix.realCoordMul P U`, a frame of the image
`P (U ℝⁿ)` (`Matrix.realImage_realCoordMul`); for the realification of a complex matrix `W` this
is multiplication by `W` (`Matrix.realCoordMul_realify`).

In real coordinates the symplectic form `Im ⟪·, ·⟫` of `ℂⁿ` is the form of `Matrix.J`
(`TauCeti.im_star_dotProduct_eq_J_mulVec_dotProduct`), so a symplectic `P` preserves it
(`Matrix.map_im_conjTranspose_mul_self_realCoordMul`). The frame of the image of a Lagrangian
under a symplectic matrix is then again invertible (`Matrix.det_realCoordMul_ne_zero`), so the
image is again Lagrangian.

## Main declarations

* `Matrix.realCoordMul`: a real matrix acting on the columns of a frame.
* `Matrix.map_im_conjTranspose_mul_self_realCoordMul`: a symplectic matrix preserves the
  pairings `Im ⟪Uⱼ, Uₖ⟫` of the columns of a frame.
* `Matrix.det_realCoordMul_ne_zero`: a symplectic matrix moves an invertible Lagrangian frame to
  an invertible frame.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.3 (the action of the symplectic group on the Lagrangian
  Grassmannian).
-/

public section

noncomputable section

open TauCeti
open scoped Matrix

namespace Matrix

variable {n : Type*} [Fintype n]

/-- The matrix whose columns are the columns of `U` moved by the real-linear map of `ℂⁿ` with
matrix `P` in real coordinates (`Matrix.realCoordLin`). It frames the image `P (U ℝⁿ)`
(`Matrix.realImage_realCoordMul`). -/
def realCoordMul (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) (U : Matrix n n ℂ) : Matrix n n ℂ :=
  of fun i j ↦ (complexToRealPi n).symm (P *ᵥ complexToRealPi n (Uᵀ j)) i

theorem realCoordMul_apply (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) (U : Matrix n n ℂ) (i j : n) :
    realCoordMul P U i j = (complexToRealPi n).symm (P *ᵥ complexToRealPi n (Uᵀ j)) i :=
  (rfl)

/-- In real coordinates, the columns of `Matrix.realCoordMul P U` are those of `U` multiplied by
`P`. -/
@[simp]
theorem complexToRealPi_transpose_realCoordMul (P : Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (U : Matrix n n ℂ) (j : n) :
    complexToRealPi n ((realCoordMul P U)ᵀ j) = P *ᵥ complexToRealPi n (Uᵀ j) := by
  have hcol : (realCoordMul P U)ᵀ j = (complexToRealPi n).symm (P *ᵥ complexToRealPi n (Uᵀ j)) :=
    funext fun i ↦ (transpose_apply _ j i).trans (realCoordMul_apply P U i j)
  rw [hcol, ContinuousLinearEquiv.apply_symm_apply]

/-- The image under `Matrix.realCoordMul P U` of a real vector `x` is the image of `U x` under
`Matrix.realCoordLin P`. -/
theorem toLp_realCoordMul_mulVec_ofReal (P : Matrix (n ⊕ n) (n ⊕ n) ℝ) (U : Matrix n n ℂ)
    (x : n → ℝ) :
    WithLp.toLp 2 (realCoordMul P U *ᵥ fun k ↦ (x k : ℂ)) =
      realCoordLin P (WithLp.toLp 2 (U *ᵥ fun k ↦ (x k : ℂ))) := by
  rw [realCoordLin_apply, WithLp.ofLp_toLp]
  congr 1
  -- Both sides are the real-linear map `L` applied to the combination `∑ j, x j • Uⱼ` of the
  -- columns `Uⱼ` of `U`.
  let L : (n → ℂ) →ₗ[ℝ] (n → ℂ) := (complexToRealPi n).symm.toLinearMap ∘ₗ P.mulVecLin ∘ₗ
    (complexToRealPi n).toLinearMap
  have hU : (U *ᵥ fun k ↦ (x k : ℂ)) = ∑ j, x j • Uᵀ j := by
    ext k
    simp [mulVec, dotProduct, mul_comm]
  have hL (v : n → ℂ) : (complexToRealPi n).symm (P *ᵥ complexToRealPi n v) = L v := (rfl)
  rw [hL, hU, map_sum]
  ext i
  simp only [mulVec, dotProduct, realCoordMul_apply, map_smul, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [L, Complex.real_smul, mul_comm, mul_add]

theorem realCoordMul_mul (P Q : Matrix (n ⊕ n) (n ⊕ n) ℝ) (U : Matrix n n ℂ) :
    realCoordMul (P * Q) U = realCoordMul P (realCoordMul Q U) := by
  ext i j
  rw [realCoordMul_apply P, complexToRealPi_transpose_realCoordMul, mulVec_mulVec,
    realCoordMul_apply]

/-- On the realification of a complex matrix `W`, `Matrix.realCoordMul` is multiplication by
`W`. -/
@[simp]
theorem realCoordMul_realify (W U : Matrix n n ℂ) : realCoordMul W.realify U = W * U := by
  ext i j
  rw [realCoordMul_apply, ← complexToRealPi_mulVec, ContinuousLinearEquiv.symm_apply_apply]
  simp [mulVec, dotProduct, Matrix.mul_apply]

/-- `Matrix.realCoordMul P U` frames the image of `U ℝⁿ` under `Matrix.realCoordLin P`. -/
theorem realImage_realCoordMul [DecidableEq n] (P : Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (U : Matrix n n ℂ) : (realCoordMul P U).realImage = U.realImage.map (realCoordLin P) := by
  ext v
  simp only [mem_realImage_iff_exists_mulVec, Submodule.mem_map, toLp_realCoordMul_mulVec_ofReal,
    exists_exists_eq_and]

variable [DecidableEq n]

@[simp]
theorem realCoordMul_one (U : Matrix n n ℂ) : realCoordMul 1 U = U := by
  ext i j
  simp [realCoordMul_apply]

/-- **A symplectic matrix preserves the symplectic form of `ℂⁿ`.** Moving the columns of `U` by
a symplectic matrix `P` does not change their pairings `Im ⟪Uⱼ, Uₖ⟫`. -/
theorem map_im_conjTranspose_mul_self_realCoordMul {P : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hP : P ∈ symplecticGroup n ℝ) (U : Matrix n n ℂ) :
    ((realCoordMul P U)ᴴ * realCoordMul P U).map Complex.im = (Uᴴ * U).map Complex.im := by
  have hgram (M : Matrix n n ℂ) (j k : n) :
      (Mᴴ * M) j k = star (Mᵀ j) ⬝ᵥ Mᵀ k := by
    simp [Matrix.mul_apply, dotProduct]
  -- In real coordinates `Im ⟪·, ·⟫` is `(a, b) ↦ J a ⬝ᵥ b`, which `P` preserves.
  have hPJ : Pᵀ * (J n ℝ)ᵀ * P = (J n ℝ)ᵀ := by
    have h := SymplecticGroup.mem_iff.1 (SymplecticGroup.transpose_mem hP)
    rw [transpose_transpose] at h
    rw [J_transpose, Matrix.mul_neg, Matrix.neg_mul, h]
  have key (a b : n ⊕ n → ℝ) : J n ℝ *ᵥ (P *ᵥ a) ⬝ᵥ P *ᵥ b = J n ℝ *ᵥ a ⬝ᵥ b := by
    -- Both sides are `a ᵥ* M ⬝ᵥ b`, with `M = Pᵀ Jᵀ P = Jᵀ` on the left.
    simp only [dotProduct_mulVec, mulVec_mulVec, vecMul_mulVec, transpose_mul, hPJ,
      vecMul_transpose]
  ext j k
  simp only [map_apply, hgram, im_star_dotProduct_eq_J_mulVec_dotProduct,
    complexToRealPi_transpose_realCoordMul, key]

/-- **The image of a Lagrangian frame under a symplectic matrix is invertible.** If `U` is
invertible and `U ℝⁿ` is Lagrangian, then the frame `Matrix.realCoordMul P U` of its image under a
symplectic matrix `P` is invertible. Together with
`Matrix.map_im_conjTranspose_mul_self_realCoordMul`, the image is again Lagrangian. -/
theorem det_realCoordMul_ne_zero {P : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hP : P ∈ symplecticGroup n ℝ)
    {U : Matrix n n ℂ} (hU : IsUnit U) (hUL : (Uᴴ * U).map Complex.im = 0) :
    (realCoordMul P U).det ≠ 0 := by
  refine det_ne_zero_of_map_im_conjTranspose_mul_self_eq_zero ?_ fun x hx ↦ ?_
  · rw [map_im_conjTranspose_mul_self_realCoordMul hP, hUL]
  · -- `P` and `U` are injective, so `P U x = 0` forces `x = 0`.
    have hPx : realCoordLin P (WithLp.toLp 2 (U *ᵥ fun k ↦ (x k : ℂ))) = realCoordLin P 0 := by
      rw [← toLp_realCoordMul_mulVec_ofReal, hx, map_zero, WithLp.toLp_zero]
    have hUx : (U *ᵥ fun k ↦ (x k : ℂ)) = U *ᵥ 0 := by
      simpa using congrArg WithLp.ofLp (realCoordLin_injective
        ((isUnit_iff_isUnit_det P).2 (SymplecticGroup.symplectic_det hP)) hPx)
    ext k
    simpa using congrFun (mulVec_injective_iff_isUnit.2 hU hUx) k

end Matrix
