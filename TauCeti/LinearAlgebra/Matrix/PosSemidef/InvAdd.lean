/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef

/-!
# The determinant of `(A⁻¹)* + A`

For `A ∈ GL_p(𝕜)` over `𝕜 = ℝ` or `ℂ`, `conj (det ((A⁻¹)* + A)) · det A = det (1 + A* A)` is a
nonnegative real number, and so is the same product for the lower right block of
`r (1 1; −1 1) diag((A⁻¹)*, A) r (1 −1; 1 1)` when `r² ≥ 0`.

## Main results

* `Matrix.conj_det_conjTranspose_inv_add_mul_det_nonneg`:
  `0 ≤ conj (det ((A⁻¹)* + A)) · det A`.
* `Matrix.conj_det_toBlocks₂₂_hyperbolic_mul_det_nonneg`: the hyperbolic block form.

## References

Part of `New.Space.Splitting.realMultiplier_mul_det_div_norm_nonneg` in
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open ComplexOrder
open scoped ComplexConjugate

namespace Matrix

variable {𝕜 p : Type*} [RCLike 𝕜] [Fintype p] [DecidableEq p]

/-- For `A ∈ GL_p(𝕜)` over `𝕜 = ℝ` or `ℂ`, `conj (det ((A⁻¹)* + A)) · det A` is a nonnegative real
number. -/
theorem conj_det_conjTranspose_inv_add_mul_det_nonneg (A : GL p 𝕜) :
    0 ≤ conj ((↑A⁻¹ : Matrix p p 𝕜)ᴴ + A).det * (A : Matrix p p 𝕜).det := by
  -- `conj det((A⁻¹)* + A) · det A = det(1 + A* A)`.
  have hdet : conj ((↑A⁻¹ : Matrix p p 𝕜)ᴴ + A).det * (A : Matrix p p 𝕜).det =
      (1 + (A : Matrix p p 𝕜)ᴴ * A).det := by
    rw [starRingEnd_apply, ← det_conjTranspose, ← det_mul, conjTranspose_add,
      conjTranspose_conjTranspose, Matrix.add_mul, Units.inv_mul]
  rw [hdet]
  exact (PosSemidef.one.add (posSemidef_conjTranspose_mul_self _)).det_nonneg

/-- For `r ∈ 𝕜` with `r² ≥ 0` and `A ∈ GL_p(𝕜)`, let `B` be the lower right block of
`r (1 1; −1 1) diag((A⁻¹)*, A) r (1 −1; 1 1)`. Then `conj (det B) · det A` is a nonnegative real
number. -/
theorem conj_det_toBlocks₂₂_hyperbolic_mul_det_nonneg {r : 𝕜} (hr : 0 ≤ r * r)
    (A : GL p 𝕜) :
    0 ≤ conj (((r • fromBlocks 1 1 (-1) 1 : Matrix (p ⊕ p) (p ⊕ p) 𝕜) *
      fromBlocks (↑A⁻¹ : Matrix p p 𝕜)ᴴ 0 0 (A : Matrix p p 𝕜) *
        (r • fromBlocks 1 (-1) 1 1)).toBlocks₂₂.det) * (A : Matrix p p 𝕜).det := by
  -- The block is `r² ((A⁻¹)* + A)`.
  have hblk : ((r • fromBlocks 1 1 (-1) 1 : Matrix (p ⊕ p) (p ⊕ p) 𝕜) *
      fromBlocks (↑A⁻¹ : Matrix p p 𝕜)ᴴ 0 0 (A : Matrix p p 𝕜) *
        (r • fromBlocks 1 (-1) 1 1)).toBlocks₂₂ = (r * r) • ((↑A⁻¹ : Matrix p p 𝕜)ᴴ + A) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, fromBlocks_multiply,
      fromBlocks_smul, toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg]
    rw [smul_neg, smul_neg, smul_neg, neg_neg, smul_smul, smul_add]
  -- `r²` is real, so it is its own conjugate.
  have hconj : conj (r * r) = r * r := RCLike.conj_eq_iff_im.2 (RCLike.nonneg_iff.1 hr).2
  rw [hblk, det_smul, map_mul, map_pow, hconj, mul_assoc]
  exact mul_nonneg (pow_nonneg hr _) (conj_det_conjTranspose_inv_add_mul_det_nonneg A)

end Matrix
