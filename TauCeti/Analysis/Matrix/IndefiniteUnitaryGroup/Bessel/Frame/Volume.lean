/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.Analysis.Matrix.OstrowskiTaussky

/-!
# Determinant bounds for projections of Bessel frames

When the normalization block `B` is invertible, normalize the columns of a nonpositive
frame so that their pairings with the standard Bessel frame agree with those of an
orthonormal negative frame. The difference is orthogonal to the standard frame, and its
Gram matrix is that of its coordinates in the positive middle block. The Ostrowski–Taussky
inequality then controls a positive Gram determinant by the absolute pairing determinant.
This comparison is the pointwise step before
integrating an inverse determinant power along affine moves of the nonpositive frame.
For singular `B` the product inequality holds because its left side vanishes.

The comparison follows the matrix argument of
`New.RealPlace.IsTriangularBasis.norm_det_mul_le_volumeRatio` in
`grh/src/New/Spanning/RemainingTerms/OneRealPlace.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`).
-/

public section

namespace Matrix

open TauCeti
open scoped ComplexOrder

/-- Let `U` be negative orthonormal (`Uᴴ J U = -1`) and let `V` be nonpositive
(`-(Vᴴ J V)` is positive semidefinite) for the split Hermitian form `J` with middle block
`diag(1, -N)` and real `N`. The pairings of `U` and `V` with the standard Bessel frame
factor through the same rectangular matrix `C`, with right factors `L` and `B`, respectively.
If `det B ≠ 0`, normalizing `V` by `B⁻¹ L` makes these products agree. For `D` the positive
middle part of `V B⁻¹ L - U`, the bound is
`‖det B‖ ‖det (1 + D Dᴴ)‖ ≤ 2^m ‖det L‖ ‖det (Uᴴ J V)‖`.
If `det B = 0`, the left side vanishes. -/
theorem norm_det_mul_le_of_besselFrame_pairing
    {ϱ : ℕ} {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
    {N : ℝ} (U V : Matrix (BesselIndex ϱ k) m ℂ) (B L : Matrix m m ℂ)
    {C : Matrix (Fin (ϱ + 1)) m ℂ} :
    let J := splitGram ϱ (middleGram (κ := k) (N : ℂ))
    Uᴴ * J * U = -1 → (-(Vᴴ * J * V)).PosSemidef →
    (J * U).submatrix besselFrame id = C * L → (J * V).submatrix besselFrame id = C * B →
    let D := (V * (B⁻¹ * L) - U).submatrix (fun i : k ↦ Sum.inr (Sum.inl (Sum.inl i))) id
    ‖B.det‖ * ‖(1 + D * Dᴴ).det‖ ≤
      2 ^ Fintype.card m * ‖L.det‖ * ‖(Uᴴ * J * V).det‖ := by
  intro J hU hV hUL hVB D
  by_cases hB : B.det = 0
  · simp only [hB, norm_zero, zero_mul]; positivity
  let T := B⁻¹ * L
  have hBT : B * T = L := mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hB)
  have hdiff : (J * (V * T - U)).submatrix besselFrame id = 0 := by
    have hsub := submatrix_mul (J * V) T besselFrame id id Function.bijective_id
    rw [submatrix_id_id] at hsub
    rw [Matrix.mul_sub, ← Matrix.mul_assoc]
    simp only [submatrix_sub, Pi.sub_apply, hsub, hVB, hUL]
    rw [Matrix.mul_assoc, hBT, sub_self]
  have hD : (V * T - U)ᴴ * J * (V * T - U) = Dᴴ * D :=
    conjTranspose_mul_splitGram_mul_of_besselFrame_orthogonal _ hdiff
  have hJT : (-((V * T)ᴴ * J * (V * T))).PosSemidef := by
    simpa only [conjTranspose_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc] using
      hV.conjTranspose_mul_mul_same T
  have hJ : J.IsHermitian := isHermitian_hyperbolicGram (isHermitian_middleGram (by simp))
  have hdet := hJ.norm_det_one_add_mul_conjTranspose_le_of_frame_difference hU hJT hD
  have hnorm : ‖B.det‖ * ‖T.det‖ = ‖L.det‖ := by
    simpa only [det_mul, norm_mul] using congrArg (fun M : Matrix m m ℂ ↦ ‖M.det‖) hBT
  rw [← Matrix.mul_assoc, det_mul, norm_mul] at hdet
  calc
    _ ≤ ‖B.det‖ * (2 ^ Fintype.card m * (‖(Uᴴ * J * V).det‖ * ‖T.det‖)) :=
      mul_le_mul_of_nonneg_left hdet (norm_nonneg _)
    _ = 2 ^ Fintype.card m * (‖B.det‖ * ‖T.det‖) * ‖(Uᴴ * J * V).det‖ := by ring
    _ = _ := by rw [hnorm]

end Matrix
