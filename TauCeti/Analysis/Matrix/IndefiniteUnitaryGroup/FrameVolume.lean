/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.OstrowskiTaussky

/-!
# Determinant bounds for projections of Bessel frames

Normalize the columns of a nonpositive frame so that their pairings with the reference
frame agree with those of an orthonormal negative frame. The difference is orthogonal to
the reference frame, and its Gram matrix is that of its coordinates in the positive
middle block. The Ostrowski–Taussky inequality then controls a positive Gram determinant
by the absolute pairing determinant. This comparison is the pointwise step before
integrating an inverse determinant power along affine moves of the nonpositive frame.

The comparison follows the matrix argument of
`New.RealPlace.IsTriangularBasis.norm_det_mul_le_volumeRatio` in
`grh/src/New/Spanning/RemainingTerms/OneRealPlace.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`).
-/

public section

namespace Matrix

open TauCeti
open scoped ComplexOrder

/-- For a negative orthonormal frame `U` and a nonpositive frame `V`, the determinant
of `1 + D Dᴴ` is at most `2^m` times the absolute determinant of their pairing. Here
`D` realizes the Gram matrix of the difference in positive definite coordinates. -/
theorem norm_det_one_add_mul_conjTranspose_le_of_frame_difference
    {n m k : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {J : Matrix n n ℂ} (hJ : J.IsHermitian) {U V : Matrix n m ℂ} {D : Matrix k m ℂ}
    (hU : Uᴴ * J * U = -1) (hV : (-(Vᴴ * J * V)).PosSemidef)
    (hD : (V - U)ᴴ * J * (V - U) = Dᴴ * D) :
    ‖(1 + D * Dᴴ).det‖ ≤ 2 ^ Fintype.card m * ‖(Uᴴ * J * V).det‖ := by
  let A := -(Uᴴ * J * V)
  have hA : A + Aᴴ - (1 + Dᴴ * D) = -(Vᴴ * J * V) := by
    rw [← hD]
    simp only [A, conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose, hJ.eq,
      conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hU, Matrix.mul_assoc]
    abel
  rw [det_one_add_mul_comm D Dᴴ]
  have hnorm : ‖A.det‖ = ‖(Uᴴ * J * V).det‖ := by simp [A, det_neg]
  rw [← hnorm]
  exact (PosSemidef.one.add (posSemidef_conjTranspose_mul_self D)).norm_det_le_two_pow_mul
    (hA ▸ hV)

/-- On columns orthogonal to the standard Bessel frame `(e₀, …, e_{ϱ-1}, z)`, the split
Hermitian form reduces to the ordinary Gram form of their positive middle coordinates.
The isotropic coordinates do not contribute. -/
theorem conjTranspose_mul_splitGram_mul_of_besselFrame_orthogonal
    {R : Type*} [Ring R] [StarRing R] {ϱ : ℕ} {k m : Type*} [Fintype k] [DecidableEq k]
    (D : Matrix (BesselIndex ϱ k) m R)
    (hD : (splitGram ϱ (middleGram (1 : R)) * D).submatrix besselFrame id = 0) :
    let X := D.submatrix (fun i : k ↦ Sum.inr (Sum.inl (Sum.inl i))) id
    Dᴴ * splitGram ϱ (middleGram (1 : R)) * D = Xᴴ * X := by
  intro X
  let J := splitGram ϱ (middleGram (κ := k) (1 : R))
  have hp (a : Fin ϱ) (j : m) : D (Sum.inr (Sum.inr a)) j = 0 := by
    have h := congrFun (congrFun hD a.castSucc) j
    simp only [submatrix_apply, besselFrame_castSucc, id_eq, Matrix.zero_apply, Matrix.mul_apply,
      Fintype.sum_sum_type] at h
    simpa [Matrix.one_apply] using h
  have hmid (a : k) (j : m) : (J * D) (Sum.inr (Sum.inl (Sum.inl a))) j = X a j := by
    simp only [J, X, Matrix.mul_apply, Fintype.sum_sum_type, submatrix_apply, id_eq]
    simp [Matrix.one_apply]
  have hfirst (a : Fin ϱ) (j : m) : (J * D) (Sum.inl a) j = 0 := by
    simpa [J] using congrFun (congrFun hD a.castSucc) j
  have hlast (j : m) : (J * D) (BesselIndex.z ϱ k) j = 0 := by
    simpa [J] using congrFun (congrFun hD (Fin.last ϱ)) j
  rw [Matrix.mul_assoc]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [J, BesselIndex.z] at hmid hfirst hlast
  simp only [Fintype.sum_sum_type]
  simp [X, hp, hmid, hfirst, hlast]

/-- A bound for the numerator of a Bessel frame volume ratio. The products of `U` and `V`
with the standard frame factor through the same rectangular matrix `C`, with right factors
`L` and `B`. Normalizing `V` by `B⁻¹ L` makes these products agree. The determinant of
`1 + D Dᴴ`, where `D` is the positive middle part of `V B⁻¹ L - U`, gives a lower bound for
the pairing determinant, after allowing for this normalization. The inequality is stated
without division, so the singular case `det B = 0` is included. -/
theorem norm_det_mul_le_of_besselFrame_pairing
    {ϱ : ℕ} {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
    (U V : Matrix (BesselIndex ϱ k) m ℂ) (B L : Matrix m m ℂ)
    {C : Matrix (Fin (ϱ + 1)) m ℂ} :
    let J := splitGram ϱ (middleGram (κ := k) (1 : ℂ))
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
  have hJ : J.IsHermitian := isHermitian_splitGram (isHermitian_middleGram (by simp))
  have hdet := norm_det_one_add_mul_conjTranspose_le_of_frame_difference hJ hU hJT hD
  rw [← Matrix.mul_assoc, det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv,
    norm_mul, norm_mul, norm_inv] at hdet
  have hBpos : 0 < ‖B.det‖ := norm_pos_iff.mpr hB
  calc
    _ ≤ ‖B.det‖ * (2 ^ Fintype.card m *
        (‖(Uᴴ * J * V).det‖ * (‖B.det‖⁻¹ * ‖L.det‖))) :=
      mul_le_mul_of_nonneg_left hdet hBpos.le
    _ = _ := by field_simp

end Matrix
