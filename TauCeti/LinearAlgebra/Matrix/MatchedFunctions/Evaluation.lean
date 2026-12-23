/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Frame
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Complementary

/-!
# Complementary evaluations of matched data

Normalize the first columns of an ambient invertible matrix and the last rows of its inverse
independently to split integral frames. The normalized frames have a common integral completion.
The determinant of that completion converts the integral matching equation into the weighted
ambient matching equation. These weighted evaluations are the terms used in the local sections
of matched row and column data.

The matching equation at the inverse of an integral matrix `M` is also stated with the adjugate of
`M` in place of its inverse (`Subring.AreMatrixPartners.apply_toRows₂_eq_mul_adjugate`), so that
the column datum is evaluated at a polynomial function of `M`.

The equality of weighted terms is a step in the proof of `New.mem_sameSectionPairs` in
[lsernau/grh-lean, `New/Determinant/Exchange/MatchingPartners.lean` at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/MatchingPartners.lean
-/

public section

open Matrix

namespace Subring.AreMatrixPartners

/-- After independent changes of bases making both frames split over `O`, the weighted row
and column values of matched data differ by the ambient determinant character. The changes
act on the left of the row frame and on the right of the column frame. -/
theorem mul_apply_map_eq_of_toCols₁_eq_mul_of_toRows₂_inv_eq_mul
    {A C b a : Type*} [CommRing A] [CommMonoidWithZero C]
    [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a]
    {O : Subring A} {χ : MulChar A C} {Φ : Matrix a (b ⊕ a) A → C}
    {Ψ : Matrix (b ⊕ a) b A → C} (h : O.AreMatrixPartners (χ.domRestrict O) Φ Ψ)
    (k : GL (b ⊕ a) A) {u : Matrix b b A} {v : Matrix a a A}
    {Y : Matrix (b ⊕ a) b O} {X : Matrix a (b ⊕ a) O}
    {L : Matrix b (b ⊕ a) O} {B : Matrix (b ⊕ a) a O}
    (hL : L * Y = 1) (hB : X * B = 1)
    (hY : Y.map O.subtype = (k : Matrix (b ⊕ a) (b ⊕ a) A).toCols₁ * u)
    (hX : X.map O.subtype = v * (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) A).toRows₂) :
    χ v.det * Φ (X.map O.subtype) = χ (k : Matrix (b ⊕ a) (b ⊕ a) A).det *
      (χ u.det * Ψ (Y.map O.subtype)) := by
  have hXY : X * Y = 0 := by
    apply Matrix.map_injective O.subtype_injective
    simp only [Matrix.map_mul, hX, hY]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ u, k.toRows₂_inv_mul_toCols₁,
      Matrix.zero_mul, Matrix.mul_zero]
    ext
    simp [Matrix.map_apply]
  obtain ⟨g, hgY, hgX⟩ := Y.exists_toCols₁_eq_and_toRows₂_inv_eq X hL hB hXY
  let gA := GeneralLinearGroup.map O.subtype g
  -- `toCols₁` is definitionally `submatrix id Sum.inl`; `toRows₂` is `submatrix Sum.inr id`.
  have hgAY : (gA : Matrix (b ⊕ a) (b ⊕ a) A).toCols₁ = Y.map O.subtype := by
    rw [← hgY, GeneralLinearGroup.val_map_apply]
    exact Matrix.submatrix_map O.subtype id Sum.inl g.val
  have hgAX : (↑gA⁻¹ : Matrix (b ⊕ a) (b ⊕ a) A).toRows₂ = X.map O.subtype := by
    rw [← hgX, ← map_inv (GeneralLinearGroup.map O.subtype), GeneralLinearGroup.val_map_apply]
    exact Matrix.submatrix_map O.subtype Sum.inr id g⁻¹.val
  have hdet := gA.det_mul_det_eq_det_mul_det_of_toCols₁_eq_mul_of_toRows₂_inv_eq_mul k u v
    (hgAY.trans hY) (hgAX.trans hX)
  have hχ := congrArg χ hdet
  simp only [map_mul] at hχ
  have hcompat : (χ.domRestrict O) (g : Matrix (b ⊕ a) (b ⊕ a) O).det =
      χ (gA : Matrix (b ⊕ a) (b ⊕ a) A).det := by
    have hunit : IsUnit (g : Matrix (b ⊕ a) (b ⊕ a) O).det := g.det.isUnit
    rw [MulChar.domRestrict_apply, ite_eq_left hunit]
    exact congrArg χ (O.subtype.map_det (g : Matrix (b ⊕ a) (b ⊕ a) O))
  have he : Φ (X.map O.subtype) = χ (gA : Matrix (b ⊕ a) (b ⊕ a) A).det *
      Ψ (Y.map O.subtype) := by
    simpa only [hgX, hgY, hcompat, Subring.coe_subtype] using h.apply_toRows₂_inv_eq g
  rw [he, ← mul_assoc, hχ, mul_assoc]

/-- The row datum of matched data at the last rows of an invertible matrix `M` over `O`, in terms
of the column datum at the first columns of the adjugate of `M`. -/
theorem apply_toRows₂_eq_mul_adjugate {A C a b : Type*} [CommRing A] [CommMonoidWithZero C]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {O : Subring A} {χ : MulChar O C}
    {Φ : Matrix a (b ⊕ a) A → C} {Ψ : Matrix (b ⊕ a) b A → C} (h : O.AreMatrixPartners χ Φ Ψ)
    {M : Matrix (b ⊕ a) (b ⊕ a) O} (hM : IsUnit M.det) :
    Φ (M.toRows₂.map Subtype.val) = Ring.inverse (χ M.det) *
      (χ (M.det ^ Fintype.card b) * Ψ (M.adjugate.toCols₁.map Subtype.val)) := by
  let g : GL (b ⊕ a) O := (GeneralLinearGroup.mk'' M hM)⁻¹
  have hg : g⁻¹.val = M := by
    rw [inv_inv, GeneralLinearGroup.val_mk'']
  have hMg : M * g.val = 1 := by rw [← hg, Units.inv_mul]
  -- The scalar matrix of `det M` is a change of basis taking the first columns of `M⁻¹` to those
  -- of the adjugate.
  let u : GL b O := GeneralLinearGroup.scalar b hM.unit
  have hu : u.val = scalar b M.det := GeneralLinearGroup.coe_scalar hM.unit
  have hcols : g.val.toCols₁ * u.val = M.adjugate.toCols₁ := by
    ext i j
    simp [hu, adjugate_eq_det_smul_of_mul_eq_one hMg, mul_comm]
  have hudet : u.val.det = M.det ^ Fintype.card b := by
    simp [hu]
  have hdet : χ g.val.det = Ring.inverse (χ M.det) := by
    rw [← inv_eq_right_inv hMg, det_nonsing_inv, hM.map_ringInverse χ]
  have hcov := h.col_mul_right u (g.val.toCols₁.map Subtype.val)
  rw [← coe_subtype, ← Matrix.map_mul, hcols, hudet, coe_subtype] at hcov
  rw [← hg, h.apply_toRows₂_inv_eq g, hg, hdet, ← hcov]

end Subring.AreMatrixPartners
