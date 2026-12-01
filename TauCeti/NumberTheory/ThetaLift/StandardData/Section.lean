/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.StandardData.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Complementary

/-!
# Complementary evaluations of matched data

Normalize the first columns of an ambient invertible matrix and the last rows of its inverse
independently to split integral frames. The normalized frames have a common integral completion.
The determinant of that completion converts the integral matching equation into the weighted
ambient matching equation. These weighted evaluations are the terms used in the local sections
of matched row and column data.

The local-section identity is from `New.mem_sameSectionPairs` in
[lsernau/grh-lean, `New/Determinant/Exchange/MatchingPartners.lean` at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/MatchingPartners.lean
-/

public section

open Matrix

namespace Subring.AreMatrixPartners

/-- After independent changes of bases making both frames split over `O`, the weighted row
and column values of matched data differ by the ambient determinant character. The changes
act on the left of the row frame and on the right of the column frame. -/
theorem weighted_complementary_frame_normalizations
    {A C b a : Type*} [CommRing A] [CommGroupWithZero C]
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
  have hzero : (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) A).toRows₂ *
      (k : Matrix (b ⊕ a) (b ⊕ a) A).toCols₁ = 0 := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg
      (fun M : Matrix (b ⊕ a) (b ⊕ a) A ↦ M (.inr i) (.inl j)) (Units.inv_mul k)
  have hXY : X * Y = 0 := by
    apply Matrix.map_injective O.subtype_injective
    simp only [Matrix.map_mul, hX, hY]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ u, hzero, Matrix.zero_mul, Matrix.mul_zero]
    ext
    simp [Matrix.map_apply]
  obtain ⟨g, hgY, hgX⟩ := Y.exists_toCols₁_eq_and_toRows₂_inv_eq X hL hB hXY
  let gA := GeneralLinearGroup.map O.subtype g
  have hgAY : (gA : Matrix (b ⊕ a) (b ⊕ a) A).toCols₁ = Y.map O.subtype := by
    ext i j
    simpa only [gA, GeneralLinearGroup.map_apply, toCols₁_apply, Matrix.map_apply] using
      congrArg (fun M ↦ O.subtype (M i j)) hgY
  have hgAX : (↑gA⁻¹ : Matrix (b ⊕ a) (b ⊕ a) A).toRows₂ = X.map O.subtype := by
    ext i j
    simpa only [gA, ← map_inv, GeneralLinearGroup.map_apply, toRows₂_apply, Matrix.map_apply] using
      congrArg (fun M ↦ O.subtype (M i j)) hgX
  have hdet := gA.det_mul_eq_of_complementary_frame_changes k u v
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

end Subring.AreMatrixPartners
