/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.StandardData.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Fibers

/-!
# Existence and transport of matrix partners

A column datum on integral frames admits a row partner precisely when changing the basis
of a frame multiplies its value by the inverse determinant character. The matching identity
then defines the row datum on complementary rows and extends it by zero. Simultaneous
transport in the ambient invertible matrix group preserves matching.

The partner existence and transport statements are from `New.Exchange.areMatched_matchOf`
and `New.AreMatched.translate` in [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/SquareLaw.lean
-/

public section

open Matrix Matrix.GeneralLinearGroup TauCeti

namespace Subring

variable {A C b a : Type*} [CommRing A] [CommGroupWithZero C]
  [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a]
  {O : Subring A} {χ : MulChar O C}
  {Φ : Matrix a (b ⊕ a) A → C} {Ψ : Matrix (b ⊕ a) b A → C}

/-- On the column frame of an integral invertible matrix, a column datum with a row
partner transforms by the inverse determinant character under a change of basis. -/
theorem AreMatrixPartners.col_mul_eq (h : O.AreMatrixPartners χ Φ Ψ)
    (k : GL (b ⊕ a) O) (t : GL b O) :
    χ (t : Matrix b b O).det *
      Ψ (((k : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁ * (t : Matrix b b O)).map O.subtype) =
      Ψ ((k : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁.map O.subtype) := by
  -- A change of column basis does not change the complementary inverse rows.
  let l := k * fromBlocksGL (t, (1 : GL a O))
  have hrows : (↑l⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).toRows₂ =
      (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).toRows₂ := by
    ext i j
    simp [l, _root_.mul_inv_rev, ← map_inv, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply]
  have hcols : (l : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁ =
      (k : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁ * (t : Matrix b b O) := by
    ext i j
    simp [l, Matrix.mul_apply, Fintype.sum_sum_type]
  have hdet : (l : Matrix (b ⊕ a) (b ⊕ a) O).det = (k : Matrix (b ⊕ a) (b ⊕ a) O).det *
      (t : Matrix b b O).det := by
    simp [l, det_mul, det_fromBlocks_zero₂₁]
  have hl := h.apply_toRows₂_inv_eq l
  rw [hrows, hcols, hdet, map_mul, mul_assoc, h.apply_toRows₂_inv_eq k] at hl
  exact (mul_left_cancel₀ (MulChar.apply_ne_zero_iff.mpr k.det.isUnit) hl).symm

/-- The row partner of a column datum exists (and is unique) exactly when the datum is
supported on first-column frames and transforms there by the inverse determinant character. -/
theorem existsUnique_row_partner_iff :
    (∃! Φ, O.AreMatrixPartners χ Φ Ψ) ↔
      (∀ y, Ψ y ≠ 0 → ∃ k : GL (b ⊕ a) O,
        ((k : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁.map O.subtype) = y) ∧
      ∀ (k : GL (b ⊕ a) O) (t : GL b O), χ (t : Matrix b b O).det *
        Ψ (((k : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁ * (t : Matrix b b O)).map O.subtype) =
        Ψ ((k : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁.map O.subtype) := by
  constructor
  · rintro ⟨Φ, hΦ, -⟩
    exact ⟨hΦ.col_support, hΦ.col_mul_eq⟩
  · rintro ⟨hsupp, hcov⟩
    let rows (k : GL (b ⊕ a) O) := (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).toRows₂.map O.subtype
    let val (k : GL (b ⊕ a) O) := χ (k : Matrix (b ⊕ a) (b ⊕ a) O).det *
      Ψ ((k : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁.map O.subtype)
    -- The change-of-basis character in `Ψ` cancels the change in `det k`.
    have hf : val.FactorsThrough rows := by
      intro k l heq
      have heq' : (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).toRows₂ =
          (↑l⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).toRows₂ :=
        Matrix.map_injective O.subtype_injective heq
      obtain ⟨t, hcols, hdet⟩ := k.exists_toCols₁_eq_mul_of_toRows₂_inv_eq l heq'
      simp only [val, hcols, hdet, map_mul, mul_assoc, hcov k t]
    let Φ := Function.extend rows val (fun _ ↦ 0)
    have hΦ : O.AreMatrixPartners χ Φ Ψ :=
      ⟨fun x hx ↦ not_not.mp (mt (Function.extend_apply' val (fun _ ↦ 0) x) hx),
        hsupp, hf.extend_apply (fun _ ↦ 0)⟩
    exact ⟨Φ, hΦ, fun _ h ↦ h.row_eq hΦ⟩

/-- Right translation of the row argument by `g` and left translation of the column
argument by `g⁻¹` preserve partnership after multiplying the row datum by `χ(det g)`. -/
theorem AreMatrixPartners.translate (h : O.AreMatrixPartners χ Φ Ψ) (g : GL (b ⊕ a) O) :
    O.AreMatrixPartners χ
      (fun x ↦ χ (g : Matrix (b ⊕ a) (b ⊕ a) O).det *
        Φ (x * (g : Matrix (b ⊕ a) (b ⊕ a) O).map O.subtype))
      (fun y ↦ Ψ ((↑g⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).map O.subtype * y)) := by
  have hr (k : GL (b ⊕ a) O) :
      (↑(g⁻¹ * k)⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).toRows₂.map O.subtype =
        (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).toRows₂.map O.subtype *
          (g : Matrix (b ⊕ a) (b ⊕ a) O).map O.subtype := by
    rw [← Matrix.map_mul (f := O.subtype), _root_.mul_inv_rev, inv_inv, Units.val_mul]
    rfl
  have hc (k : GL (b ⊕ a) O) :
      ((g⁻¹ * k : GL (b ⊕ a) O) : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁.map O.subtype =
        (↑g⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).map O.subtype *
          (k : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁.map O.subtype := by
    rw [← Matrix.map_mul (f := O.subtype), Units.val_mul]
    rfl
  have hcancel : (g : Matrix (b ⊕ a) (b ⊕ a) O).map Subtype.val *
      (↑g⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).map Subtype.val = 1 := by
    simpa only [O.coe_subtype, GeneralLinearGroup.coe_inv] using
      GeneralLinearGroup.coe_map_mul_map_inv O.subtype g
  simp only [O.coe_subtype] at hr hc ⊢
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := h.row_support _ (mul_ne_zero_iff.mp hx).2
    refine ⟨g * k, ?_⟩
    have he := hr (g * k)
    rw [inv_mul_cancel_left, hk] at he
    simpa only [Matrix.mul_assoc, hcancel, Matrix.mul_one] using
      congrArg (· * (↑g⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).map Subtype.val) he.symm
  · intro y hy
    obtain ⟨k, hk⟩ := h.col_support _ hy
    refine ⟨g * k, ?_⟩
    have he := hc (g * k)
    rw [inv_mul_cancel_left, hk] at he
    simpa only [← Matrix.mul_assoc, hcancel, Matrix.one_mul] using
      congrArg ((g : Matrix (b ⊕ a) (b ⊕ a) O).map Subtype.val * ·) he.symm
  · rw [← hr k, ← hc k, h.apply_toRows₂_inv_eq (g⁻¹ * k), ← mul_assoc, ← map_mul, ← det_mul]
    simp

end Subring
