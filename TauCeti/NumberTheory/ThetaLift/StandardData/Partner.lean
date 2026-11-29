/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.StandardData.Basic
import TauCeti.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Complement

/-!
# Existence and translation of matrix partners

A function supported on first-column frames has a complementary row partner precisely
when it transforms by the inverse determinant character under a change of column basis.
The matching equation then descends along the last-row projection on inverse matrices.
The determinant twist on row data also makes the matching law equivariant under
translation by an ambient integral invertible matrix.

These are the finite square law's matching operations, corresponding to
`New.Exchange.areMatched_matchOf` and `New.AreMatched.translate` in
[lsernau/grh-lean, `New/Determinant/Chain/SquareLaw.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/SquareLaw.lean).
-/

public section

open Matrix
open scoped MatrixGroups

namespace Subring

variable {A C b a : Type*} [CommRing A] [CommGroupWithZero C]
  [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a]
  {O : Subring A} {χ : MulChar O C}
  {Φ : Matrix a (b ⊕ a) A → C} {Ψ : Matrix (b ⊕ a) b A → C}

/-- A right change of basis in the columns scales a matched column datum by the inverse
of its determinant character. This holds on all matrices, not just on frames. -/
theorem AreMatrixPartners.mul_col_apply_mul (h : O.AreMatrixPartners χ Φ Ψ)
    (y : Matrix (b ⊕ a) b A) (u : GL b O) :
    χ u.val.det * Ψ (y * u.val.map O.subtype) = Ψ y := by
  have hcol (k : GL (b ⊕ a) O) (v : GL b O) :
      (k * TauCeti.fromBlocksGL (v, (1 : GL a O))).val.toCols₁ = k.val.toCols₁ * v.val := by
    rw [GeneralLinearGroup.coe_mul, TauCeti.coe_fromBlocksGL, toCols₁_mul_fromBlocks_zero₂₁]
  by_cases hy : ∃ k : GL (b ⊕ a) O, k.val.toCols₁.map O.subtype = y
  · obtain ⟨k, rfl⟩ := hy
    let l := TauCeti.fromBlocksGL (u, (1 : GL a O))
    have hrows : (↑(k * l)⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).toRows₂ =
        (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).toRows₂ := by
      rw [_root_.mul_inv_rev, GeneralLinearGroup.coe_mul, ← map_inv, Prod.inv_mk, inv_one,
        TauCeti.coe_fromBlocksGL, ← fromRows_toRows (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O),
        fromBlocks_mul_fromRows]
      simp
    have hdet : (k * l).val.det = k.val.det * u.val.det := by
      simp [l, det_mul, TauCeti.coe_fromBlocksGL, det_fromBlocks_zero₂₁]
    have heq := (h.apply_toRows₂_inv_eq (k * l)).symm.trans
      (congrArg (fun M : Matrix a (b ⊕ a) O ↦ Φ (M.map O.subtype)) hrows |>.trans
        (h.apply_toRows₂_inv_eq k))
    rw [hdet, map_mul, hcol k u, ← coe_subtype, Matrix.map_mul, mul_assoc] at heq
    exact mul_left_cancel₀ (MulChar.apply_ne_zero_iff.mpr k.det.isUnit) heq
  · have hy₀ : Ψ y = 0 := by
      by_contra hn
      exact hy (h.col_support y hn)
    have hy₁ : Ψ (y * u.val.map O.subtype) = 0 := by
      by_contra hn
      obtain ⟨k, hk⟩ := h.col_support _ hn
      apply hy
      refine ⟨k * TauCeti.fromBlocksGL (u⁻¹, (1 : GL a O)), ?_⟩
      simp only [← coe_subtype, hcol, Matrix.map_mul] at hk ⊢
      rw [hk, Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv]
      simp
    rw [hy₀, hy₁, mul_zero]

/-- A column datum admits a row partner exactly when it has frame support and transforms
by the inverse determinant character under every right change of basis. Uniqueness is
`AreMatrixPartners.row_eq`. -/
theorem exists_matrix_partner_iff : (∃ Φ, O.AreMatrixPartners χ Φ Ψ) ↔
    (∀ y, Ψ y ≠ 0 → ∃ k : GL (b ⊕ a) O, k.val.toCols₁.map O.subtype = y) ∧
      ∀ (y : Matrix (b ⊕ a) b A) (u : GL b O),
        χ u.val.det * Ψ (y * u.val.map O.subtype) = Ψ y := by
  refine ⟨fun ⟨_, h⟩ ↦ ⟨h.col_support, h.mul_col_apply_mul⟩, fun ⟨hsupp, hmul⟩ ↦ ?_⟩
  let row (k : GL (b ⊕ a) O) : Matrix a (b ⊕ a) A := k⁻¹.val.toRows₂.map O.subtype
  let value (k : GL (b ⊕ a) O) := χ k.val.det * Ψ (k.val.toCols₁.map O.subtype)
  have hvalue : value.FactorsThrough row := by
    intro k l hkl
    have hrows : (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).toRows₂ =
        (↑l⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).toRows₂ := Matrix.map_injective O.subtype_injective hkl
    obtain ⟨u, hcols, hdet⟩ := k.exists_toCols₁_eq_mul_and_det_eq_of_toRows₂_inv_eq l hrows
    dsimp only [value]
    rw [hcols, hdet, Matrix.map_mul, map_mul, mul_assoc, hmul]
  refine ⟨Function.extend row value 0, ⟨?_, hsupp, hvalue.extend_apply 0⟩⟩
  intro x hx
  by_contra hn
  exact hx (Function.extend_apply' _ _ _ hn)

/-- Simultaneous translation of the row and column variables preserves partnership,
with the determinant character on the row side. -/
theorem AreMatrixPartners.translate (h : O.AreMatrixPartners χ Φ Ψ) (g : GL (b ⊕ a) O) :
    O.AreMatrixPartners χ (fun x ↦ χ g.val.det * Φ (x * g.val.map O.subtype))
      (fun y ↦ Ψ ((↑g⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).map O.subtype * y)) := by
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := h.row_support _ (mul_ne_zero_iff.mp hx).2
    refine ⟨g * k, ?_⟩
    simp only [_root_.mul_inv_rev, GeneralLinearGroup.coe_mul, toRows₂_mul, ← coe_subtype,
      Matrix.map_mul] at hk ⊢
    rw [hk, Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv]
    simp
  · intro y hy
    obtain ⟨k, hk⟩ := h.col_support _ hy
    refine ⟨g * k, ?_⟩
    simp only [GeneralLinearGroup.coe_mul, toCols₁_mul, ← coe_subtype, Matrix.map_mul] at hk ⊢
    rw [hk, ← Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv]
    simp
  · have h' := h.apply_toRows₂_inv_eq (g⁻¹ * k)
    simp only [_root_.mul_inv_rev, inv_inv, GeneralLinearGroup.coe_mul, toRows₂_mul, toCols₁_mul,
      ← coe_subtype, Matrix.map_mul] at h'
    simp only [← coe_subtype]
    have hcancel := congrArg (fun v : GL (b ⊕ a) O ↦ v.val.det) (mul_inv_cancel_left g k)
    rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul] at hcancel
    rw [h', ← mul_assoc, ← map_mul, ← det_mul, hcancel]

end Subring
