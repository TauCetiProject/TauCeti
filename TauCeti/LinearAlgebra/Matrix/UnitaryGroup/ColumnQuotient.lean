/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.OrthogonalSum
public import Mathlib.GroupTheory.Coset.Defs

import Mathlib.Order.Setoid.Basic
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Column coordinates for unitary cosets

In the unitary group of an orthogonal sum with Gram blocks `A` and `D`, the subgroup
`g ↦ diag(g, 1)` is exactly the subgroup fixing the basis of the second summand, provided
`D` acts injectively. Thus the cosets modulo this subgroup are indexed by the attainable right
column blocks. For a one-dimensional second summand these are last columns. In particular,
a sum over rational cosets in a period integral can be indexed by last columns without
counting any column twice.

The last-column criterion is used by `New.Space.IsLastColumn.inv_mul_mem_range` in
`New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
Here it is proved directly for block Gram matrices, without a choice of adelic frame.
-/

public section

namespace Matrix.unitaryGroupOf

open TauCeti

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable [Ring R] [StarRing R] (A : Matrix m m R) (D : Matrix n n R)

/-- The embedding of the first unitary group in the unitary group of an orthogonal sum,
acting as the identity on the second summand. -/
def leftBlockHom : unitaryGroupOf A →* unitaryGroupOf (fromBlocks A 0 0 D) :=
  MonoidHom.codRestrict
    ((fromBlocksGL.comp (MonoidHom.inl (GL m R) (GL n R))).comp (unitaryGroupOf A).subtype)
    _ fun g ↦ fromBlocksGL_mem_unitaryGroupOf_iff.mpr ⟨g.property, (unitaryGroupOf D).one_mem⟩

/-- The underlying invertible matrix of the first-summand embedding is `diag(g, 1)`. -/
@[simp] theorem coe_leftBlockHom (g : unitaryGroupOf A) :
    (leftBlockHom A D g : GL (m ⊕ n) R) = fromBlocksGL ((g : GL m R), 1) := (rfl)

/-- Extending by the identity on the second summand is injective. -/
theorem leftBlockHom_injective : Function.Injective (leftBlockHom A D) := by
  intro g h hgh
  have he := congrArg Subtype.val hgh
  simp only [coe_leftBlockHom] at he
  exact Subtype.ext (congrArg Prod.fst (fromBlocksGL_injective he))

variable {A D}

/-- If the second Gram block acts injectively, a unitary matrix is in the image of the
first summand exactly when its right columns are the corresponding identity columns. -/
theorem mem_range_leftBlockHom_iff (hD : Function.Injective D.mulVec)
    {g : unitaryGroupOf (fromBlocks A 0 0 D)} :
    g ∈ (leftBlockHom A D).range ↔
      (g.val : Matrix (m ⊕ n) (m ⊕ n) R).submatrix id Sum.inr =
        (1 : Matrix (m ⊕ n) (m ⊕ n) R).submatrix id Sum.inr := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [coe_leftBlockHom, coe_fromBlocksGL, ← fromBlocks_one]
    ext (i | i) j <;> rfl
  · intro hg
    let M : Matrix (m ⊕ n) (m ⊕ n) R := g.val
    have h₁₂ : M.toBlocks₁₂ = 0 := by
      rw [← toBlocks₁₂_one (α := R) (n := m) (m := n)]
      ext i j
      exact congrFun (congrFun hg (Sum.inl i)) j
    have h₂₂ : M.toBlocks₂₂ = 1 := by
      rw [← toBlocks₂₂_one (α := R) (n := m) (m := n)]
      ext i j
      exact congrFun (congrFun hg (Sum.inr i)) j
    have hM : M = fromBlocks M.toBlocks₁₁ 0 M.toBlocks₂₁ 1 := by
      simpa only [h₁₂, h₂₂] using (fromBlocks_toBlocks M).symm
    have hGram : Mᴴ * fromBlocks A 0 0 D * M = fromBlocks A 0 0 D := by
      simpa only [M, star_eq_conjTranspose] using mem_unitaryGroupOf_iff.mp g.property
    -- The Gram pairing between the two summands forces the lower-left block to vanish.
    have horth : D * M.toBlocks₂₁ = 0 := by
      rw [hM, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply] at hGram
      simpa only [toBlocks_fromBlocks₂₁, conjTranspose_zero, conjTranspose_one, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] using
        congrArg toBlocks₂₁ hGram
    have h₂₁ : M.toBlocks₂₁ = 0 :=
      mul_left_cancel_of_mulVec_injective hD (horth.trans (Matrix.mul_zero D).symm)
    let u := g.val.toBlocks₁₁GL h₂₁ h₂₂
    have hu : fromBlocksGL (u, 1) = g.val := by
      apply Units.ext
      rw [coe_fromBlocksGL, GeneralLinearGroup.coe_toBlocks₁₁GL, Units.val_one]
      simpa only [h₂₁] using hM.symm
    have hunit : u ∈ unitaryGroupOf A :=
      (fromBlocksGL_mem_unitaryGroupOf_iff.mp (hu ▸ g.property)).1
    exact ⟨⟨u, hunit⟩, Subtype.ext (by simpa only [coe_leftBlockHom] using hu)⟩

/-- Two unitary matrices `g`, `h` have the same right columns exactly when `g⁻¹ * h`
lies in the embedded first-summand unitary group. -/
theorem rightColumns_eq_iff_inv_mul_mem_range_leftBlockHom (hD : Function.Injective D.mulVec)
    (g h : unitaryGroupOf (fromBlocks A 0 0 D)) :
    (g.val : Matrix (m ⊕ n) (m ⊕ n) R).submatrix id Sum.inr =
        (h.val : Matrix (m ⊕ n) (m ⊕ n) R).submatrix id Sum.inr ↔
      g⁻¹ * h ∈ (leftBlockHom A D).range := by
  rw [mem_range_leftBlockHom_iff hD]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
  have hcols (M : Matrix (m ⊕ n) (m ⊕ n) R) :
      M * (1 : Matrix (m ⊕ n) (m ⊕ n) R).submatrix id Sum.inr = M.submatrix id Sum.inr := by
    exact Matrix.mul_submatrix_one (Equiv.refl _) Sum.inr M
  rw [← hcols (g.val : Matrix _ _ R), ← hcols (h.val : Matrix _ _ R),
    ← hcols (((g.val⁻¹ : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) * h.val), Matrix.mul_assoc]
  constructor
  · intro he
    rw [← he, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · intro he
    have hh := congrArg (fun X ↦ (g.val : Matrix (m ⊕ n) (m ⊕ n) R) * X) he
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] using hh.symm

/-- The left cosets `g H` of the embedded first summand `H` are equivalent to the attainable
right column blocks. The forward map reads the columns of a coset representative. -/
noncomputable def quotientLeftBlockHomEquiv (hD : Function.Injective D.mulVec) :
    unitaryGroupOf (fromBlocks A 0 0 D) ⧸ (leftBlockHom A D).range ≃
      Set.range (fun g : unitaryGroupOf (fromBlocks A 0 0 D) ↦
        (g.val : Matrix (m ⊕ n) (m ⊕ n) R).submatrix id Sum.inr) := by
  let f (g : unitaryGroupOf (fromBlocks A 0 0 D)) :=
    (g.val : Matrix (m ⊕ n) (m ⊕ n) R).submatrix id Sum.inr
  refine (Quotient.congrRight ?_).trans (Setoid.quotientKerEquivRange f)
  intro g h
  exact QuotientGroup.leftRel_apply.trans
    (rightColumns_eq_iff_inv_mul_mem_range_leftBlockHom hD g h).symm

/-- The quotient equivalence sends a coset to the right columns of its representative. -/
@[simp] theorem coe_quotientLeftBlockHomEquiv_mk (hD : Function.Injective D.mulVec)
    (g : unitaryGroupOf (fromBlocks A 0 0 D)) :
    (quotientLeftBlockHomEquiv hD (QuotientGroup.mk g)).val =
      (g.val : Matrix (m ⊕ n) (m ⊕ n) R).submatrix id Sum.inr := (rfl)

end Matrix.unitaryGroupOf
