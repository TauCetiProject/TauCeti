/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.RowCompletion
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Frame

/-!
# Block functions are matched

Let `f` be a function on `a × b` matrices over a subring `O`. On integral row frames
`x = [x₁ | x₂]` the row block function is `χ⁻¹ (det x₂) * f (x₂⁻¹ * x₁)`, and on integral column
frames `y = [y₁; y₂]` the column block function is `χ⁻¹ (det y₁) * f (-(y₂ * y₁⁻¹))`; both are
extended by zero off integral matrices, and vanish unless the square block is invertible.
Jacobi's identity for complementary minors makes them partners.

## Main results

* `Subring.blockRowDatum`, `Subring.blockColDatum`: the block functions of `f`.
* `Subring.areMatrixPartners_blockData`: the block functions of `f` are partners.
* `Subring.areMatrixPartners_top_blockData`: the case of `χ` and `f` over `A` itself, matched
  over `⊤`.

The block functions and their matching follow `New.Rows.blockRowDatum`,
`New.Rows.blockColDatum` and `New.Rows.areMatched_block` in
[lsernau/grh-lean, `New/Determinant/Exchange/MatchingPartners.lean` at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/MatchingPartners.lean
-/

public section

noncomputable section

open Matrix

namespace Subring

variable {A C b a : Type*} [CommRing A] [CommMonoidWithZero C]
  (O : Subring A) (χ : MulChar O C) (f : Matrix a b O → C)

section Row

variable [Fintype a] [DecidableEq a]

/-- The row block function `χ⁻¹ (det x₂) * f (x₂⁻¹ * x₁)` at integral `x = [x₁ | x₂]`,
extended by zero off integral matrices. -/
def blockRowDatum : Matrix a (b ⊕ a) A → C :=
  Function.extend (fun x : Matrix a (b ⊕ a) O ↦ x.map Subtype.val)
    (fun x ↦ χ⁻¹ x.toCols₂.det * f (x.toCols₂⁻¹ * x.toCols₁)) 0

/-- The row block function on integral matrices. -/
@[simp]
theorem blockRowDatum_map (x : Matrix a (b ⊕ a) O) :
    O.blockRowDatum χ f (x.map Subtype.val) =
      χ⁻¹ x.toCols₂.det * f (x.toCols₂⁻¹ * x.toCols₁) :=
  (Matrix.map_injective O.subtype_injective).extend_apply _ _ x

end Row

section Col

variable [Fintype b] [DecidableEq b]

/-- The column block function `χ⁻¹ (det y₁) * f (-(y₂ * y₁⁻¹))` at integral `y = [y₁; y₂]`,
extended by zero off integral matrices. -/
def blockColDatum : Matrix (b ⊕ a) b A → C :=
  Function.extend (fun y : Matrix (b ⊕ a) b O ↦ y.map Subtype.val)
    (fun y ↦ χ⁻¹ y.toRows₁.det * f (-(y.toRows₂ * y.toRows₁⁻¹))) 0

/-- The column block function on integral matrices. -/
@[simp]
theorem blockColDatum_map (y : Matrix (b ⊕ a) b O) :
    O.blockColDatum χ f (y.map Subtype.val) =
      χ⁻¹ y.toRows₁.det * f (-(y.toRows₂ * y.toRows₁⁻¹)) :=
  (Matrix.map_injective O.subtype_injective).extend_apply _ _ y

end Col

variable [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a]

/-- The values of the block functions at complementary frames differ by `χ (det g)`. -/
private theorem blockRowDatum_toRows₂_inv (g : GL (b ⊕ a) O) :
    χ⁻¹ (g⁻¹.val.toRows₂.toCols₂).det *
        f ((g⁻¹.val.toRows₂.toCols₂)⁻¹ * g⁻¹.val.toRows₂.toCols₁) =
      χ g.val.det * (χ⁻¹ (g.val.toCols₁.toRows₁).det *
        f (-(g.val.toCols₁.toRows₂ * (g.val.toCols₁.toRows₁)⁻¹))) := by
  -- Jacobi's identity for the rows `[1 | 0]` gives `det y₁ = det x₂ * det g`.
  have h_det : (g.val.toCols₁.toRows₁).det = (g⁻¹.val.toRows₂.toCols₂).det * g.val.det := by
    have h := det_fromRows_toRows₂_inv_mul_det (fromCols (1 : Matrix b b O) 0) g
    rwa [← fromCols_toCols g⁻¹.val.toRows₂, fromRows_fromCols_eq_fromBlocks,
      det_fromBlocks_zero₁₂, det_one, one_mul, ← fromRows_toRows g.val.toCols₁,
      fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, eq_comm] at h
  have h_ker : g⁻¹.val.toRows₂.toCols₁ * g.val.toCols₁.toRows₁ +
      g⁻¹.val.toRows₂.toCols₂ * g.val.toCols₁.toRows₂ = 0 := by
    rw [← fromCols_mul_fromRows, fromCols_toCols, fromRows_toRows]
    exact GeneralLinearGroup.toRows₂_inv_mul_toCols₁ g
  generalize g⁻¹.val.toRows₂.toCols₁ = x₁ at *
  generalize g⁻¹.val.toRows₂.toCols₂ = x₂ at *
  generalize g.val.toCols₁.toRows₁ = y₁ at *
  generalize g.val.toCols₁.toRows₂ = y₂ at *
  by_cases hx₂ : IsUnit x₂.det
  · have hy₁ : IsUnit y₁.det := h_det ▸ hx₂.mul g.det.isUnit
    have hy₂ : y₂ = -(x₂⁻¹ * x₁ * y₁) := by
      rw [← nonsing_inv_mul_cancel_left x₂ y₂ hx₂, eq_neg_of_add_eq_zero_right h_ker,
        Matrix.mul_neg, Matrix.mul_assoc]
    have h_arg : x₂⁻¹ * x₁ = -(y₂ * y₁⁻¹) := by
      rw [hy₂, Matrix.neg_mul, neg_neg, mul_nonsing_inv_cancel_right _ _ hy₁]
    have h_cancel : χ g.val.det * χ⁻¹ g.val.det = 1 := by
      rw [MulChar.inv_apply_eq_inv]
      exact Ring.mul_inverse_cancel _ (g.det.isUnit.map χ)
    rw [h_arg, h_det, map_mul, ← mul_assoc, ← mul_assoc, mul_comm (χ g.val.det),
      mul_assoc (χ⁻¹ x₂.det), h_cancel, mul_one]
  · have hy₁ : ¬IsUnit y₁.det := by
      rw [h_det, IsUnit.mul_iff]
      exact fun h ↦ hx₂ h.1
    rw [χ⁻¹.map_nonunit hx₂, χ⁻¹.map_nonunit hy₁, zero_mul, zero_mul, mul_zero]

/-- **Block functions are matched.** The row block function `χ⁻¹ (det x₂) * f (x₂⁻¹ * x₁)` and
the column block function `χ⁻¹ (det y₁) * f (-(y₂ * y₁⁻¹))` of any `f` are partners. -/
theorem areMatrixPartners_blockData :
    O.AreMatrixPartners χ (O.blockRowDatum χ f) (O.blockColDatum χ f) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := not_not.mp (mt (Function.extend_apply' _ _ x) hx)
    rw [blockRowDatum_map] at hx
    have hu : IsUnit (fromBlocks 1 0 x.toCols₁ x.toCols₂).det := by
      rw [det_fromBlocks_zero₁₂, det_one, one_mul]
      exact by_contra fun h ↦ hx (by rw [χ⁻¹.map_nonunit h, zero_mul])
    refine ⟨(GeneralLinearGroup.mk'' _ hu)⁻¹, congrArg (Matrix.map · Subtype.val) ?_⟩
    rw [inv_inv, GeneralLinearGroup.val_mk'', ← fromRows_fromCols_eq_fromBlocks,
      toRows₂_fromRows, fromCols_toCols]
  · obtain ⟨y, rfl⟩ := not_not.mp (mt (Function.extend_apply' _ _ y) hy)
    rw [blockColDatum_map] at hy
    have hu : IsUnit (fromBlocks y.toRows₁ 0 y.toRows₂ 1).det := by
      rw [det_fromBlocks_zero₁₂, det_one, mul_one]
      exact by_contra fun h ↦ hy (by rw [χ⁻¹.map_nonunit h, zero_mul])
    refine ⟨GeneralLinearGroup.mk'' _ hu, congrArg (Matrix.map · Subtype.val) ?_⟩
    rw [GeneralLinearGroup.val_mk'', ← fromCols_fromRows_eq_fromBlocks, toCols₁_fromCols,
      fromRows_toRows]
  · rw [blockRowDatum_map, blockColDatum_map]
    exact blockRowDatum_toRows₂_inv O χ f g

/-- Over `⊤`, the factor `χ⁻¹ (det M) * g M⁻¹` is the same whether it is computed in `⊤` or
in `A`. -/
private theorem inv_domRestrict_top_det_mul {n : Type*} [Fintype n] [DecidableEq n]
    (χ : MulChar A C) (M : Matrix n n (⊤ : Subring A)) (g : Matrix n n A → C) :
    (χ.domRestrict ⊤)⁻¹ M.det * g (M⁻¹.map Subtype.val) =
      χ⁻¹ (M.map Subtype.val).det * g (M.map Subtype.val)⁻¹ := by
  have hdet : (M.map Subtype.val).det = (M.det : A) := ((⊤ : Subring A).subtype.map_det M).symm
  rw [MulChar.inv_apply_eq_inv, MulChar.inv_apply_eq_inv, MulChar.domRestrict_apply, hdet]
  by_cases h : IsUnit M.det
  · rw [ite_eq_left h, inv_eq_left_inv (B := M⁻¹.map Subtype.val)]
    rw [← Subring.coe_subtype ⊤, ← Matrix.map_mul, nonsing_inv_mul _ h]
    exact Matrix.map_one _ rfl rfl
  · have h' : ¬IsUnit (M.det : A) := fun h' ↦ h ((isUnit_map_iff Subring.topEquiv _).mp h')
    rw [ite_eq_right h, χ.map_nonunit h', Ring.inverse_zero, zero_mul, zero_mul]

/-- **Block functions over the ring itself are matched.** For `χ` and `f` over `A`, the row block
function `χ⁻¹ (det x₂) * f (x₂⁻¹ * x₁)` and the column block function
`χ⁻¹ (det y₁) * f (-(y₂ * y₁⁻¹))` are partners for `χ` over `⊤`. -/
theorem areMatrixPartners_top_blockData (χ : MulChar A C) (f : Matrix a b A → C) :
    (⊤ : Subring A).AreMatrixPartners (χ.domRestrict ⊤)
      (fun x ↦ χ⁻¹ x.toCols₂.det * f (x.toCols₂⁻¹ * x.toCols₁))
      (fun y ↦ χ⁻¹ y.toRows₁.det * f (-(y.toRows₂ * y.toRows₁⁻¹))) := by
  convert areMatrixPartners_blockData ⊤ (χ.domRestrict ⊤) (f ∘ (Matrix.map · Subtype.val))
    using 1 <;> funext x <;>
    obtain ⟨x, rfl⟩ : ∃ x' : Matrix _ _ (⊤ : Subring A), x'.map Subtype.val = x :=
      ⟨x.map (⟨·, trivial⟩), rfl⟩
  · rw [blockRowDatum_map, Function.comp_apply, ← Subring.coe_subtype ⊤, Matrix.map_mul]
    exact (inv_domRestrict_top_det_mul χ _ (fun M ↦ f (M * _))).symm
  · rw [blockColDatum_map, Function.comp_apply, ← Subring.coe_subtype ⊤,
      Matrix.map_neg _ (map_neg _), Matrix.map_mul]
    exact (inv_domRestrict_top_det_mul χ _ (fun M ↦ f (-(_ * M)))).symm

end Subring
