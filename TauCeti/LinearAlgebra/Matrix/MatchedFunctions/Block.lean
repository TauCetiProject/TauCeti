/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
import TauCeti.Data.Matrix.Block
import TauCeti.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.NumberTheory.MulChar.Lemmas

/-!
# Block functions are matched

Let `f` be a function on `a × b` matrices over a subring `O`. On integral row frames
`x = [x₁ | x₂]` the row block function is `χ⁻¹ (det x₂) * f (x₂⁻¹ * x₁)`, and on integral column
frames `y = [y₁; y₂]` the column block function is `χ⁻¹ (det y₁) * f (-(y₂ * y₁⁻¹))`; both are
extended by zero off integral matrices, and vanish unless the square block is invertible.
Jacobi's identity for complementary minors makes them partners.

## Main results

* `TauCeti.blockRowFunction`: the row block function `χ (det x₂) * f (x₂⁻¹ * x₁)` over the ring
  itself, without integrality condition.
* `Subring.blockRowDatum`, `Subring.blockColDatum`: the block functions of `f`.
* `Subring.areMatrixPartners_blockData`: the block functions of `f` are partners.
* `Subring.areMatrixPartners_top_blockData`: the case of `χ` and `f` over `A` itself, matched
  over `⊤`.
* `MulChar.areMatrixPartners_top_blockRowFunction_of_mul_right`: if `f` is right invariant
  under `GL b A`, the row block function of `f` is matched with `y ↦ χ (det y₁) * f y₂`.

The block functions and their matching follow `New.Rows.blockRowDatum`,
`New.Rows.blockColDatum` and `New.Rows.areMatched_block` in
[lsernau/grh-lean, `New/Determinant/Exchange/MatchingPartners.lean` at `72fead1`][short-proof].

`TauCeti.blockRowFunction` follows `New.Rows.fullDatum`, and
`MulChar.areMatrixPartners_top_blockRowFunction_of_mul_right` follows
`New.Rows.areMatched_det_mul`, in
`src/New/OneLift/ComparisonOperator/OneExchange.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/MatchingPartners.lean
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {R C b a : Type*} [CommRing R] [CommMonoidWithZero C] [Fintype a] [DecidableEq a]

/-- The row block function `x = [x₁ | x₂] ↦ χ (det x₂) * f (x₂⁻¹ * x₁)` over the ring itself. It
vanishes where `x₂` is not invertible. -/
def blockRowFunction (χ : MulChar R C) (f : Matrix a b R → C) (x : Matrix a (b ⊕ a) R) : C :=
  χ x.toCols₂.det * f (x.toCols₂⁻¹ * x.toCols₁)

/-- The value of the row block function. -/
theorem blockRowFunction_apply (χ : MulChar R C) (f : Matrix a b R → C) (x : Matrix a (b ⊕ a) R) :
    blockRowFunction χ f x = χ x.toCols₂.det * f (x.toCols₂⁻¹ * x.toCols₁) := (rfl)

/-- The row block function vanishes where the square block is not invertible. -/
theorem blockRowFunction_eq_zero {χ : MulChar R C} {f : Matrix a b R → C} {x : Matrix a (b ⊕ a) R}
    (hx : ¬IsUnit x.toCols₂) : blockRowFunction χ f x = 0 := by
  rw [blockRowFunction_apply, χ.map_nonunit (mt (isUnit_iff_isUnit_det _).2 hx), zero_mul]

end TauCeti

namespace Subring

variable {A C b a : Type*} [CommRing A] [CommMonoidWithZero C]
  (O : Subring A) (χ : MulChar O C) (f : Matrix a b O → C)

section Row

variable [Fintype a] [DecidableEq a]

/-- The row block function `χ⁻¹ (det x₂) * f (x₂⁻¹ * x₁)` at integral `x = [x₁ | x₂]`,
extended by zero off integral matrices. -/
def blockRowDatum : Matrix a (b ⊕ a) A → C :=
  Function.extend (fun x : Matrix a (b ⊕ a) O ↦ x.map Subtype.val)
    (TauCeti.blockRowFunction χ⁻¹ f) 0

/-- The row block function on integral matrices. -/
@[simp]
theorem blockRowDatum_map (x : Matrix a (b ⊕ a) O) :
    O.blockRowDatum χ f (x.map Subtype.val) =
      χ⁻¹ x.toCols₂.det * f (x.toCols₂⁻¹ * x.toCols₁) :=
  (Matrix.map_injective O.subtype_injective).extend_apply _ _ x

/-- The row block function vanishes off integral matrices. -/
theorem blockRowDatum_eq_zero_of_not_integral (x : Matrix a (b ⊕ a) A)
    (hx : ¬∃ x' : Matrix a (b ⊕ a) O, x'.map Subtype.val = x) : O.blockRowDatum χ f x = 0 :=
  Function.extend_apply' _ _ x hx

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

/-- The column block function vanishes off integral matrices. -/
theorem blockColDatum_eq_zero_of_not_integral (y : Matrix (b ⊕ a) b A)
    (hy : ¬∃ y' : Matrix (b ⊕ a) b O, y'.map Subtype.val = y) : O.blockColDatum χ f y = 0 :=
  Function.extend_apply' _ _ y hy

end Col

variable [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a]

/-- The values of the block functions at complementary frames differ by `χ (det g)`. -/
private theorem blockRowDatum_toRows₂_inv (g : GL (b ⊕ a) O) :
    χ⁻¹ g⁻¹.val.toBlocks₂₂.det * f (g⁻¹.val.toBlocks₂₂⁻¹ * g⁻¹.val.toBlocks₂₁) =
      χ g.val.det * (χ⁻¹ g.val.toBlocks₁₁.det *
        f (-(g.val.toBlocks₂₁ * g.val.toBlocks₁₁⁻¹))) := by
  -- Jacobi's identity for complementary minors gives `det y₁ = det x₂ * det g`.
  have h_det := GeneralLinearGroup.det_toBlocks₁₁ g
  -- The last rows of `g⁻¹` kill the first columns of `g`, read blockwise.
  have h_ker : g⁻¹.val.toBlocks₂₁ * g.val.toBlocks₁₁ +
      g⁻¹.val.toBlocks₂₂ * g.val.toBlocks₂₁ = 0 := by
    rw [← toBlocks₂₁_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, toBlocks₂₁_one]
  generalize g⁻¹.val.toBlocks₂₁ = x₁ at *
  generalize g⁻¹.val.toBlocks₂₂ = x₂ at *
  generalize g.val.toBlocks₁₁ = y₁ at *
  generalize g.val.toBlocks₂₁ = y₂ at *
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
  · obtain ⟨x, rfl⟩ := not_not.mp (mt (O.blockRowDatum_eq_zero_of_not_integral χ f x) hx)
    rw [blockRowDatum_map] at hx
    have hu : IsUnit (fromBlocks 1 0 x.toCols₁ x.toCols₂).det := by
      rw [det_fromBlocks_zero₁₂, det_one, one_mul]
      exact by_contra fun h ↦ hx (by rw [χ⁻¹.map_nonunit h, zero_mul])
    refine ⟨(GeneralLinearGroup.mk'' _ hu)⁻¹, congrArg (Matrix.map · Subtype.val) ?_⟩
    rw [inv_inv, GeneralLinearGroup.val_mk'', ← fromRows_fromCols_eq_fromBlocks,
      toRows₂_fromRows, fromCols_toCols]
  · obtain ⟨y, rfl⟩ := not_not.mp (mt (O.blockColDatum_eq_zero_of_not_integral χ f y) hy)
    rw [blockColDatum_map] at hy
    have hu : IsUnit (fromBlocks y.toRows₁ 0 y.toRows₂ 1).det := by
      rw [det_fromBlocks_zero₁₂, det_one, mul_one]
      exact by_contra fun h ↦ hy (by rw [χ⁻¹.map_nonunit h, zero_mul])
    refine ⟨GeneralLinearGroup.mk'' _ hu, congrArg (Matrix.map · Subtype.val) ?_⟩
    rw [GeneralLinearGroup.val_mk'', ← fromCols_fromRows_eq_fromBlocks, toCols₁_fromCols,
      fromRows_toRows]
  · rw [blockRowDatum_map, blockColDatum_map]
    exact blockRowDatum_toRows₂_inv O χ f g

/-- Over `⊤`, the inclusion into `A` commutes with the nonsingular inverse. -/
private theorem map_top_subtype_inv {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (⊤ : Subring A)) :
    M⁻¹.map (⊤ : Subring A).subtype = (M.map (⊤ : Subring A).subtype)⁻¹ :=
  map_nonsing_inv Subring.topEquiv M

/-- **Block functions over the ring itself are matched.** For `χ` and `f` over `A`, the row block
function `TauCeti.blockRowFunction χ⁻¹ f`, `x ↦ χ⁻¹ (det x₂) * f (x₂⁻¹ * x₁)`, and the column
block function `χ⁻¹ (det y₁) * f (-(y₂ * y₁⁻¹))` are partners for `χ` over `⊤`. -/
theorem areMatrixPartners_top_blockData (χ : MulChar A C) (f : Matrix a b A → C) :
    (⊤ : Subring A).AreMatrixPartners (χ.domRestrict ⊤)
      (TauCeti.blockRowFunction χ⁻¹ f)
      (fun y ↦ χ⁻¹ y.toRows₁.det * f (-(y.toRows₂ * y.toRows₁⁻¹))) := by
  convert areMatrixPartners_blockData ⊤ (χ.domRestrict ⊤) (f ∘ (Matrix.map · Subtype.val))
    using 1 <;> funext x <;>
    obtain ⟨x, rfl⟩ : ∃ x' : Matrix _ _ (⊤ : Subring A), x'.map Subtype.val = x :=
      ⟨x.map (⟨·, trivial⟩), rfl⟩ <;>
    simp only [TauCeti.blockRowFunction_apply, blockRowDatum_map, blockColDatum_map,
      Function.comp_apply, MulChar.domRestrict_inv, MulChar.domRestrict_top_apply] <;>
    simp only [← Subring.coe_subtype ⊤, ← Subring.subtype_apply, toCols₁_map, toCols₂_map,
      toRows₁_map, toRows₂_map, Matrix.map_mul, Matrix.map_neg _ (map_neg (⊤ : Subring A).subtype),
      map_top_subtype_inv, RingHom.map_det, RingHom.mapMatrix_apply]

end Subring

namespace MulChar

variable {A C b a : Type*} [CommRing A] [CommMonoidWithZero C]
  [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a]

/-- **Block functions of right invariant functions are matched with products.** If `f` is
invariant under right multiplication by `GL b A`, the row block function
`x ↦ χ (det x₂) * f (x₂⁻¹ * x₁)` and the column function `y ↦ χ (det y₁) * f y₂` are partners
for `χ⁻¹` over `⊤`. -/
theorem areMatrixPartners_top_blockRowFunction_of_mul_right (χ : MulChar A C)
    {f : Matrix a b A → C} (hf : ∀ (y : Matrix a b A) (γ : GL b A), f (y * γ.val) = f y) :
    (⊤ : Subring A).AreMatrixPartners (χ⁻¹.domRestrict ⊤) (TauCeti.blockRowFunction χ f)
      (fun y ↦ χ y.toRows₁.det * f y.toRows₂) := by
  convert Subring.areMatrixPartners_top_blockData χ⁻¹ f using 2 with y
  · rw [inv_inv]
  · rw [inv_inv]
    by_cases hy : IsUnit y.toRows₁.det
    · -- `-(y₂ * y₁⁻¹)` is `y₂` times the invertible matrix `-y₁⁻¹`.
      rw [← hf _ (-(GeneralLinearGroup.mk'' _ hy)⁻¹)]
      simp
    · simp [χ.map_nonunit hy]

end MulChar
