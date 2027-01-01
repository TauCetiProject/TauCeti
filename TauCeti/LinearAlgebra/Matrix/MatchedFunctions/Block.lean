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
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.MulChar.Lemmas

/-!
# Block functions are matched

Let `f` be a function on `a × b` matrices over a subring `O`. On integral row frames
`x = [x₁ | x₂]` the row block function is `χ⁻¹ (det x₂) * f (x₂⁻¹ * x₁)`, and on integral column
frames `y = [y₁; y₂]` the column block function is `χ⁻¹ (det y₁) * f (-(y₂ * y₁⁻¹))`; both are
extended by zero off integral matrices, and vanish unless the square block is invertible.
Jacobi's identity for complementary minors makes them partners.

Over a finite commutative ring `A`, the block functions over a subring `O` pair simply with
functions transforming by `χ ∘ det`: if `L (h x) = χ (det h) * L x` for `h ∈ GL_a(O)` and integral
`x`, then pairing `O.blockRowDatum χ f` with `L` gives `#GL_a(O) * ∑ z, f z * L [z | 1]`
(`Subring.sum_blockRowDatum_mul`), and if `L' (y h) = χ (det h) * L' y` for `h ∈ GL_b(O)` and
integral `y`, then pairing `O.blockColDatum χ f` with `L'` gives `#GL_b(O) * ∑ z, f z * L' [1; -z]`
(`Subring.sum_blockColDatum_mul`).

## Main results

* `TauCeti.blockRowFunction`: the row block function `χ (det x₂) * f (x₂⁻¹ * x₁)` over the ring
  itself, without integrality condition.
* `Subring.blockRowDatum`, `Subring.blockColDatum`: the block functions of `f`.
* `Subring.areMatrixPartners_blockData`: the block functions of `f` are partners.
* `Subring.areMatrixPartners_top_blockData`: the case of `χ` and `f` over `A` itself, matched
  over `⊤`.
* `Subring.sum_blockRowDatum_mul`, `Subring.sum_blockColDatum_mul`: over a finite ring `A`, pairing
  the block functions over a subring `O` with functions that transform by `χ ∘ det` reduces to a
  sum over `f`.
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
    have h_cancel : χ g.val.det * χ⁻¹ g.val.det = 1 :=
      χ.apply_mul_inv_apply_of_isUnit (isUnits_det_units g)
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

namespace Subring

section Pairing

variable {A C a b : Type*} [CommRing A] [Fintype A] [CommSemiring C] [Fintype a] [Fintype b]
  [DecidableEq a] [DecidableEq b]

/-- **Pairing the row block function.** Pairing `O.blockRowDatum χ f` with a function `L` of
`a × (b ⊕ a)` matrices over `A` that transforms by `χ ∘ det` under `GL_a(O)` acting on the left
reduces to a sum over `f`: it is `#GL_a(O)` times the sum of `f z * L [z | 1]` over all `a × b`
matrices `z` with entries in `O`. -/
theorem sum_blockRowDatum_mul (O : Subring A) [Fintype O] (χ : MulChar O C)
    (f : Matrix a b O → C) {L : Matrix a (b ⊕ a) A → C}
    (hL : ∀ (h : GL a O) (x : Matrix a (b ⊕ a) O),
      L (((h : Matrix a a O) * x).map Subtype.val) =
        χ (h : Matrix a a O).det * L (x.map Subtype.val)) :
    ∑ x : Matrix a (b ⊕ a) A, O.blockRowDatum χ f x * L x =
      Nat.card (GL a O) * ∑ z : Matrix a b O, f z * L ((fromCols z 1).map Subtype.val) := by
  classical
  calc ∑ x : Matrix a (b ⊕ a) A, O.blockRowDatum χ f x * L x
      = ∑ x : Matrix a (b ⊕ a) O,
          χ⁻¹ x.toCols₂.det * f (x.toCols₂⁻¹ * x.toCols₁) * L (x.map Subtype.val) := by
        refine (Fintype.sum_of_injective (Matrix.map · Subtype.val)
          (Matrix.map_injective O.subtype_injective) _ _ (fun x hx ↦ ?_) fun x ↦ ?_).symm
        · rw [O.blockRowDatum_eq_zero_of_not_integral χ f x hx, zero_mul]
        · rw [blockRowDatum_map]
    _ = ∑ x : Matrix a (b ⊕ a) O with IsUnit x.toCols₂.det,
          χ⁻¹ x.toCols₂.det * f (x.toCols₂⁻¹ * x.toCols₁) * L (x.map Subtype.val) := by
        refine (Finset.sum_filter_of_ne fun x _ hx ↦ ?_).symm
        by_contra hu
        exact hx (by rw [χ⁻¹.map_nonunit hu, zero_mul, zero_mul])
    _ = ∑ p : GL a O × Matrix a b O, f p.2 * L ((fromCols p.2 1).map Subtype.val) := by
        refine (Finset.sum_bij (fun p _ ↦ (p.1 : Matrix a a O) * fromCols p.2 1) (fun p _ ↦ ?_)
          (fun p _ p' _ hpp' ↦ ?_) (fun x hx ↦ ?_) (fun p _ ↦ ?_)).symm
        · simp [mul_fromCols]
        · rw [mul_fromCols, mul_fromCols, Matrix.mul_one, Matrix.mul_one] at hpp'
          obtain ⟨h₂, h₁⟩ := fromCols_inj hpp'
          refine Prod.ext (Units.ext h₁) ?_
          rw [h₁] at h₂
          simpa [nonsing_inv_mul_cancel_left _ _ (isUnits_det_units p'.1)] using
            congrArg ((p'.1 : Matrix a a O)⁻¹ * ·) h₂
        · have hu : IsUnit x.toCols₂.det := (Finset.mem_filter.mp hx).2
          refine ⟨(GeneralLinearGroup.mk'' _ hu, x.toCols₂⁻¹ * x.toCols₁), Finset.mem_univ _, ?_⟩
          rw [GeneralLinearGroup.val_mk'', mul_fromCols, mul_nonsing_inv_cancel_left _ _ hu,
            Matrix.mul_one, fromCols_toCols]
        · -- At `h * [z | 1]` the row block function is `χ⁻¹ (det h) * f z`.
          rw [hL, mul_fromCols, toCols₁_fromCols, toCols₂_fromCols, Matrix.mul_one,
            nonsing_inv_mul_cancel_left _ _ (isUnits_det_units p.1), mul_mul_mul_comm,
            mul_comm (χ⁻¹ _), χ.apply_mul_inv_apply_of_isUnit (isUnits_det_units p.1), one_mul]
    _ = _ := by
        simp [Fintype.sum_prod_type, Nat.card_eq_fintype_card]

/-- **Pairing the column block function.** Pairing `O.blockColDatum χ f` with a function `L'` of
`(b ⊕ a) × b` matrices over `A` that transforms by `χ ∘ det` under `GL_b(O)` acting on the right
reduces to a sum over `f`: it is `#GL_b(O)` times the sum of `f z * L' [1; -z]` over all `a × b`
matrices `z` with entries in `O`. -/
theorem sum_blockColDatum_mul (O : Subring A) [Fintype O] (χ : MulChar O C)
    (f : Matrix a b O → C) {L' : Matrix (b ⊕ a) b A → C}
    (hL' : ∀ (h : GL b O) (y : Matrix (b ⊕ a) b O),
      L' ((y * (h : Matrix b b O)).map Subtype.val) =
        χ (h : Matrix b b O).det * L' (y.map Subtype.val)) :
    ∑ y : Matrix (b ⊕ a) b A, O.blockColDatum χ f y * L' y =
      Nat.card (GL b O) * ∑ z : Matrix a b O, f z * L' ((fromRows 1 (-z)).map Subtype.val) := by
  classical
  calc ∑ y : Matrix (b ⊕ a) b A, O.blockColDatum χ f y * L' y
      = ∑ y : Matrix (b ⊕ a) b O,
          χ⁻¹ y.toRows₁.det * f (-(y.toRows₂ * y.toRows₁⁻¹)) * L' (y.map Subtype.val) := by
        refine (Fintype.sum_of_injective (Matrix.map · Subtype.val)
          (Matrix.map_injective O.subtype_injective) _ _ (fun y hy ↦ ?_) fun y ↦ ?_).symm
        · rw [O.blockColDatum_eq_zero_of_not_integral χ f y hy, zero_mul]
        · rw [blockColDatum_map]
    _ = ∑ y : Matrix (b ⊕ a) b O with IsUnit y.toRows₁.det,
          χ⁻¹ y.toRows₁.det * f (-(y.toRows₂ * y.toRows₁⁻¹)) * L' (y.map Subtype.val) := by
        refine (Finset.sum_filter_of_ne fun y _ hy ↦ ?_).symm
        by_contra hu
        exact hy (by rw [χ⁻¹.map_nonunit hu, zero_mul, zero_mul])
    _ = ∑ p : GL b O × Matrix a b O, f p.2 * L' ((fromRows 1 (-p.2)).map Subtype.val) := by
        refine (Finset.sum_bij (fun p _ ↦ fromRows 1 (-p.2) * (p.1 : Matrix b b O))
          (fun p _ ↦ ?_) (fun p _ p' _ hpp' ↦ ?_) (fun y hy ↦ ?_) (fun p _ ↦ ?_)).symm
        · simp [fromRows_mul]
        · rw [fromRows_mul, fromRows_mul, Matrix.one_mul, Matrix.one_mul] at hpp'
          obtain ⟨h₁, h₂⟩ := fromRows_inj hpp'
          refine Prod.ext (Units.ext h₁) ?_
          rw [h₁, Matrix.neg_mul, Matrix.neg_mul, neg_inj] at h₂
          simpa [mul_nonsing_inv_cancel_right _ _ (isUnits_det_units p'.1)] using
            congrArg (· * (p'.1 : Matrix b b O)⁻¹) h₂
        · have hu : IsUnit y.toRows₁.det := (Finset.mem_filter.mp hy).2
          refine ⟨(GeneralLinearGroup.mk'' _ hu, -(y.toRows₂ * y.toRows₁⁻¹)), Finset.mem_univ _,
            ?_⟩
          rw [GeneralLinearGroup.val_mk'', fromRows_mul, Matrix.one_mul, neg_neg,
            nonsing_inv_mul_cancel_right _ _ hu, fromRows_toRows]
        · -- At `[1; -z] * h` the column block function is `χ⁻¹ (det h) * f z`.
          rw [hL', fromRows_mul, toRows₁_fromRows, toRows₂_fromRows, Matrix.one_mul,
            Matrix.neg_mul, Matrix.neg_mul,
            mul_nonsing_inv_cancel_right _ _ (isUnits_det_units p.1), neg_neg, mul_mul_mul_comm,
            mul_comm (χ⁻¹ _), χ.apply_mul_inv_apply_of_isUnit (isUnits_det_units p.1), one_mul]
    _ = _ := by
        simp [Fintype.sum_prod_type, Nat.card_eq_fintype_card]

end Pairing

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
