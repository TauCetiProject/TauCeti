/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.SplitWeyl

/-!
# The Weyl element of one floor of the split unitary group

On the basis `e₀, …, e_{ϱ-1}, (middle), e*₀, …, e*_{ϱ-1}` of the split form
`TauCeti.splitGram ϱ T`, the Weyl element `w_a(c)` of the floor `a < ϱ` with parameter a unit `c`
exchanges `e_a` and `e*_a` up to units and fixes the other basis vectors. It is the quotient
`w_p⁻¹ w'_p` of the Weyl elements (`TauCeti.splitWeylElement`) of the first `a` and `a + 1` pairs,
and it lies in the fixer `H_a` (`TauCeti.floorFixingSubgroup`) of the floors below `a`.

## Main definitions

* `TauCeti.floorWeylElement T a c`: the Weyl element `w_a(c)` of the floor `a`.

## Main results

* `TauCeti.floorWeylElement_mulVec_single_inl`, `TauCeti.floorWeylElement_mulVec_single_eStar`,
  `TauCeti.floorWeylElement_mulVec_single_of_ne`: `w_a(c)` sends `e_a ↦ c e*_a` and
  `e*_a ↦ (star c)⁻¹ e_a`, and fixes the other basis vectors.
* `TauCeti.floorWeylElement_apply_eStar_inl`,
  `TauCeti.frameGram_floorWeylElement_castSucc_castSucc`: the entry of `w_a(c)` at `(e*_a, e_a)`,
  which is the diagonal entry `h(f_a, w_a(c) f_a)` of its frame Gram matrix, is `c`.
* `TauCeti.floorWeylElement_mem_floorFixingSubgroup`: `w_a(c) ∈ H_a`.
* `TauCeti.floorWeylElement_inv`: `w_a(c)⁻¹ = w_a(star c)`.

## References

The Weyl element of one floor follows the Lean project grh-lean
(https://github.com/lsernau/grh-lean, `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
Copyright 2026 Anthropic, PBC), declaration `New.Floors.FloorGroups.floorWeyl` in
`src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean`. The diagonal entry of its frame Gram matrix is
adapted from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from grh-lean), declaration
`New.Floors.FloorGroups.frameGram_floorWeyl` in the same file.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

variable (T) in
/-- The **Weyl element of the floor `a`** with parameter `c`, `w_a(c)`: the isometry with
`e_a ↦ c e*_a` and `e*_a ↦ (star c)⁻¹ e_a`, fixing the other basis vectors. It is the quotient
`w_p⁻¹ w'_p` of the Weyl elements of the first `a` and `a + 1` pairs for any parameters `p` with
`p_a = c`; here `p` is the constant family `c`. -/
def floorWeylElement (a : Fin ϱ) (c : Rˣ) : unitaryGroupOf (splitGram ϱ T) :=
  (splitWeylElement a (fun _ : Fin ϱ ↦ c) T)⁻¹ * splitWeylElement ((a : ℕ) + 1) (fun _ ↦ c) T

/-- The Weyl element `w_a(c)` sends `e_a` to `c e*_a`. -/
theorem floorWeylElement_mulVec_single_inl (a : Fin ϱ) (c : Rˣ) :
    ((floorWeylElement T a c : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ Pi.single (.inl a) 1 =
      (c : R) • Pi.single (.inr (.inr a)) 1 :=
  inv_splitWeylElement_mul_splitWeylElement_succ_mulVec_single_inl _ a

/-- The entry of the Weyl element `w_a(c)` of floor `a` in the row `e*_a` and the column `e_a` is
`c`. -/
@[simp]
theorem floorWeylElement_apply_eStar_inl (a : Fin ϱ) (c : Rˣ) :
    ((floorWeylElement T a c : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inr (.inr a)) (.inl a) = c := by
  have h := congrFun (floorWeylElement_mulVec_single_inl (T := T) a c) (.inr (.inr a))
  rw [mulVec_single_one, col_apply] at h
  rw [h]
  simp

/-- The diagonal entry `h(f_a, w_a(c) f_a)` of the frame Gram matrix of the Weyl element of floor
`a` is `c`. -/
theorem frameGram_floorWeylElement_castSucc_castSucc (a : Fin ϱ) (c : Rˣ) :
    frameGram T ((floorWeylElement T a c : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) a.castSucc a.castSucc = c := by
  rw [frameGram_apply_castSucc, besselFrame_castSucc, floorWeylElement_apply_eStar_inl]

/-- The Weyl element `w_a(c)` fixes the floors below `a`. -/
@[simp high]
theorem floorWeylElement_mem_floorFixingSubgroup (a : Fin ϱ) (c : Rˣ) :
    floorWeylElement T a c ∈ floorFixingSubgroup ϱ T a :=
  inv_splitWeylElement_mul_splitWeylElement_succ_mem_floorFixingSubgroup _ a

/-- The Weyl element `w_a(c)` sends `e*_a` to `(star c)⁻¹ e_a`. -/
theorem floorWeylElement_mulVec_single_eStar (a : Fin ϱ) (c : Rˣ) :
    ((floorWeylElement T a c : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ Pi.single (.inr (.inr a)) 1 =
      (((star c)⁻¹ : Rˣ) : R) • Pi.single (.inl a) 1 := by
  ext i
  rw [mulVec_single_one, col_apply, floorWeylElement, Subgroup.coe_mul, Units.val_mul,
    splitWeylElement_inv, coe_splitWeylElement, coe_splitWeylElement,
    mul_splitWeylMatrix_apply_eStar]
  rcases i with d | m | d
  · by_cases hd : d = a
    · subst hd; simp
    · simp [hd]
  · simp
  · simp only [lt_add_iff_pos_right, Order.lt_one_iff, ↓reduceIte, splitWeylMatrix_eStar_inl,
      Fin.val_fin_lt, Pi.star_apply, Units.coe_star, Units.coe_star_inv, Pi.smul_apply, ne_eq,
      reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, mul_zero]
    rw [diagonal_apply]
    split_ifs with hd h
    · exact (lt_irrefl a (hd ▸ h)).elim
    · rw [zero_mul]
    · rw [zero_mul]

/-- The Weyl element `w_a(c)` fixes the basis vectors other than `e_a` and `e*_a`. -/
theorem floorWeylElement_mulVec_single_of_ne (a : Fin ϱ) (c : Rˣ) {k : BesselIndex ϱ κ}
    (hk : k ≠ .inl a) (hk' : k ≠ .inr (.inr a)) :
    ((floorWeylElement T a c : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ Pi.single k 1 = Pi.single k 1 := by
  ext i
  rw [mulVec_single_one, col_apply]
  -- Below the floor `a` this is the membership in `H_a`; elsewhere both factors fix `k`.
  by_cases hlt : besselFloor k < a
  · rw [(mem_floorFixingSubgroup ϱ T).1 (floorWeylElement_mem_floorFixingSubgroup a c) i k hlt]
    simp [Matrix.one_apply, Pi.single_apply]
  rw [floorWeylElement, Subgroup.coe_mul, Units.val_mul, splitWeylElement_inv,
    coe_splitWeylElement, coe_splitWeylElement]
  rcases k with b | m | b
  · have hb : (b : ℕ) ≠ a := Fin.val_ne_of_ne fun h ↦ hk (h ▸ rfl)
    simp only [besselFloor_inl, not_lt] at hlt
    rw [mul_splitWeylMatrix_apply_inl, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      splitWeylMatrix_apply_inl_of_not_lt _ _ (by omega)]
    simp [Matrix.one_apply, Pi.single_apply]
  · rw [mul_splitWeylMatrix_apply_middle, splitWeylMatrix_apply_middle]
    simp [Matrix.one_apply, Pi.single_apply]
  · have hb : (b : ℕ) ≠ a := Fin.val_ne_of_ne fun h ↦ hk' (h ▸ rfl)
    simp only [besselFloor_eStar, not_lt] at hlt
    rw [mul_splitWeylMatrix_apply_eStar, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      splitWeylMatrix_apply_eStar_of_not_lt _ _ (by omega)]
    simp [Matrix.one_apply, Pi.single_apply]

/-- The inverse of the Weyl element `w_a(c)` is `w_a(star c)`. -/
@[simp]
theorem floorWeylElement_inv (a : Fin ϱ) (c : Rˣ) :
    (floorWeylElement T a c)⁻¹ = floorWeylElement T a (star c) := by
  set w := splitWeylElement a (fun _ : Fin ϱ ↦ c) T
  -- `star` of the constant family `c` is, by definition, the constant family `star c`.
  have hstar : (star fun _ : Fin ϱ ↦ c) = fun _ ↦ star c := rfl
  have hw : splitWeylElement a (fun _ : Fin ϱ ↦ star c) T = w⁻¹ := by
    rw [splitWeylElement_inv, hstar]
  -- `w_{a+1}(star c) = w⁻¹ w_a(star c)` with `w_a(star c) ∈ H_a`, so `w` commutes with it.
  have hsucc : splitWeylElement ((a : ℕ) + 1) (fun _ : Fin ϱ ↦ star c) T =
      w⁻¹ * floorWeylElement T a (star c) := by
    rw [floorWeylElement, hw, inv_inv, inv_mul_cancel_left]
  have hcomm : Commute w (splitWeylElement ((a : ℕ) + 1) (fun _ : Fin ϱ ↦ star c) T) := by
    rw [hsucc]
    exact (Commute.inv_right (Commute.refl w)).mul_right
      (commute_splitWeylElement _ (floorWeylElement_mem_floorFixingSubgroup a (star c)))
  rw [floorWeylElement, _root_.mul_inv_rev, inv_inv, splitWeylElement_inv, hstar,
    floorWeylElement, hw, inv_inv, hcomm.eq]

end TauCeti
