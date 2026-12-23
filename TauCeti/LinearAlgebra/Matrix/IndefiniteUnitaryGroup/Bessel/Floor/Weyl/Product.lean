/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Weyl.Basic

/-!
# Products of Weyl elements and the diagonal frame entries

The Weyl element `w_p` of the first `l` hyperbolic pairs (`TauCeti.splitWeylElement`) is a product
of the Weyl elements `w_a(p_a)` of the floors `a < l` (`TauCeti.floorWeylElement`):
`w_{a+1}(p) = w_a(p) w_a(p_a)` (`TauCeti.splitWeylElement_succ`), and `w_0(p) = 1`
(`TauCeti.splitWeylElement_zero`).

The diagonal entry `h(f_a, w_a(c) f_a)` of the frame Gram matrix of `w_a(c)` is `c`
(`TauCeti.frameGram_floorWeylElement_castSucc_castSucc`); `simp` evaluates it through the entry
of `w_a(c)` at `(e*_a, e_a)` (`TauCeti.floorWeylElement_apply_eStar_inl`). Since `h(f_a, y f_a)`
is unchanged when `y` is multiplied on either side by an element of `Q_{a+1} ∩ H_a`
(`TauCeti.frameGram_mul_left_castSucc_castSucc`,
`TauCeti.frameGram_mul_right_castSucc_castSucc`), these are the coordinates in which the form of
floor `a + 1` descends to floor `a`.

## References

Adapted from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean):
`New.Floors.FloorGroups.weylElem_succ` and `New.Floors.FloorGroups.frameGram_floorWeyl` in
`src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean`.
-/

@[expose] public section

open Matrix Function

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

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

/-- The Weyl element of the first `a + 1` pairs is that of the first `a` pairs times the Weyl
element of floor `a` with parameter `p_a`. -/
theorem splitWeylElement_succ (p : Fin ϱ → Rˣ) (a : Fin ϱ) :
    splitWeylElement ((a : ℕ) + 1) p T = splitWeylElement a p T * floorWeylElement T a (p a) := by
  have key (M N : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (i j : BesselIndex ϱ κ) :
      (M * N) i j = (M *ᵥ (N *ᵥ Pi.single j 1)) i := by
    rw [mulVec_mulVec, mulVec_single_one, col_apply]
  ext i j
  rw [Subgroup.coe_mul, Units.val_mul, key]
  have ha := a.isLt
  rcases j with b | m | b
  · by_cases hb : b = a
    · subst hb
      rw [floorWeylElement_mulVec_single_inl, coe_splitWeylElement, coe_splitWeylElement,
        mulVec_smul, mulVec_single_one]
      rcases i with d | n | d <;> simp [diagonal_apply] <;> split_ifs <;> simp_all
    · rw [floorWeylElement_mulVec_single_of_ne a _ (fun h ↦ hb (Sum.inl_injective h)) (by simp),
        coe_splitWeylElement, coe_splitWeylElement, mulVec_single_one]
      have hb' : (b : ℕ) ≠ a := Fin.val_ne_of_ne hb
      rcases i with d | n | d <;> simp [diagonal_apply] <;> split_ifs <;>
        simp_all <;> omega
  · rw [floorWeylElement_mulVec_single_of_ne a _ (by simp) (by simp), coe_splitWeylElement,
      coe_splitWeylElement, mulVec_single_one, col_apply, splitWeylMatrix_apply_middle,
      splitWeylMatrix_apply_middle]
  · by_cases hb : b = a
    · subst hb
      rw [floorWeylElement_mulVec_single_eStar, coe_splitWeylElement, coe_splitWeylElement,
        mulVec_smul, mulVec_single_one]
      rcases i with d | n | d <;> simp [diagonal_apply] <;> split_ifs <;> simp_all
    · rw [floorWeylElement_mulVec_single_of_ne a _ (by simp)
        (fun h ↦ hb (Sum.inr_injective (Sum.inr_injective h))), coe_splitWeylElement,
        coe_splitWeylElement, mulVec_single_one]
      have hb' : (b : ℕ) ≠ a := Fin.val_ne_of_ne hb
      rcases i with d | n | d <;> simp [diagonal_apply] <;> split_ifs <;>
        simp_all <;> omega

/-- The Weyl element of the first `a + 1` pairs for `r` with the entry `a` replaced by `c` is
`w_r w_a(c)`. -/
theorem splitWeylElement_succ_update (r : ℕ → Rˣ) (a : Fin ϱ) (c : Rˣ) :
    splitWeylElement ((a : ℕ) + 1) (fun b : Fin ϱ ↦ update r a c b) T =
      splitWeylElement a (fun b : Fin ϱ ↦ r b) T * floorWeylElement T a c := by
  rw [splitWeylElement_succ]
  congr 1
  · exact splitWeylElement_congr fun b hb ↦ update_of_ne (by omega) _ _
  · simp

end TauCeti
