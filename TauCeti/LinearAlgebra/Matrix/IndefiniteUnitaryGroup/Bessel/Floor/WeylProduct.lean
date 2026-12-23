/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Weyl

/-!
# Products of Weyl elements and the diagonal frame entries

The Weyl element `w_p` of the first `l` hyperbolic pairs (`TauCeti.splitWeylElement`) is a product
of the Weyl elements `w_a(p_a)` of the floors `a < l` (`TauCeti.floorWeylElement`):
`w_{a+1}(p) = w_a(p) w_a(p_a)` (`TauCeti.splitWeylElement_succ`), and `w_0(p) = 1`.

The diagonal entry `h(f_a, y f_a)` of the frame Gram matrix of `y` is unchanged when `y` is
multiplied on either side by an element of `Q_{a+1} ∩ H_a`
(`TauCeti.frameGram_mul_left_castSucc`, `TauCeti.frameGram_mul_right_castSucc`), and at
`w_a(c)` it is `c` (`TauCeti.frameGram_floorWeylElement`). These are the coordinates in which the
form of floor `a + 1` descends to floor `a` (`ShortGRH/PairsOfFramesAtOnePlace/README.md`
§3.2 (e)).

## References

Adapted from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean):
`New.Floors.FloorGroups.weylElem_succ` and `New.Floors.FloorGroups.frameGram_floorWeyl` in
`src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean`, and `New.Floors.frameGram_diag_mul` in
`src/New/Spanning/Frames/Densities.lean`.
-/

@[expose] public section

open Matrix Function

namespace TauCeti

section SplitWeyl

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {μ : Type*} [Fintype μ] [DecidableEq μ]

/-- The Weyl element of no hyperbolic pair is `1`. -/
@[simp]
theorem splitWeylElement_zero (p : Fin ϱ → Rˣ) (T : Matrix μ μ R) :
    splitWeylElement 0 p T = 1 := by
  refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
  rw [coe_splitWeylElement, Subgroup.coe_one, Units.val_one]
  rcases j with b | j | b
  · exact splitWeylMatrix_apply_inl_of_not_lt 0 p (Nat.not_lt_zero _) i
  · exact splitWeylMatrix_apply_middle 0 p i j
  · exact splitWeylMatrix_apply_eStar_of_not_lt 0 p (Nat.not_lt_zero _) i

end SplitWeyl

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- An element of `Q_{a+1} ∩ H_a` fixes `e_a`: its column `e_a` is that of `1`. -/
theorem apply_inl_of_mem_partialUnitriangularSubgroup_succ {a : Fin ϱ}
    {g : unitaryGroupOf (splitGram ϱ T)} (hgQ : g ∈ partialUnitriangularSubgroup ϱ T (a + 1))
    (hgH : g ∈ floorFixingSubgroup ϱ T a) (i : BesselIndex ϱ κ) :
    ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inl a) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i (.inl a) := by
  by_cases hi : besselFloor i < a
  · exact apply_row_of_mem_floorFixingSubgroup a.isLt.le hgH hi _
  · refine mem_partialUnitriangularSubgroup.1 hgQ i _ ?_ (Or.inl ?_)
    · have ha := a.isLt
      rcases i with c | (k | u) | c <;> simp at hi ⊢ <;> omega
    · simp

/-- For an isometry `x` of the split form `S`, `S x = (x⁻¹)ᴴ S`. -/
theorem splitGram_mul_eq_star_inv_mul (x : unitaryGroupOf (splitGram ϱ T)) :
    splitGram ϱ T * ((x : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      star (((x⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) * splitGram ϱ T := by
  have h : star ((x : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *
      splitGram ϱ T * ((x : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) = splitGram ϱ T :=
    mem_unitaryGroupOf_iff.1 x.property
  calc _ = star (((x⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *
        (star ((x : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *
          splitGram ϱ T * ((x : GL (BesselIndex ϱ κ) R) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← star_mul, Subgroup.coe_inv, Units.mul_inv,
          star_one, Matrix.one_mul]
    _ = _ := by rw [h]

/-- Left multiplication by an element of `Q_{a+1} ∩ H_a` keeps the diagonal entry `h(f_a, y f_a)`
of the frame Gram matrix. -/
theorem frameGram_mul_left_castSucc {a : Fin ϱ} {x : unitaryGroupOf (splitGram ϱ T)}
    (hQ : x ∈ partialUnitriangularSubgroup ϱ T (a + 1)) (hH : x ∈ floorFixingSubgroup ϱ T a)
    (y : unitaryGroupOf (splitGram ϱ T)) :
    frameGram T (((x * y : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) a.castSucc a.castSucc =
      frameGram T ((y : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        a.castSucc a.castSucc := by
  have h (i : BesselIndex ϱ κ) :=
    apply_inl_of_mem_partialUnitriangularSubgroup_succ (inv_mem hQ) (inv_mem hH) i
  simp only [frameGram_apply, besselFrame_castSucc, Subgroup.coe_mul, Units.val_mul]
  rw [← Matrix.mul_assoc, splitGram_mul_eq_star_inv_mul, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.star_apply, h]
  simp [Matrix.one_apply]

/-- Right multiplication by an element of `Q_{a+1} ∩ H_a` keeps the diagonal entry
`h(f_a, y f_a)` of the frame Gram matrix. -/
theorem frameGram_mul_right_castSucc {a : Fin ϱ} {x : unitaryGroupOf (splitGram ϱ T)}
    (hQ : x ∈ partialUnitriangularSubgroup ϱ T (a + 1)) (hH : x ∈ floorFixingSubgroup ϱ T a)
    (y : unitaryGroupOf (splitGram ϱ T)) :
    frameGram T (((y * x : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) a.castSucc a.castSucc =
      frameGram T ((y : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        a.castSucc a.castSucc := by
  simp only [frameGram_apply, besselFrame_castSucc, Subgroup.coe_mul, Units.val_mul]
  rw [← Matrix.mul_assoc, Matrix.mul_apply]
  simp [apply_inl_of_mem_partialUnitriangularSubgroup_succ hQ hH, Matrix.one_apply]

/-- The diagonal entry `h(f_a, w_a(c) f_a)` of the frame Gram matrix of the Weyl element of floor
`a` is `c`. -/
theorem frameGram_floorWeylElement (a : Fin ϱ) (c : Rˣ) :
    frameGram T ((floorWeylElement T a c : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) a.castSucc a.castSucc = c := by
  have h := congrFun (floorWeylElement_mulVec_single_inl (T := T) a c) (.inr (.inr a))
  rw [mulVec_single_one, col_apply] at h
  rw [frameGram_apply, besselFrame_castSucc, Matrix.mul_apply]
  simp [splitGram_apply_inl, Matrix.one_apply, h]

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
  · refine Subtype.ext (Units.ext ?_)
    rw [coe_splitWeylElement, coe_splitWeylElement]
    exact splitWeylMatrix_congr _ _ fun b hb ↦ update_of_ne (by omega) _ _
  · simp

end TauCeti
