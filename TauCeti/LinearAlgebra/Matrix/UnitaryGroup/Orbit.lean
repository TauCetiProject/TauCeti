/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection

/-!
# Nonisotropic vector orbits of Hermitian isometries

The transvection orbit section gives transitivity on vectors of a fixed nonzero Hermitian square:
one of the two target signs lies in its domain. The Hermitian matrix itself may be singular.
-/

public section

open scoped Matrix

namespace Matrix

namespace unitaryGroupOf

/-- A Hermitian isometry carries `y` to `x` when their Hermitian squares are equal and nonzero.
No nonsingularity of the entire Hermitian form is needed. -/
theorem exists_mulVec_eq_of_eq_of_ne_zero {K n : Type*} [Field K] [StarRing K] [NeZero (2 : K)]
    [Fintype n] [DecidableEq n] {J : Matrix n n K} (hJ : J.IsHermitian) {x y : n → K}
    (hxy : star x ⬝ᵥ J *ᵥ x = star y ⬝ᵥ J *ᵥ y) (hy : star y ⬝ᵥ J *ᵥ y ≠ 0) :
    ∃ u : unitaryGroupOf J, ((u : GL n K) : Matrix n n K) *ᵥ y = x := by
  by_cases h : star x ⬝ᵥ J *ᵥ y - (star x ⬝ᵥ J *ᵥ x + star y ⬝ᵥ J *ᵥ y) / 2 = 0
  · have hneg : star (-x) ⬝ᵥ J *ᵥ (-x) = star y ⬝ᵥ J *ᵥ y := by
      simpa only [star_neg, neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg] using hxy
    have hs : (star y ⬝ᵥ J *ᵥ y + star y ⬝ᵥ J *ᵥ y) / 2 = star y ⬝ᵥ J *ᵥ y := by
      rw [← two_mul, mul_div_cancel_left₀ _ (NeZero.ne 2)]
    have hv : star x ⬝ᵥ J *ᵥ y = star y ⬝ᵥ J *ᵥ y := by
      rwa [hxy, hs, sub_eq_zero] at h
    have hn : star (-x) ⬝ᵥ J *ᵥ y -
        (star (-x) ⬝ᵥ J *ᵥ (-x) + star y ⬝ᵥ J *ᵥ y) / 2 ≠ 0 := by
      rw [hneg, hs, star_neg, neg_dotProduct, hv, sub_eq_add_neg, ← neg_add, ← two_mul]
      exact neg_ne_zero.mpr (mul_ne_zero (NeZero.ne _) hy)
    refine ⟨reflection hJ x * orbitSection hJ y (-x), ?_⟩
    rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, orbitSection_mulVec hJ hneg hn,
      mulVec_neg, reflection_mulVec_self hJ x (hxy.trans_ne hy), neg_neg]
  · exact ⟨orbitSection hJ y x, orbitSection_mulVec hJ hxy h⟩

end unitaryGroupOf

end Matrix
