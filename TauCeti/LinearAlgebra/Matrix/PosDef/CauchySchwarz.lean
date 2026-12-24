/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The strict Cauchy-Schwarz inequality for a positive definite matrix

Mathlib's `Matrix.PosDef.star_dotProduct_mulVec_mul_le` is the Cauchy-Schwarz inequality
`star (x* A y) * (x* A y) ≤ (x* A x) * (y* A y)` for a positive definite matrix `A`. This file
proves that the inequality is strict when `x` and `y` are linearly independent.

For a real positive definite `S`, applying the inequality to `x` and `S⁻¹ *ᵥ y` bounds the
squared dot product `(x ⬝ᵥ y) ^ 2` by `(x ⬝ᵥ S *ᵥ x) * (y ⬝ᵥ S⁻¹ *ᵥ y)`, with equality exactly
on the multiples of `S⁻¹ *ᵥ y`. This computes the largest value of the generalised Rayleigh
quotient `(x ⬝ᵥ y) ^ 2 / (x ⬝ᵥ S *ᵥ x)` of a rank-one form, as in Fisher's linear discriminant.

## Main statements

* `Matrix.PosDef.star_dotProduct_mulVec_mul_lt`: the strict Cauchy-Schwarz inequality for
  linearly independent vectors.
* `Matrix.PosDef.dotProduct_sq_le_mul_inv`: `(x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ S *ᵥ x) * (y ⬝ᵥ S⁻¹ *ᵥ y)`.
* `Matrix.PosDef.dotProduct_sq_eq_mul_inv_iff`: equality holds exactly when `x` is a multiple
  of `S⁻¹ *ᵥ y`, for `y ≠ 0`.
-/

public section

namespace Matrix.PosDef

section OrderedRing

variable {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R] [StarRing R]
  [IsOrderedAddMonoid R] [PosMulReflectLT R] [Nontrivial R]

/-- The **strict Cauchy-Schwarz inequality** for a positive definite matrix: for linearly
independent `x` and `y`, `star (x* A y) * (x* A y) < (x* A x) * (y* A y)`. -/
theorem star_dotProduct_mulVec_mul_lt {A : Matrix n n R} (hA : A.PosDef) {x y : n → R}
    (hxy : LinearIndependent R ![x, y]) :
    star (star x ⬝ᵥ A *ᵥ y) * (star x ⬝ᵥ A *ᵥ y) <
      (star x ⬝ᵥ A *ᵥ x) * (star y ⬝ᵥ A *ᵥ y) := by
  -- `z = (y* A y) • x - star (x* A y) • y` is not zero by the linear independence, and
  -- `0 < z* A z = (y* A y) * ((x* A x) * (y* A y) - star (x* A y) * (x* A y))`
  have hy : y ≠ 0 := by simpa using hxy.ne_zero 1
  have hyy := hA.dotProduct_mulVec_pos hy
  have hz : (star y ⬝ᵥ A *ᵥ y) • x - star (star x ⬝ᵥ A *ᵥ y) • y ≠ 0 := fun h ↦
    hyy.ne' (LinearIndependent.pair_iff.1 hxy _ _ (by rwa [neg_smul, ← sub_eq_add_neg])).1
  refine lt_of_mul_lt_mul_left (sub_pos.mp ((hA.dotProduct_mulVec_pos hz).trans_eq ?_)) hyy.le
  simp only [hA.isHermitian.star_dotProduct_mulVec_comm, star_sub, star_smul, mulVec_sub,
    mulVec_smul, dotProduct_sub, dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

end OrderedRing

section Real

variable {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}

/-- The **Cauchy-Schwarz inequality with the inverse matrix**: for a real positive definite `S`,
`(x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ S *ᵥ x) * (y ⬝ᵥ S⁻¹ *ᵥ y)`. It is the Cauchy-Schwarz inequality in the
inner product given by `S`, applied to `x` and `S⁻¹ *ᵥ y`. -/
theorem dotProduct_sq_le_mul_inv (hS : S.PosDef) (x y : n → ℝ) :
    (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ S *ᵥ x) * (y ⬝ᵥ S⁻¹ *ᵥ y) := by
  have hSu : S *ᵥ (S⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS.isUnit), one_mulVec]
  have h := hS.star_dotProduct_mulVec_mul_le x (S⁻¹ *ᵥ y)
  simp only [star_trivial, hSu] at h
  rwa [dotProduct_comm (S⁻¹ *ᵥ y) y, ← sq] at h

/-- **Equality in the Cauchy-Schwarz inequality with the inverse matrix**: for a real positive
definite `S` and `y ≠ 0`, `(x ⬝ᵥ y) ^ 2 = (x ⬝ᵥ S *ᵥ x) * (y ⬝ᵥ S⁻¹ *ᵥ y)` exactly when `x` is a
multiple of `S⁻¹ *ᵥ y`. -/
theorem dotProduct_sq_eq_mul_inv_iff (hS : S.PosDef) (x : n → ℝ) {y : n → ℝ} (hy : y ≠ 0) :
    (x ⬝ᵥ y) ^ 2 = (x ⬝ᵥ S *ᵥ x) * (y ⬝ᵥ S⁻¹ *ᵥ y) ↔ ∃ c : ℝ, x = c • (S⁻¹ *ᵥ y) := by
  have hSu : S *ᵥ (S⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS.isUnit), one_mulVec]
  constructor
  · intro h
    by_contra hx
    simp only [not_exists] at hx
    have hu : S⁻¹ *ᵥ y ≠ 0 := fun h0 ↦ hy (by rw [← hSu, h0, mulVec_zero])
    have hind : LinearIndependent ℝ ![x, S⁻¹ *ᵥ y] := by
      refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
      obtain rfl | hs := eq_or_ne s 0
      · simpa [hu] using hst
      · refine absurd ?_ (hx (-t / s))
        calc x = s⁻¹ • (s • x) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
          _ = (-t / s) • (S⁻¹ *ᵥ y) := by
            rw [eq_neg_of_add_eq_zero_left hst, smul_neg, smul_smul, ← neg_smul, neg_div,
              div_eq_inv_mul]
    have hlt := hS.star_dotProduct_mulVec_mul_lt hind
    simp only [star_trivial, hSu] at hlt
    rw [dotProduct_comm (S⁻¹ *ᵥ y) y, ← sq] at hlt
    exact hlt.ne h
  · rintro ⟨c, rfl⟩
    simp only [mulVec_smul, hSu, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm y]
    ring

end Real

end Matrix.PosDef
