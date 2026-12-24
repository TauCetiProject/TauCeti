/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Cauchy-Schwarz type inequalities for positive (semi)definite matrices

Mathlib's `Matrix.PosDef.star_dotProduct_mulVec_mul_le` is the Cauchy-Schwarz inequality
`star (x* A y) * (x* A y) ≤ (x* A x) * (y* A y)` for a positive definite matrix `A`. This file
proves that the inequality is strict when `x` and `y` are linearly independent, and that for a
positive semidefinite `B` the pulled-back form `Cᴴ * B * C` of a vector `ζ` is bounded by the form
`B` of every vector `v` whose `B`-pairings against the columns of `C` agree with those of `C ζ`.

## Main statements

* `Matrix.PosDef.star_dotProduct_mulVec_mul_lt`: the strict Cauchy-Schwarz inequality for
  linearly independent vectors.
* `Matrix.PosSemidef.star_dotProduct_conjTranspose_mul_mul_mulVec_le`: if
  `Cᴴ *ᵥ (B *ᵥ v) = (Cᴴ * B * C) *ᵥ ζ`, then `ζ* (Cᴴ * B * C) ζ ≤ v* B v`.
-/

public section

namespace Matrix.PosDef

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

end Matrix.PosDef

namespace Matrix.PosSemidef

/-- **The orthogonal projection does not increase a positive semidefinite form.** If `B` is
positive semidefinite and `Cᴴ *ᵥ (B *ᵥ v) = (Cᴴ * B * C) *ᵥ ζ`, i.e. `C ζ` is a `B`-orthogonal
projection of `v` onto the column space of `C`, then `ζ* (Cᴴ * B * C) ζ ≤ v* B v`. -/
theorem star_dotProduct_conjTranspose_mul_mul_mulVec_le {m n R : Type*} [Fintype m] [Fintype n]
    [Ring R] [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R] {B : Matrix m m R}
    (hB : B.PosSemidef) (C : Matrix m n R) {v : m → R} {ζ : n → R}
    (h : Cᴴ *ᵥ (B *ᵥ v) = (Cᴴ * B * C) *ᵥ ζ) :
    star ζ ⬝ᵥ (Cᴴ * B * C) *ᵥ ζ ≤ star v ⬝ᵥ B *ᵥ v := by
  -- Expand `0 ≤ (v - C ζ)* B (v - C ζ)`: the three terms involving `C ζ` all equal
  -- `ζ* (Cᴴ * B * C) ζ`.
  have hcross : star (C *ᵥ ζ) ⬝ᵥ B *ᵥ v = star ζ ⬝ᵥ (Cᴴ * B * C) *ᵥ ζ := by
    rw [star_mulVec_dotProduct, h]
  have hcross' : star v ⬝ᵥ B *ᵥ (C *ᵥ ζ) = star ζ ⬝ᵥ (Cᴴ * B * C) *ᵥ ζ := by
    rw [← hB.isHermitian.star_dotProduct_mulVec_comm, hcross,
      (isHermitian_conjTranspose_mul_mul C hB.isHermitian).star_dotProduct_mulVec_comm]
  have hsq : star (C *ᵥ ζ) ⬝ᵥ B *ᵥ (C *ᵥ ζ) = star ζ ⬝ᵥ (Cᴴ * B * C) *ᵥ ζ :=
    (star_dotProduct_conjTranspose_mul_mul_mulVec C B C ζ ζ).symm
  have hnonneg := hB.dotProduct_mulVec_nonneg (v - C *ᵥ ζ)
  simpa only [star_sub, mulVec_sub, dotProduct_sub, sub_dotProduct, hcross, hcross', hsq, sub_self,
    sub_zero, sub_nonneg] using hnonneg

end Matrix.PosSemidef
