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

## Main statements

* `Matrix.PosDef.star_dotProduct_mulVec_mul_lt`: the strict Cauchy-Schwarz inequality for
  linearly independent vectors.
-/

public section

namespace Matrix.PosDef

variable {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R] [StarRing R] [IsOrderedRing R]
  [PosMulReflectLT R] [Nontrivial R]

/-- The **strict Cauchy-Schwarz inequality** for a positive definite matrix: for linearly
independent `x` and `y`, `star (x* A y) * (x* A y) < (x* A x) * (y* A y)`. -/
theorem star_dotProduct_mulVec_mul_lt {A : Matrix n n R} (hA : A.PosDef) {x y : n → R}
    (hxy : LinearIndependent R ![x, y]) :
    star (star x ⬝ᵥ A *ᵥ y) * (star x ⬝ᵥ A *ᵥ y) <
      (star x ⬝ᵥ A *ᵥ x) * (star y ⬝ᵥ A *ᵥ y) := by
  -- the proof of `Matrix.PosDef.star_dotProduct_mulVec_mul_le`, with strict positivity at the
  -- vector `(y* A y) • x - star (x* A y) • y`, which is not zero by the linear independence
  have hy : y ≠ 0 := by simpa using hxy.ne_zero 1
  have hyy := hA.dotProduct_mulVec_pos hy
  have hz : (star y ⬝ᵥ A *ᵥ y) • x - star (star x ⬝ᵥ A *ᵥ y) • y ≠ 0 := fun h ↦
    hyy.ne' (LinearIndependent.pair_iff.1 hxy _ _ (by rwa [neg_smul, ← sub_eq_add_neg])).1
  refine lt_of_mul_lt_mul_left (sub_pos.mp ((hA.dotProduct_mulVec_pos hz).trans_eq ?_)) hyy.le
  simp only [hA.isHermitian.star_dotProduct_mulVec_comm, star_sub, star_smul, mulVec_sub,
    mulVec_smul, dotProduct_sub, dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

end Matrix.PosDef
