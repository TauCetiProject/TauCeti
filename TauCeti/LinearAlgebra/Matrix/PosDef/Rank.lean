/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
public import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Full-rank congruences of positive-definite matrices

For a rectangular matrix `B`, congruence sends a positive-definite matrix `A` to
`B * A * Bᴴ`.  The result is positive definite exactly when the rows of `B` are independent,
or equivalently when `B` has full row rank.  This file records those equivalences in the form
needed to transport positive-definite covariance matrices along surjective linear maps.

The real-transpose specialization is intended for covariance matrices, including the rectangular
congruences arising when finite-dimensional probability distributions are pushed forward along
surjective linear maps.

## Main results

* `Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card`,
  `Matrix.isUnit_mul_conjTranspose_self_iff_rank_eq_card`: a Gram matrix is invertible exactly
  when the matrix has full rank.
* `Matrix.PosDef.mul_mul_conjTranspose_same_iff_vecMul_injective` characterizes when a rectangular
  congruence of a positive-definite matrix stays positive definite.
* `Matrix.PosDef.mul_mul_conjTranspose_same_iff_rank_eq_card` states the same criterion as full
  row rank.
* `Matrix.PosDef.conjTranspose_map_mul_mul_map`: the congruence `f(B)ᴴ * A * f(B)` is positive
  definite when `B`, over a field, has linearly independent columns and `f` is a ring homomorphism.
* `Matrix.PosDef.mul_mul_transpose_same_iff_rank_eq_card` is the real-matrix form used for
  covariance matrices.

-/

public section

open scoped Matrix

namespace Matrix

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]

namespace PosDef

variable [PartialOrder K] [StarRing K]

/-- Congruence of a positive-definite matrix by a rectangular matrix is positive definite exactly
when right multiplication by that matrix is injective. -/
theorem mul_mul_conjTranspose_same_iff_vecMul_injective {A : Matrix n n K} (hA : A.PosDef)
    (B : Matrix m n K) :
    (B * A * Bᴴ).PosDef ↔ Function.Injective B.vecMul := by
  classical
  refine ⟨fun hBA => ?_, hA.mul_mul_conjTranspose_same⟩
  have hcongr : Function.Injective (B * A * Bᴴ).vecMul :=
    Matrix.vecMul_injective_of_isUnit hBA.isUnit
  intro x y hxy
  apply hcongr
  simpa only [vecMul_vecMul] using congrArg (fun z => (z ᵥ* A) ᵥ* Bᴴ) hxy

/-- Congruence of a positive-definite matrix by a rectangular matrix is positive definite exactly
when the rectangular matrix has full row rank. -/
theorem mul_mul_conjTranspose_same_iff_rank_eq_card {A : Matrix n n K} (hA : A.PosDef)
    (B : Matrix m n K) :
    (B * A * Bᴴ).PosDef ↔ B.rank = Fintype.card m := by
  rw [hA.mul_mul_conjTranspose_same_iff_vecMul_injective,
    rank_eq_card_iff_vecMul_injective]

/-- The congruence `f(B)ᴴ A f(B)` of a positive-definite matrix over a ring `R` by the image of a
matrix `B` over a field with injective `mulVec` (linearly independent columns) under a ring
homomorphism `f` is positive definite. -/
theorem conjTranspose_map_mul_mul_map {R F : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [Field F] {A : Matrix n n R} (hA : A.PosDef) {B : Matrix n m F}
    (hB : Function.Injective B.mulVec) (f : F →+* R) : ((B.map f)ᴴ * A * B.map f).PosDef := by
  classical
  -- A left inverse of `B` over `F` maps under `f` to a left inverse of `f(B)`.
  obtain ⟨l, hl⟩ := exists_mul_eq_one_of_linearIndependent_col (mulVec_injective_iff.mp hB)
  exact hA.conjTranspose_mul_mul_same (mulVec_injective_of_mul_eq_one (map_mul_map_eq_one l f hl))

end PosDef

section Gram

variable [PartialOrder K] [StarRing K] [StarOrderedRing K]

/-- The Gram matrix `Fᴴ * F` is invertible exactly when `F` has full column rank. -/
theorem isUnit_conjTranspose_mul_self_iff_rank_eq_card [DecidableEq n] (F : Matrix m n K) :
    IsUnit (Fᴴ * F) ↔ F.rank = Fintype.card n := by
  rw [← mulVec_injective_iff_isUnit, ← rank_eq_card_iff_mulVec_injective,
    rank_conjTranspose_mul_self]

/-- The Gram matrix `G * Gᴴ` is invertible exactly when `G` has full row rank. -/
theorem isUnit_mul_conjTranspose_self_iff_rank_eq_card [DecidableEq m] (G : Matrix m n K) :
    IsUnit (G * Gᴴ) ↔ G.rank = Fintype.card m := by
  rw [← mulVec_injective_iff_isUnit, ← rank_eq_card_iff_mulVec_injective,
    rank_self_mul_conjTranspose]

end Gram

end Matrix

namespace Matrix.PosDef

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A real rectangular congruence `B * A * Bᵀ` of a positive-definite matrix is positive
definite exactly when `B` has full row rank. -/
theorem mul_mul_transpose_same_iff_rank_eq_card {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) :
    (B * A * Bᵀ).PosDef ↔ B.rank = Fintype.card m := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hA.mul_mul_conjTranspose_same_iff_rank_eq_card B

end Matrix.PosDef
