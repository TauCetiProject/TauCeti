/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Kronecker products of symmetric and positive definite matrices

The block-diagonal product `1 ⊗ₖ A` preserves positive definiteness over any star ring with
an additive order. Both index types may be infinite, since positive definiteness tests only
finitely supported vectors. This covers orthogonal sums of copies of one rational Gram matrix.
The symmetry result needs only multiplication. Conversely, over a field the determinant of a
Kronecker product splits into powers of the determinants of its factors, so a positive definite
Kronecker product has positive definite positive semidefinite factors; the other index type must
be nonempty, since an empty factor makes the product the empty matrix.

## Main results

* `Matrix.IsSymm.kronecker`: the Kronecker product of symmetric matrices is symmetric.
* `Matrix.finsupp_sum_one_kronecker`: the finitely supported quadratic expression for `1 ⊗ₖ A`
  decomposes into the expressions for `A` on its blocks.
* `Matrix.PosDef.one_kronecker`: if `A` is positive definite, so is `1 ⊗ₖ A`.
* `Matrix.PosDef.of_kronecker_left`, `Matrix.PosDef.of_kronecker_right`: over a field, a
  positive semidefinite factor of a positive definite Kronecker product is positive definite when
  the other factor's index type is nonempty.
-/

public section

open scoped Kronecker

namespace Matrix

variable {R m n : Type*}

/-- The Kronecker product of symmetric matrices is symmetric. -/
theorem IsSymm.kronecker [Mul R] {A : Matrix m m R} {B : Matrix n n R}
    (hA : A.IsSymm) (hB : B.IsSymm) : (A ⊗ₖ B).IsSymm := by
  rw [IsSymm, ← kroneckerMap_transpose, hA.eq, hB.eq]

/-- The finitely supported quadratic expression for `1 ⊗ₖ A` is the sum of those for `A`
on the blocks. -/
theorem finsupp_sum_one_kronecker [NonAssocSemiring R] [Star R] [DecidableEq m]
    (A : Matrix n n R) (x : m × n →₀ R) :
    (x.sum fun i xi => x.sum fun j xj => star xi * ((1 : Matrix m m R) ⊗ₖ A) i j * xj) =
      x.curry.sum (fun _ y => y.sum fun i yi => y.sum fun j yj => star yi * A i j * yj) := by
  rw [← Finsupp.uncurry_curry x]
  simp only [Finsupp.sum_uncurry_index, Finsupp.curry_uncurry]
  refine Finsupp.sum_congr fun i hi => Finsupp.sum_congr fun a _ => ?_
  simp [Matrix.one_apply, mul_ite, ite_mul, Finsupp.sum, Finset.sum_ite_irrel,
    -Finsupp.support_curry, Finsupp.mem_support_iff.mp hi]

/-- If `A` is positive definite, then so is the block-diagonal matrix `1 ⊗ₖ A`. -/
theorem PosDef.one_kronecker [Ring R] [PartialOrder R] [StarRing R]
    [IsOrderedAddMonoid R] [DecidableEq m] {A : Matrix n n R}
    (hA : A.PosDef) : ((1 : Matrix m m R) ⊗ₖ A).PosDef := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.one_kronecker, isHermitian_reindex_iff, isHermitian_blockDiagonal_iff]
    exact fun _ => hA.isHermitian
  -- Group the test vector by blocks; each nonzero block contributes a positive term.
  have hc : x.curry ≠ 0 := by
    simpa only [Finsupp.coe_curryAddEquiv] using Finsupp.curryAddEquiv.map_ne_zero_iff.2 hx
  rw [finsupp_sum_one_kronecker]
  exact Finsupp.sum_pos (fun i hi => hA.2 (Finsupp.mem_support_iff.mp hi)) hc

section Field

variable {K : Type*} [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K] [Finite m]
  [Finite n] {A : Matrix m m K} {B : Matrix n n K}

/-- If a Kronecker product `A ⊗ₖ B` is positive definite and the right index type is nonempty,
then the positive semidefinite left factor `A` is positive definite. -/
theorem PosDef.of_kronecker_left [Nonempty n] (h : (A ⊗ₖ B).PosDef) (hA : A.PosSemidef) :
    A.PosDef := by
  classical
  cases nonempty_fintype m
  cases nonempty_fintype n
  have hdet := (isUnit_iff_isUnit_det _).mp h.isUnit
  rw [det_kronecker, IsUnit.mul_iff] at hdet
  rw [hA.posDef_iff_det_ne_zero]
  exact (isUnit_pow_iff Fintype.card_ne_zero).mp hdet.1 |>.ne_zero

/-- If a Kronecker product `A ⊗ₖ B` is positive definite and the left index type is nonempty,
then the positive semidefinite right factor `B` is positive definite. -/
theorem PosDef.of_kronecker_right [Nonempty m] (h : (A ⊗ₖ B).PosDef) (hB : B.PosSemidef) :
    B.PosDef := by
  classical
  cases nonempty_fintype m
  cases nonempty_fintype n
  have hdet := (isUnit_iff_isUnit_det _).mp h.isUnit
  rw [det_kronecker, IsUnit.mul_iff] at hdet
  rw [hB.posDef_iff_det_ne_zero]
  exact (isUnit_pow_iff Fintype.card_ne_zero).mp hdet.2 |>.ne_zero

end Field

end Matrix
