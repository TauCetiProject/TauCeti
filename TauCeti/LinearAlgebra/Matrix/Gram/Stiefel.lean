/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Gram.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.Order.Ring.NonZeroDivisors
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Basic

/-!
# The Gram matrix of a Stiefel tangent step

Let `X` be a real matrix with orthonormal columns and let `Z` be tangent at `X`, so
`Xᵀ * Z + Zᵀ * X = 0`. The Gram matrix of `X + Z` is `1 + Zᵀ * Z`. In particular,
`X + Z` has full column rank for every such `Z`, as required for the polar retraction.

More generally, for any `X` the tangency condition makes the cross terms cancel, so
`(X + Z)ᵀ * (X + Z) = Xᵀ * X + Zᵀ * Z`; this is the form used for steps from matrices that
only approximately have orthonormal columns. Directions of the form `W * X` with `W`
skew-symmetric are always tangent at `X`.

The Gram identity needs neither associativity of multiplication nor unit laws for the
diagonal entry `1`. Over a commutative ring with a compatible linear order, the bound
`Matrix.one_le_det_one_add_transpose_mul_self` gives injectivity of multiplication by
`X + Z` on column vectors even when the ring has zero divisors.

## References

* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, §7.3, equation (7.23).
-/

public section

namespace Matrix

variable {m n R : Type*} [Fintype m] [DecidableEq n]

omit [DecidableEq n] in
/-- If `Xᵀ * Z + Zᵀ * X = 0`, the Gram matrix of `X + Z` is `Xᵀ * X + Zᵀ * Z`: the cross
terms cancel. No condition on `Xᵀ * X` is needed. -/
theorem transpose_add_mul_self_eq_add_of_tangent [NonUnitalNonAssocSemiring R]
    (X : Matrix m n R) {Z : Matrix m n R} (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    (X + Z)ᵀ * (X + Z) = Xᵀ * X + Zᵀ * Z := by
  simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]
  grind

/-- For `Xᵀ * X = 1` and `Z` tangent at `X`, the Gram matrix of `X + Z` is `1 + Zᵀ * Z`. -/
theorem transpose_add_mul_self_of_tangent [NonUnitalNonAssocSemiring R] [One R]
    (X : Matrix m n R) {Z : Matrix m n R}
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    (X + Z)ᵀ * (X + Z) = 1 + Zᵀ * Z := by
  rw [X.transpose_add_mul_self_eq_add_of_tangent hZ, hX]

omit [DecidableEq n] in
/-- Left multiplication by a skew-symmetric matrix produces a tangent vector: if `Wᵀ = -W`,
then `W * X` is tangent at `X`, that is, `Xᵀ * (W * X) + (W * X)ᵀ * X = 0`. -/
theorem transpose_mul_mul_add_transpose_mul_eq_zero_of_transpose_eq_neg
    [NonUnitalCommRing R] (X : Matrix m n R) {W : Matrix m m R} (hW : Wᵀ = -W) :
    Xᵀ * (W * X) + (W * X)ᵀ * X = 0 := by
  rw [transpose_mul, hW, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc,
    add_neg_cancel]

variable [Fintype n] [CommRing R] [LinearOrder R] [IsOrderedRing R]

/-- If `Xᵀ * X = 1` and `Z` is tangent at `X`, multiplication by `X + Z` is injective. -/
theorem add_mulVec_injective_of_tangent (X : Matrix m n R) {Z : Matrix m n R}
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    Function.Injective (X + Z).mulVec := by
  refine mulVec_injective_iff.mpr (Nonsingular.linearIndependent_col_of_mul (A := (X + Z)ᵀ)
    (nonsingular_iff_det_mem_nonZeroDivisors.mpr ?_))
  rw [X.transpose_add_mul_self_of_tangent hX hZ]
  exact TauCeti.mem_nonZeroDivisors_of_one_le Z.one_le_det_one_add_transpose_mul_self

end Matrix
