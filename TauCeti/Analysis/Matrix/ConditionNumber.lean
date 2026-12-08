/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.DeterminantBound.L2OpNorm
public import TauCeti.Analysis.Normed.Ring.StableSequence

/-!
# The spectral condition number of a matrix from its singular values

For a square matrix `A` over `ℝ` or `ℂ` (any `RCLike` field) with the `ℓ²` operator norm, the
condition number `κ(A) = ‖A‖ ‖A⁻¹‖` (`TauCeti.conditionNumber`) is the quotient `σ₁ / σₙ` of the
largest and the smallest singular value: `‖A‖` is the largest singular value, and `‖A⁻¹‖` is the
reciprocal of the smallest one.

The singular values are those of `A.toEuclideanLin`, indexed from zero, so `σ₁` is the value at
index `0` and `σₙ` the value at index `Fintype.card n - 1`. The identities hold without an
invertibility hypothesis, by the junk values: for a singular matrix both `A⁻¹` and the smallest
singular value are `0`, and for an empty matrix all three quantities are `0`.

## Main results

* `Matrix.l2_opNorm_inv_eq_inv_singularValues`: `‖A⁻¹‖ = σₙ⁻¹`.
* `Matrix.conditionNumber_eq_singularValues_div`: `κ(A) = σ₁ / σₙ`.

## References

* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 12, (12.16).
-/

public section

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-- The `ℓ²` operator norm of the inverse of a square matrix is the reciprocal of its smallest
singular value, the singular value of `A.toEuclideanLin` at the zero-based index
`Fintype.card n - 1`. For a singular matrix both sides are `0`, as they are for an empty
matrix. -/
theorem l2_opNorm_inv_eq_inv_singularValues (A : Matrix n n 𝕜) :
    ‖A⁻¹‖ = (A.toEuclideanLin.singularValues (Fintype.card n - 1))⁻¹ := by
  rw [l2_opNorm_inv_eq_inv_minimalStretch, LinearMap.minimalStretch_def, finrank_euclideanSpace]

/-- **The spectral condition number from the singular values.** For the `ℓ²` operator norm, the
condition number `‖A‖ ‖A⁻¹‖` of a square matrix is the quotient of its largest and its smallest
singular value, the singular values of `A.toEuclideanLin` at the zero-based indices `0` and
`Fintype.card n - 1`. For a singular matrix both sides are `0`, as they are for an empty
matrix. -/
theorem conditionNumber_eq_singularValues_div (A : Matrix n n 𝕜) :
    TauCeti.conditionNumber A =
      A.toEuclideanLin.singularValues 0 /
        A.toEuclideanLin.singularValues (Fintype.card n - 1) := by
  rw [TauCeti.conditionNumber_def, ← nonsing_inv_eq_ringInverse,
    l2_opNorm_inv_eq_inv_singularValues, l2_opNorm_eq_singularValues_zero, div_eq_mul_inv]

end Matrix
