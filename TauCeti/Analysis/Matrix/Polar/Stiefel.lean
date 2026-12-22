/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Polar.Rectangular
import TauCeti.LinearAlgebra.Matrix.Gram.Stiefel

/-!
# The polar factor of a Stiefel tangent step

Let `X` be a real matrix with orthonormal columns and let `Z` satisfy
`Xᵀ * Z + Zᵀ * X = 0`. The step `X + Z` has full column rank, so its canonical polar
factor `R` has orthonormal columns. The identity `Rᵀ * R = 1` allows another tangent
step at `R`. Norm preservation is useful for estimating the distance between the
step and its polar retraction.

## References

* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, §7.3, equations
  (7.23) and (7.24).
-/

public section

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) {Z : Matrix m n ℝ}

/-- If `X` has orthonormal columns and `Z` is tangent at `X`, the polar factor of
`X + Z` also has orthonormal columns. -/
theorem transpose_polarFactor_add_mul_self_eq_one_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    (X + Z).polarFactorᵀ * (X + Z).polarFactor = 1 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (X + Z).conjTranspose_polarFactor_mul_self_eq_one_of_mulVec_injective
      (X.add_mulVec_injective_of_tangent hX hZ)

/-- If `X` has orthonormal columns and `Z` is tangent at `X`, the polar factor of
`X + Z` preserves the Euclidean norm. -/
theorem norm_toEuclideanLin_polarFactor_add_apply_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) (v : EuclideanSpace ℝ n) :
    ‖toEuclideanLin (X + Z).polarFactor v‖ = ‖v‖ :=
  (X + Z).norm_toEuclideanLin_polarFactor_apply_of_mulVec_injective
    (X.add_mulVec_injective_of_tangent hX hZ) v

end Matrix
