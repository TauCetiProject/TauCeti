/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The restriction of a bilinear form to the range of a linear map

For a bilinear form `B` on `M` and a linear map `A : N → M`, the quadratic form `x ↦ B x x` on the
range of `A` pulls back along `A : N → range A` to the quadratic form `v ↦ B (A v) (A v)` of `N`.
Since `N → range A` is surjective, this compares invariants of the two forms, such as their indices
of inertia.

## Main results

* `LinearMap.BilinForm.toQuadraticMap_restrict_range_comp_rangeRestrict`: the comparison.
-/

public section

/-- The quadratic form of the restriction of `B` to the range of a linear map `A`, composed with the
corestriction of `A`, is the quadratic form of the pullback of `B` along `A`. -/
theorem LinearMap.BilinForm.toQuadraticMap_restrict_range_comp_rangeRestrict {R M N : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (B : LinearMap.BilinForm R M) (A : N →ₗ[R] M) :
    (B.restrict A.range).toQuadraticMap.comp A.rangeRestrict = (B.comp A A).toQuadraticMap := by
  ext v
  simp [LinearMap.BilinMap.toQuadraticMap_apply]
