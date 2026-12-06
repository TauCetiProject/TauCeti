/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.Geometry.Symplectic.Finrank

/-!
# The determinant of an almost complex structure

An almost complex structure `J` of a real vector space `V` has determinant one
(`TauCeti.AlmostComplexStructure.det_toLinearMap`). Since `J` squares to `-1`,
`(det J)² = det (-1) = (-1) ^ dim V = 1`, the dimension of `V` being even, and since
`(1 + J)² = 2 J`, `2 ^ dim V * det J = det (1 + J) ^ 2 ≥ 0`.

Integrating by parts against an almost complex structure moves `J` from one factor of a wedge
product to the other at the cost of its determinant, which this makes trivial.

## Main results

* `TauCeti.AlmostComplexStructure.det_toLinearMap`: `det J = 1`.
-/

public section

namespace TauCeti.AlmostComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The determinant of an almost complex structure is one.** Its square is
`det (J ∘ J) = det (-1) = (-1) ^ dim V = 1`, the dimension of `V` being even, and it is
nonnegative, since `2 ^ dim V * det J = det (2 J) = det ((1 + J) ∘ (1 + J)) = det (1 + J) ^ 2`. -/
@[simp]
theorem det_toLinearMap (J : AlmostComplexStructure V) : LinearMap.det J.toLinearMap = 1 := by
  have hev := J.even_finrank_real
  have hsq : LinearMap.det J.toLinearMap ^ 2 = 1 := by
    have hdet : LinearMap.det (-1 : Module.End ℝ V) = (-1) ^ Module.finrank ℝ V := by
      simpa using LinearMap.det_smul (-1 : ℝ) (1 : Module.End ℝ V)
    rw [sq, ← map_mul, J.toLinearMap_mul_self, hdet, hev.neg_one_pow]
  have hnn : 0 ≤ LinearMap.det J.toLinearMap := by
    have h2 : (1 + J.toLinearMap) * (1 + J.toLinearMap) = (2 : ℝ) • J.toLinearMap := by
      rw [add_mul, one_mul, mul_add, mul_one, J.toLinearMap_mul_self, two_smul]
      abel
    have h := congrArg LinearMap.det h2
    rw [map_mul, LinearMap.det_smul] at h
    exact nonneg_of_mul_nonneg_right (h ▸ mul_self_nonneg _) (by positivity)
  exact (pow_eq_one_iff_of_nonneg hnn two_ne_zero).1 hsq

end TauCeti.AlmostComplexStructure
