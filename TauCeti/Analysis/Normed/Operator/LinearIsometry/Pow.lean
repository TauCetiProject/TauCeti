/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Powers of a linear isometry

The powers of a linear isometry `U` of `E` are compatible with the coercions to linear and
continuous linear endomorphisms of `E` (`LinearIsometry.toLinearMap_pow`,
`LinearIsometry.toContinuousLinearMap_pow`).
-/

public section

namespace LinearIsometry

variable {R E : Type*} [Semiring R] [SeminormedAddCommGroup E] [Module R E]

/-- The linear endomorphism underlying a power of a linear isometry is the power of the linear
endomorphism underlying it. -/
@[simp]
theorem toLinearMap_pow (U : E →ₗᵢ[R] E) (n : ℕ) : (U ^ n).toLinearMap = U.toLinearMap ^ n :=
  LinearMap.ext fun x ↦ by simp [coe_pow, FunLike.coe_pow_eq_iterate]

/-- The continuous linear endomorphism underlying a power of a linear isometry is the power of the
continuous linear endomorphism underlying it. -/
@[simp]
theorem toContinuousLinearMap_pow (U : E →ₗᵢ[R] E) (n : ℕ) :
    (U ^ n).toContinuousLinearMap = U.toContinuousLinearMap ^ n :=
  ContinuousLinearMap.coe_injective <| by
    simp [ContinuousLinearMap.toLinearMap_pow]

end LinearIsometry
