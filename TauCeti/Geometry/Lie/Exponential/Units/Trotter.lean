/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
import TauCeti.Geometry.Lie.Exponential.Trotter

/-!
# The Trotter formula in the unit group

Alternate two exponential steps of size `1 / n`. The product of `n` such pairs tends
to the exponential of the sum.
-/

public section

open Filter Topology
open scoped Manifold ContDiff

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace TauCeti

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

/-- The `n`-th power of `expUnit (x/n) * expUnit (y/n)` tends to `expUnit (x + y)`. -/
theorem tendsto_expUnit_smul_mul_expUnit_smul_pow (x y : A) :
    Tendsto (fun n : ℕ ↦ (TauCeti.expUnit ((1 / (n : ℝ)) • x) *
      TauCeti.expUnit ((1 / (n : ℝ)) • y)) ^ n) atTop (𝓝 (TauCeti.expUnit (x + y))) := by
  have := FiniteDimensional.completeSpace ℝ A
  have h := tendsto_lieExp_smul_mul_lieExp_smul_pow (I := 𝓘(ℝ, A)) (G := Aˣ)
    (unitsLieAlgebraEquiv.symm x) (unitsLieAlgebraEquiv.symm y) 1
  simpa only [lieExp_eq_expUnit, map_add, map_smul, LinearEquiv.apply_symm_apply, one_smul] using h

end TauCeti
