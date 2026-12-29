/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# The vector part of a scalar in the exterior algebra

The degree-one projection vanishes on scalars and in particular on the unit.
-/

public section

namespace ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The degree-one projection vanishes on scalars. -/
@[simp]
lemma ιInv_algebraMap (r : R) : ιInv (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
  rw [← (map (0 : M →ₗ[R] M)).commutes r, ← AlgHom.toLinearMap_apply,
    ← LinearMap.comp_apply, ιInv_comp_map, LinearMap.comp_apply, LinearMap.zero_apply]

/-- The degree-one projection vanishes on the unit. -/
@[simp]
lemma ιInv_one : ιInv (1 : ExteriorAlgebra R M) = (0 : M) := by
  simpa only [map_one] using (ιInv_algebraMap (R := R) (M := M) 1)

end ExteriorAlgebra
