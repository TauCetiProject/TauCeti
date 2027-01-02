/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Transport of exterior algebras along a linear equivalence
-/

public section

noncomputable section

namespace ExteriorAlgebra

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The algebra equivalence of exterior algebras induced by a linear equivalence. -/
def mapEquiv (e : M ≃ₗ[R] N) : ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R N :=
  CliffordAlgebra.equivOfIsometry { e with map_app' := fun _ ↦ rfl }

theorem mapEquiv_apply (e : M ≃ₗ[R] N) (a : ExteriorAlgebra R M) :
    mapEquiv e a = map e.toLinearMap a := by
  rw [mapEquiv, CliffordAlgebra.equivOfIsometry_apply]
  rfl

@[simp]
theorem mapEquiv_ι (e : M ≃ₗ[R] N) (x : M) : mapEquiv e (ι R x) = ι R (e x) := by
  rw [mapEquiv_apply, map_apply_ι, LinearEquiv.coe_toLinearMap]

@[simp]
theorem mapEquiv_symm (e : M ≃ₗ[R] N) : (mapEquiv e).symm = mapEquiv e.symm :=
  CliffordAlgebra.equivOfIsometry_symm _

end ExteriorAlgebra
