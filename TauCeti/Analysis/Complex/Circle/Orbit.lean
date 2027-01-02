/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Circle orbits

For any action of the complex numbers, equality up to phase is the equivalence
relation `MulAction.orbitRel Circle`. This includes the orbit of the zero vector
in a complex vector space.
-/

public section

namespace Circle

variable {V : Type*} [MulAction ℂ V]

/-- The circle orbit relation is equality up to a complex scalar of norm one. -/
theorem orbitRel_iff {x y : V} :
    MulAction.orbitRel Circle V x y ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ x = c • y := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, c.norm_coe, c.smul_def y⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, mem_sphere_zero_iff_norm.mpr hc⟩, Circle.smul_def _ _⟩

end Circle
