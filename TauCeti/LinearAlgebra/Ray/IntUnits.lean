/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Ray
import Mathlib.Algebra.Ring.Int.Units

/-!
# The antipodal action of `ℤˣ` on rays

Over an ordered ring `R`, the group `ℤˣ = {1, -1}` acts on the rays `Module.Ray R M` through its
action on `M`. The element `-1` acts by the antipodal map `x ↦ -x`, so the orbits are the pairs of
opposite rays. The statements are those of `TauCeti.Sphere.neg_one_smul` and
`TauCeti.Sphere.mem_orbit_intUnits_iff` for the sphere of a real normed space.

## Main results

* `Module.Ray.neg_one_intUnits_smul`: `-1` acts by the antipodal map.
* `Module.Ray.mem_orbit_intUnits_iff`: the orbits are the antipodal pairs `{x, -x}`.
-/

public section

namespace Module.Ray

variable {R M : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M]

/-- The antipodal map is the action of `-1 : ℤˣ`. -/
@[simp]
theorem neg_one_intUnits_smul (x : Module.Ray R M) : (-1 : ℤˣ) • x = -x := by
  induction x using Module.Ray.ind with | h v hv => simp [Units.smul_def]

/-- The orbit of a ray under the integer units is the ray and its opposite. -/
theorem mem_orbit_intUnits_iff {x y : Module.Ray R M} :
    x ∈ MulAction.orbit ℤˣ y ↔ x = y ∨ x = -y := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨u, rfl⟩
    obtain rfl | rfl := Int.units_eq_one_or u <;> simp
  · rintro (rfl | rfl)
    exacts [⟨1, one_smul _ _⟩, ⟨-1, neg_one_intUnits_smul _⟩]

end Module.Ray
