/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Commute.Units

/-!
# Scalar units are central in the unit group of an algebra

The units of an algebra coming from units of the scalar ring commute with every unit. This is
`Algebra.commute_algebraMap_left` in the group of units, where integral powers and inverses are
available.
-/

public section

namespace Algebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The image of a scalar unit commutes with every unit of the algebra. -/
theorem commute_unitsMap_algebraMap_left (r : Rˣ) (x : Aˣ) :
    Commute (Units.map (algebraMap R A : R →* A) r) x := by
  rw [← Commute.units_val_iff, Units.coe_map, MonoidHom.coe_ofClass]
  exact commute_algebraMap_left _ _

end Algebra
