/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic

/-!
# Basic facts about representations of groups

For a representation `ρ` of a group `G`, every `ρ g` is bijective
(`Representation.apply_bijective`), so it sends only `0` to `0`
(`Representation.apply_eq_zero_iff`): `ρ g v ≠ 0` for `v ≠ 0` (`Representation.apply_ne_zero`).
-/

public section

namespace Representation

variable {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)

/-- **`ρ g` sends only `0` to `0`**, as it is bijective. -/
@[simp]
theorem apply_eq_zero_iff (g : G) {v : V} : ρ g v = 0 ↔ v = 0 :=
  map_eq_zero_iff (ρ g) (ρ.apply_bijective g).injective

/-- `ρ g v ≠ 0` for `v ≠ 0`. -/
theorem apply_ne_zero (g : G) {v : V} (hv : v ≠ 0) : ρ g v ≠ 0 :=
  (ρ.apply_eq_zero_iff g).not.mpr hv

end Representation

end
