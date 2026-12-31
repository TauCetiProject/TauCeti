/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# The distance of a unitary from the identity

In a C⋆-ring, the distance `‖u - 1‖` of a unitary `u` from the identity behaves like a length
function on the unitary group:

* `TauCeti.norm_star_sub_one`: `‖star a - 1‖ = ‖a - 1‖`, so that `‖u⁻¹ - 1‖ = ‖u - 1‖` for a
  unitary `u`;
* `Unitary.norm_mul_sub_one_le`: `‖u * a - 1‖ ≤ ‖u - 1‖ + ‖a - 1‖`, from
  `u a - 1 = u (a - 1) + (u - 1)`;
* `Unitary.norm_mul_mul_star_sub_one`: `‖u * a * star u - 1‖ = ‖a - 1‖`, invariance under
  conjugation.

For the operators of a unitary representation these are the symmetry, the sum rule and the
conjugation invariance of Bohr sets.
-/

public section

variable {E : Type*} [NormedRing E] [StarRing E]

namespace TauCeti

/-- Taking adjoints does not change the distance from the identity. -/
theorem norm_star_sub_one [NormedStarGroup E] (a : E) : ‖star a - 1‖ = ‖a - 1‖ := by
  rw [← norm_star (a - 1), star_sub, star_one]

end TauCeti

namespace Unitary

variable [CStarRing E] {u : E}

/-- **The triangle inequality for distances from the identity.** Multiplying by a unitary `u`
moves an element at most `‖u - 1‖` further from the identity. -/
theorem norm_mul_sub_one_le (hu : u ∈ unitary E) (a : E) : ‖u * a - 1‖ ≤ ‖u - 1‖ + ‖a - 1‖ := by
  have h : u * a - 1 = u * (a - 1) + (u - 1) := by noncomm_ring
  rw [h, add_comm ‖u - 1‖, ← CStarRing.norm_mem_unitary_mul (a - 1) hu]
  exact norm_add_le _ _

/-- Conjugating by a unitary does not change the distance from the identity. -/
theorem norm_mul_mul_star_sub_one (hu : u ∈ unitary E) (a : E) :
    ‖u * a * star u - 1‖ = ‖a - 1‖ := by
  have h : u * a * star u - 1 = u * (a - 1) * star u := by
    rw [mul_sub, sub_mul, mul_one, Unitary.mul_star_self_of_mem hu]
  rw [h, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu),
    CStarRing.norm_mem_unitary_mul _ hu]

end Unitary
