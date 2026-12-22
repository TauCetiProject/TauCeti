/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CatMap
public import TauCeti.Dynamics.Homoclinic.Toral
import Mathlib.Algebra.Polynomial.Roots

/-!
# Worked example: the homoclinic group of the cat map

The cat map `TauCeti.catMap = !![2, 1; 1, 1]` has determinant `1` and eigenvalues `(3 ± √5)/2`,
none of modulus `1` (`TauCeti.norm_ne_one_of_mem_aroots_catMap`). So its homoclinic points, the
points of the two-torus whose orbits under the cat map and its inverse both converge to `0`, form a
group isomorphic to `ℤ²` (`TauCeti.exists_injective_addMonoidHom_range_eq_homoclinicSet`); in
particular there are infinitely many of them. They are the points where the stable and unstable
lines through `0` cross, the images of the stable components of the integer vectors.
-/

public section

open Function Matrix

namespace TauCeti.HomoclinicToralExamples

/-- **Check.** The homoclinic points of the cat map form a group isomorphic to `ℤ²`. -/
theorem exists_injective_addMonoidHom_range_eq_homoclinicSet_catMap :
    ∃ φ : (Fin 2 → ℤ) →+ UnitAddTorus (Fin 2), Injective φ ∧
      Set.range φ = homoclinicSet catMap :=
  exists_injective_addMonoidHom_range_eq_homoclinicSet (det_catMap ▸ isUnit_one) fun z hz ↦
    norm_ne_one_of_mem_aroots_catMap (by
      rwa [← Int.coe_castRingHom, charpoly_map, ← algebraMap_int_eq, Polynomial.aroots_map])

/-- **Check.** The cat map has infinitely many homoclinic points. -/
example : (homoclinicSet catMap).Infinite := by
  obtain ⟨φ, hφ, hrange⟩ := exists_injective_addMonoidHom_range_eq_homoclinicSet_catMap
  rw [← hrange]
  exact Set.infinite_range_of_injective hφ

end TauCeti.HomoclinicToralExamples
