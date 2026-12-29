/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import Mathlib.GroupTheory.GroupAction.Blocks

/-!
# Subgroup orbits under the normalizer

The normalizer of a subgroup permutes its orbits. This follows from the orbit
formula for normal subgroups applied inside the normalizer.

For a subgroup `N` of `G`, whether `g ∈ G` maps a point `y` into its own `N`-orbit depends only on
the coset `N g` (`MulAction.inv_mul_smul_mem_orbit_iff`). If `g` normalizes `N`, this condition is
equivalent to `g` preserving the `N`-orbit of `y`, and so it depends only on that orbit
(`MulAction.smul_smul_mem_orbit_iff`).
-/

public section

open scoped Pointwise in
/-- An element of the normalizer sends each subgroup orbit onto the orbit of the
translated point. -/
theorem Subgroup.image_smul_orbit_of_mem_normalizer {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) {g : G} (hg : g ∈ Subgroup.normalizer (H : Set G)) (x : X) :
    (g • ·) '' MulAction.orbit H x = MulAction.orbit H (g • x) := by
  rw [Set.image_smul]
  have h := MulAction.smul_orbit_eq_orbit_smul
    (H.subgroupOf (Subgroup.normalizer (H : Set G))) x ⟨g, hg⟩
  rw [MulAction.orbit_subgroupOf, MulAction.orbit_subgroupOf, inf_eq_left.mpr H.le_normalizer] at h
  simpa only [Subgroup.smul_def] using h

namespace MulAction

/-- If `g ∈ G` normalizes the subgroup `N`, the set of points whose `N`-orbit is preserved by `g` is
invariant under `N`. -/
theorem smul_smul_mem_orbit_iff {G X : Type*} [Group G] [MulAction G X] {N : Subgroup G}
    {g : G} (hg : g ∈ Subgroup.normalizer (N : Set G)) (n : N) (y : X) :
    g • n • y ∈ orbit N (n • y) ↔ g • y ∈ orbit N y := by
  rw [← orbit_eq_iff, ← N.image_smul_orbit_of_mem_normalizer hg, orbit_smul,
    N.image_smul_orbit_of_mem_normalizer hg, orbit_eq_iff]

/-- Whether `g ∈ G` moves `y` within its `N`-orbit, that is `g • y ∈ N • y`, depends only on the
coset `N g`. -/
theorem inv_mul_smul_mem_orbit_iff {G X : Type*} [Group G] [MulAction G X] {N : Subgroup G}
    (n : N) (g : G) (y : X) : ((n : G)⁻¹ * g) • y ∈ orbit N y ↔ g • y ∈ orbit N y := by
  rw [mul_smul, ← Subgroup.coe_inv, ← Subgroup.smul_def, ← orbit_eq_iff, orbit_smul, orbit_eq_iff]

end MulAction
