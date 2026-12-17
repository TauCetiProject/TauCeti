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
-/

public section

open scoped Pointwise in
/-- An element of the normalizer sends each subgroup orbit onto the orbit of the
translated point. Apply the normal-subgroup orbit formula inside the normalizer. -/
theorem Subgroup.image_smul_orbit_of_mem_normalizer {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) {g : G} (hg : g ∈ Subgroup.normalizer (H : Set G)) (x : X) :
    (g • ·) '' MulAction.orbit H x = MulAction.orbit H (g • x) := by
  rw [Set.image_smul]
  have h := MulAction.smul_orbit_eq_orbit_smul
    (H.subgroupOf (Subgroup.normalizer (H : Set G))) x ⟨g, hg⟩
  rw [MulAction.orbit_subgroupOf, MulAction.orbit_subgroupOf, inf_eq_left.mpr H.le_normalizer] at h
  simpa only [Subgroup.smul_def] using h
