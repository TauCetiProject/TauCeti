/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Ultrametric
public import TauCeti.Examples.Combinatorics.Tree.Plane.WeakConvergence

/-!
# Examples: the local ultrametric on plane trees

* A root with one leaf and a root with two leaves have the same truncation at height `0` only: their
  distance is `1`.
* If the two trees are attached to a new root, their truncations agree up to height `1`: the
  distance is `1 / 2`.
* The path with `n + 1` vertices is at distance `(1 / 2) ^ n` from the ray.
-/

public section

open TauCeti TauCeti.LocallyFiniteTree PlaneTree

namespace TauCeti.Examples.LocalConvergence

attribute [local instance] LocallyFiniteTree.metricSpace

example : dist (node () [leaf ()]).toLocallyFinite (node () [leaf (), leaf ()]).toLocallyFinite =
    1 := by
  rw [← pow_zero (1 / 2), dist_eq_pow_iff]
  simp

example : dist (node () [node () [leaf ()]]).toLocallyFinite
    (node () [node () [leaf (), leaf ()]]).toLocallyFinite = 1 / 2 := by
  rw [← pow_one (1 / 2), dist_eq_pow_iff]
  simp

-- Mathlib's lemmas on ultrametric spaces apply.
example (T S U : LocallyFiniteTree) : dist T U ≤ max (dist T S) (dist S U) :=
  dist_triangle_max T S U

example (n : ℕ) : dist (path n).toLocallyFinite (regular 1) = (1 / 2) ^ n := by
  refine dist_eq_pow_iff.2 ⟨truncate_path le_rfl, fun h ↦ ?_⟩
  -- the truncation of the ray at height `n + 1` has a vertex at depth `n + 1`
  rw [path_eq_truncate, truncate_toLocallyFinite_truncate, min_eq_right n.le_succ] at h
  have := congrArg (·.generationSize (n + 1)) h
  simp [generationSize_truncate, regular_eq] at this

end TauCeti.Examples.LocalConvergence
