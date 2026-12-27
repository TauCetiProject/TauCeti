/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Segments of linear forms in the coordinates of a basis

Reading linear forms in the coordinates of a basis `b` is linear, so it maps the segment between two
linear forms into the segment between their coordinates. A set of linear forms described through
coordinates, such as an open set of `ι → ℝ`, can therefore be tested along segments of linear forms.

## Main results

* `Module.Basis.apply_mem_segment_of_mem_segment_constr`: the coordinates of a linear form on the
  segment between the forms with coordinates `u` and `v` lie on the segment `[u, v]`.
-/

public section

/-- The coordinates in a basis `b` of a linear form on the segment between the linear forms with
coordinates `u` and `v` lie on the segment between `u` and `v`. -/
theorem Module.Basis.apply_mem_segment_of_mem_segment_constr {𝕜 ι V : Type*} [CommSemiring 𝕜]
    [PartialOrder 𝕜] [AddCommMonoid V] [Module 𝕜 V] (b : Module.Basis ι 𝕜 V) {u v : ι → 𝕜}
    {c : V →ₗ[𝕜] 𝕜} (hc : c ∈ segment 𝕜 (b.constr 𝕜 u) (b.constr 𝕜 v)) :
    (fun i ↦ c (b i)) ∈ segment 𝕜 u v := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hc
  exact ⟨s, t, hs, ht, hst, funext fun i ↦ by simp⟩
