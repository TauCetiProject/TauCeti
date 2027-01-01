/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Neighborhoods of parallel sections

A ball in one section of a set contributes to another section of its open neighborhood.
The Pythagorean radius bound keeps the exact scale in dimension reduction by sections.
-/

public section

open Metric

/-- Enlarging the section of `s` over `w` by `b` in the orthogonal direction gives a subset
of the section of the `r`-neighborhood over `v`, provided the displacement is in `F` and
the two distances combine in quadrature to at most `r`. -/
theorem Submodule.thickening_preimage_add_subset {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (F : Submodule 𝕜 E)
    {v w : E} (hvw : v - w ∈ F) {b r : ℝ} (hr : Real.sqrt (dist v w ^ 2 + b ^ 2) ≤ r)
    (s : Set E) :
    thickening b {y : Fᗮ | w + (y : E) ∈ s} ⊆ {y : Fᗮ | v + (y : E) ∈ thickening r s} := by
  intro y hy
  obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.mp hy
  refine mem_thickening_iff.mpr ⟨w + (z : E), hz, lt_of_lt_of_le ?_ hr⟩
  rw [Subtype.dist_eq] at hyz
  apply Real.lt_sqrt_of_sq_lt
  have ho := F.inner_right_of_mem_orthogonal hvw (Fᗮ.sub_mem y.property z.property)
  rw [dist_eq_norm, add_sub_add_comm, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho]
  simp only [← sq, ← dist_eq_norm]
  exact add_lt_add_right (pow_lt_pow_left₀ hyz dist_nonneg two_ne_zero) _
