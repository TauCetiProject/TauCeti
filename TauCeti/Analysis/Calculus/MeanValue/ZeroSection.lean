/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# First-order remainders along the zero section of a family of maps

Let `G : S × V → W` be a family of maps between real normed spaces, parametrized by a
topological space `S`, and let `D (x, v)` be the derivative of `v ↦ G (x, v)` at `v`, for `(x, v)`
near the zero section `S × {0}`. If `D` is continuous at the points of the zero section, the
first-order remainder

`‖G (x, v) - G (x, 0) - D (x, 0) v‖ ≤ ε ‖v‖`

holds for every `ε > 0` on a neighbourhood of the zero section
(`TauCeti.eventually_nhdsSet_norm_sub_sub_le_of_hasFDerivAt`). Near a point `(x₀, 0)` the fibre
derivatives stay within `ε / 2` of `D (x₀, 0)`, so `v ↦ G (x, v) - D (x, 0) v` has derivative of
norm at most `ε` on a ball of fixed radius for all `x` near `x₀`, and the mean value inequality
applies on that ball. No compactness of `S` is needed: the conclusion is a statement about the
neighbourhood filter of the zero section, which is the supremum of the neighbourhood filters of
its points.

This is the estimate that compares a function `g` defined near a submanifold with the fibre
coordinate of a tube around it: if the derivative of `g` along the fibres of the tube is the
identity on the zero section, then `g` is the fibre coordinate up to an error small compared with
the distance to the zero section.
-/

public section

open Filter Set Topology Metric

namespace TauCeti

variable {S V W : Type*} [TopologicalSpace S] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The first-order remainder along the zero section.** Let `v ↦ G (x, v)` have derivative
`D (x, v)` at `v` for `(x, v)` near the zero section, with `D` continuous at the points of the zero
section. Then for every `ε > 0`, near the zero section,
`‖G (x, v) - G (x, 0) - D (x, 0) v‖ ≤ ε ‖v‖`. -/
theorem eventually_nhdsSet_norm_sub_sub_le_of_hasFDerivAt {G : S × V → W}
    {D : S × V → V →L[ℝ] W}
    (hG : ∀ᶠ q in 𝓝ˢ {q : S × V | q.2 = 0}, HasFDerivAt (fun v ↦ G (q.1, v)) (D q) q.2)
    (hD : ∀ x, ContinuousAt D (x, 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝ˢ {q : S × V | q.2 = 0}, ‖G q - G (q.1, 0) - D (q.1, 0) q.2‖ ≤ ε * ‖q.2‖ := by
  rw [eventually_nhdsSet_iff_forall] at hG ⊢
  rintro ⟨x₀, v₀⟩ (rfl : v₀ = 0)
  -- Near `(x₀, 0)`, `G` is differentiable along the fibres with derivative within `ε / 2` of
  -- `D (x₀, 0)`; such a neighbourhood contains a product of a neighbourhood of `x₀` and a ball.
  have hP := (hG (x₀, 0) rfl).and
    ((hD x₀).eventually (closedBall_mem_nhds (D (x₀, 0)) (half_pos hε)))
  obtain ⟨u, hu, w, hw, huw⟩ := mem_nhds_prod_iff.1 hP
  obtain ⟨δ, hδ, hδw⟩ := Metric.mem_nhds_iff.1 hw
  filter_upwards [prod_mem_nhds hu (ball_mem_nhds (0 : V) hδ)] with ⟨x, v⟩ ⟨hx, hv⟩
  have hP' : ∀ y ∈ ball (0 : V) δ, HasFDerivAt (fun v ↦ G (x, v)) (D (x, y)) y ∧
      dist (D (x, y)) (D (x₀, 0)) ≤ ε / 2 := fun y hy ↦
    huw (show (x, y) ∈ u ×ˢ w from ⟨hx, hδw hy⟩)
  have h₀ := (hP' 0 (mem_ball_self hδ)).2
  -- On the ball, the fibre derivatives are within `ε` of `D (x, 0)`.
  have := (convex_ball (0 : V) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := D (x, 0)) (C := ε)
    (fun y hy ↦ (hP' y hy).1.hasFDerivWithinAt) (fun y hy ↦ by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right (D (x, y)) (D (x, 0)) (D (x₀, 0)), (hP' y hy).2])
    (mem_ball_self hδ) hv
  simpa only [sub_zero] using this

end TauCeti
