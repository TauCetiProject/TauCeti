/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Dynamics.Flow.Basic
import TauCeti.Topology.Order.IntermediateValue

/-!
# Orbits do not cross a level of fixed points

Let `φ` be a real flow on a topological space `X` and `g : X → ℝ` a continuous function, and
suppose that every point of the level `{g = c}` is fixed by the flow. An orbit meeting this level
is then a fixed point on it, so the orbit of a point off the level never meets it
(`Flow.apply_flow_ne_of_ne`). As `t ↦ g (φ t x)` is continuous, the orbit of a point below the level
stays below it, and that of a point above stays above it (`Flow.apply_flow_lt_of_lt`,
`Flow.lt_apply_flow_of_lt`), and likewise for the closed sides (`Flow.apply_flow_le_of_le`,
`Flow.le_apply_flow_of_le`). Hence the band `{c₁ < g < c₂}` between two levels of fixed points is
invariant under the flow (`Flow.isInvariant_preimage_Ioo`).

This is how critical levels separate the trajectories of a negative gradient flow: critical points
are rest points of the flow, so a level consisting of critical points, such as a critical latitude
of a function of the height on a sphere, is a barrier which no trajectory crosses.

## Main results

* `Flow.apply_flow_ne_of_ne`: an orbit through a point off a level of fixed points avoids it.
* `Flow.apply_flow_lt_of_lt`, `Flow.lt_apply_flow_of_lt`: orbits stay on their side of such a level.
* `Flow.apply_flow_le_of_le`, `Flow.le_apply_flow_of_le`: orbits stay on their closed side of it.
* `Flow.isInvariant_preimage_Ioo`: the band between two such levels is invariant.
-/

public section

open Set

namespace Flow

variable {X : Type*} [TopologicalSpace X] {φ : _root_.Flow ℝ X} {g : X → ℝ} {c c₁ c₂ : ℝ}
  {x : X}

/-- **An orbit does not meet a level of fixed points it does not start on.** If every point of the
level `{g = c}` is fixed by the flow, the orbit of a point off that level never meets it. -/
theorem apply_flow_ne_of_ne (hfix : ∀ y, g y = c → ∀ t, φ t y = y) (hx : g x ≠ c) (t : ℝ) :
    g (φ t x) ≠ c := fun h ↦ hx <| by
  have hback := hfix _ h (-t)
  rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply] at hback
  rwa [hback]

/-- **Orbits stay below a level of fixed points.** If every point of the level `{g = c}` of a
continuous function `g` is fixed by the flow, the orbit of a point with `g x < c` stays in
`{g < c}`. -/
theorem apply_flow_lt_of_lt (hg : Continuous g) (hfix : ∀ y, g y = c → ∀ t, φ t y = y)
    (hx : g x < c) (t : ℝ) : g (φ t x) < c :=
  isPreconnected_univ.forall_lt_of_lt (hg.comp (φ.continuous_eval_const x)).continuousOn
    continuousOn_const
    (.inr fun s _ ↦ apply_flow_ne_of_ne hfix hx.ne s) (mem_univ 0)
    (by rwa [Function.comp_apply, φ.map_zero_apply]) t (mem_univ t)

/-- **Orbits stay above a level of fixed points.** If every point of the level `{g = c}` of a
continuous function `g` is fixed by the flow, the orbit of a point with `c < g x` stays in
`{c < g}`. -/
theorem lt_apply_flow_of_lt (hg : Continuous g) (hfix : ∀ y, g y = c → ∀ t, φ t y = y)
    (hx : c < g x) (t : ℝ) : c < g (φ t x) :=
  isPreconnected_univ.forall_lt_of_lt continuousOn_const
    (hg.comp (φ.continuous_eval_const x)).continuousOn
    (.inr fun s _ ↦ (apply_flow_ne_of_ne hfix hx.ne' s).symm) (mem_univ 0)
    (by rwa [Function.comp_apply, φ.map_zero_apply]) t (mem_univ t)

/-- **Orbits stay at or below a level of fixed points.** If every point of the level `{g = c}` of a
continuous function `g` is fixed by the flow, the orbit of a point with `g x ≤ c` stays in
`{g ≤ c}`. -/
theorem apply_flow_le_of_le (hg : Continuous g) (hfix : ∀ y, g y = c → ∀ t, φ t y = y)
    (hx : g x ≤ c) (t : ℝ) : g (φ t x) ≤ c := by
  rcases hx.lt_or_eq with hlt | heq
  · exact (apply_flow_lt_of_lt hg hfix hlt t).le
  · rw [hfix x heq t, heq]

/-- **Orbits stay at or above a level of fixed points.** If every point of the level `{g = c}` of a
continuous function `g` is fixed by the flow, the orbit of a point with `c ≤ g x` stays in
`{c ≤ g}`. -/
theorem le_apply_flow_of_le (hg : Continuous g) (hfix : ∀ y, g y = c → ∀ t, φ t y = y)
    (hx : c ≤ g x) (t : ℝ) : c ≤ g (φ t x) := by
  rcases hx.lt_or_eq with hlt | heq
  · exact (lt_apply_flow_of_lt hg hfix hlt t).le
  · rw [hfix x heq.symm t, heq]

/-- **A band between two levels of fixed points is invariant.** If every point of the levels
`{g = c₁}` and `{g = c₂}` of a continuous function `g` is fixed by the flow, the band
`{c₁ < g < c₂}` is invariant. -/
theorem isInvariant_preimage_Ioo (hg : Continuous g) (hfix₁ : ∀ y, g y = c₁ → ∀ t, φ t y = y)
    (hfix₂ : ∀ y, g y = c₂ → ∀ t, φ t y = y) : IsInvariant φ (g ⁻¹' Ioo c₁ c₂) :=
  fun t _ hx ↦ ⟨lt_apply_flow_of_lt hg hfix₁ hx.1 t, apply_flow_lt_of_lt hg hfix₂ hx.2 t⟩

end Flow
