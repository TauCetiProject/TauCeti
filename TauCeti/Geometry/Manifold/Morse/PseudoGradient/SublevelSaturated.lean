/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
public import TauCeti.Topology.Connected.SublevelSaturated

/-!
# The flow of an adapted pseudo-gradient on a saturated region

Let `X` be a pseudo-gradient adapted to a function `f` on a closed manifold `M`, and let `W` be a
region of `M` saturated for the sublevels of `f` (`TauCeti.IsSublevelSaturated`). The flow of `X`
decreases `f`, so a point is joined to its forward orbit within its sublevel, and the flow preserves
`W` at nonnegative times. If moreover no critical point of `f` lies on the frontier of `W`, as for
a strict sublevel `{f < a}` at a regular value `a`, the flow moves the closure of `W` into `W` at
every positive time.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `joinedIn_flow`: a point is joined to its forward orbit within its sublevel.
* `flow_mem_of_mem`: the flow preserves a saturated region at nonnegative times.
* `flow_mem_of_mem_closure`: the flow moves the closure of a saturated region into it at positive
  times, when no critical point lies on its frontier.
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {W : Set M}

/-- A point is joined to the points of its forward orbit within its sublevel. -/
theorem joinedIn_flow (hX : IsAdaptedPseudoGradient f X) (x : M) {t : ℝ} (ht : 0 ≤ t) :
    JoinedIn {y | f y ≤ f x} x (hX.flow t x) := by
  refine JoinedIn.ofLine (f := fun s ↦ hX.flow (s * t) x) ?_ ?_ ?_ ?_
  · exact (hX.flow.continuous (continuous_id.mul continuous_const) continuous_const).continuousOn
  · simp
  · simp
  · rintro _ ⟨s, hs, rfl⟩
    simpa using hX.antitone_flow x (mul_nonneg hs.1 ht)

/-- The flow of an adapted pseudo-gradient preserves a region saturated for the sublevels, at
nonnegative times. -/
theorem flow_mem_of_mem (hX : IsAdaptedPseudoGradient f X) (hW : IsSublevelSaturated f W) {x : M}
    (hx : x ∈ W) {t : ℝ} (ht : 0 ≤ t) : hX.flow t x ∈ W :=
  hW.mem_of_joinedIn hx (hX.joinedIn_flow x ht)

/-- **The flow moves the closure of a region into the region.** Let `W` be saturated for the
sublevels of `f`, with no critical point of `f` on its frontier, such as a strict sublevel
`{f < a}` at a regular value `a`. Then the flow of an adapted pseudo-gradient sends the closure of
`W` into `W` at every positive time. -/
theorem flow_mem_of_mem_closure (hX : IsAdaptedPseudoGradient f X) (hW : IsSublevelSaturated f W)
    (hfr : ∀ x ∈ frontier W, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) {x : M} (hx : x ∈ closure W) {t : ℝ}
    (ht : 0 < t) : hX.flow t x ∈ W := by
  by_cases hxW : x ∈ W
  · exact hX.flow_mem_of_mem hW hxW ht.le
  have hf := hX.mdifferentiable.continuous
  -- The orbit of `x` descends below some level `b < f x`.
  have hlt : f (hX.flow t x) < f x := by
    simpa using hX.strictAnti_flow_of_mfderiv_ne_zero
      (hfr x ⟨hx, fun h ↦ hxW (interior_subset h)⟩) ht
  obtain ⟨b, hb, hbx⟩ := exists_between hlt
  have := ChartedSpace.locallyPathConnectedSpace E M
  obtain ⟨N, ⟨hN, hNc⟩, hNb⟩ := (path_connected_basis (hX.flow t x)).mem_iff.1
    ((isOpen_lt hf continuous_const).mem_nhds hb)
  -- A point `w` of `W` close to `x` lies above `b`, and its orbit reaches a path-connected
  -- neighbourhood of `flow t x` below `b`.
  obtain ⟨w, hwW, hwN, hwb⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually
    (((hX.flow.continuous continuous_const continuous_id).continuousAt.eventually_mem hN).and
      (hf.continuousAt.eventually_const_lt hbx))).exists
  exact hW.mem_of_joinedIn hwW ((hX.joinedIn_flow w ht.le).trans
    ((hNc.joinedIn _ hwN _ (mem_of_mem_nhds hN)).mono fun z hz ↦ ((hNb hz).trans hwb).le))

end IsAdaptedPseudoGradient

end TauCeti
