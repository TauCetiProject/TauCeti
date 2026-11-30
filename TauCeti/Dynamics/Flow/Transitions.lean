/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Dynamics.Flow.Transitive
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Bounded orbit transitions

For a transitive action on a compact pseudometric space and any positive tolerance, a
finite set of times suffices to connect neighborhoods of arbitrary pairs of points. For
the action by the iterates of a map, these times have a common natural-number bound.
-/

public section

namespace Flow

open Set

variable {τ X : Type*} [TopologicalSpace τ] [AddMonoid τ] [PseudoMetricSpace X] [CompactSpace X]

/-- A transitive flow on a compact space has a finite set of times at which one can connect
any two balls of a fixed positive radius. The acting monoid does not need an order. -/
theorem IsTopologicallyTransitive.exists_finite_orbit_transitions {g : Flow τ X}
    (hg : g.IsTopologicallyTransitive) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset τ, ∀ x z : X, ∃ t ∈ s, ∃ y,
      dist y x < ε ∧ dist (g t y) z < ε := by
  classical
  let U (a : τ × X) := Metric.ball a.2 ε ×ˢ Metric.ball (g a.1 a.2) ε
  have hopen (a : τ × X) : IsOpen (U a) := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hcover : (univ : Set (X × X)) ⊆ ⋃ a, U a := by
    rintro ⟨x, z⟩ -
    obtain ⟨t, q, ⟨y, hy, rfl⟩, hz⟩ := isTopologicallyTransitive_iff.mp hg
      Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩
      Metric.isOpen_ball ⟨z, Metric.mem_ball_self hε⟩
    exact mem_iUnion.mpr ⟨(t, y), ⟨by rwa [Metric.mem_ball, dist_comm] at hy,
      by rwa [Metric.mem_ball, dist_comm] at hz⟩⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  refine ⟨s.image Prod.fst, fun x z ↦ ?_⟩
  obtain ⟨⟨t, y⟩, ht, hx, hz⟩ := mem_iUnion₂.mp (hs (mem_univ (x, z)))
  exact ⟨t, Finset.mem_image_of_mem _ ht, y,
    by rwa [Metric.mem_ball, dist_comm] at hx, by rwa [Metric.mem_ball, dist_comm] at hz⟩

/-- In a forward-transitive continuous self-map of a compact pseudometric space,
orbit transition lengths admit a uniform bound at each positive tolerance. -/
theorem IsTopologicallyTransitive.exists_bounded_iterate_transitions {f : X → X}
    (hf : Continuous f) (h : (Flow.fromIter hf).IsTopologicallyTransitive)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x z : X, ∃ n ≤ N, ∃ y, dist y x < ε ∧ dist (f^[n] y) z < ε := by
  obtain ⟨s, hs⟩ := h.exists_finite_orbit_transitions hε
  refine ⟨s.sup id, fun x z ↦ ?_⟩
  obtain ⟨n, hn, y, hxy, hyz⟩ := hs x z
  exact ⟨n, Finset.le_sup (f := id) hn, y, hxy, by simpa only [Flow.fromIter_apply] using hyz⟩

end Flow
