/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Dynamics.TopologicalMixing
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Orbit transitions for mixing maps

On a compact pseudometric space, topological mixing gives a uniform time threshold
at each scale. After that threshold, one can connect the neighborhoods of any two
points in any prescribed number of iterates.
-/

public section

namespace TauCeti

open Filter Function Set

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- Each sufficiently long orbit length connects any two balls of a prescribed positive radius
for a topologically mixing map on a compact space. -/
theorem IsTopologicallyMixing.eventually_orbit_transitions {f : X → X}
    (hf : IsTopologicallyMixing f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x z : X, ∃ y, dist y x < ε ∧ dist (f^[n] y) z < ε := by
  let B (x : X) := Metric.ball x (ε / 2)
  have hne (x : X) : (B x).Nonempty := ⟨x, Metric.mem_ball_self (half_pos hε)⟩
  have hcover : (univ : Set X) ⊆ ⋃ x, B x :=
    fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hε)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover B
    (fun _ ↦ Metric.isOpen_ball) hcover
  have hlarge : ∀ᶠ n : ℕ in atTop, ∀ x ∈ s, ∀ z ∈ s,
      (f^[n] '' B x ∩ B z).Nonempty :=
    (s.eventually_all).mpr fun x _ ↦ (s.eventually_all).mpr fun z _ ↦
      isTopologicallyMixing_iff.mp hf Metric.isOpen_ball (hne x) Metric.isOpen_ball (hne z)
  filter_upwards [hlarge] with n hn
  intro x z
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp (hs (mem_univ z))
  obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hn a ha b hb
  have htri (p q r : X) (hp : p ∈ B q) (hr : r ∈ B q) : dist p r < ε := by
    calc
      _ ≤ dist p q + dist q r := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp hp)
        (by simpa only [dist_comm] using Metric.mem_ball.mp hr)
      _ = ε := add_halves ε
  exact ⟨y, htri y a x hy hxa, htri (f^[n] y) b z hy' hzb⟩

end TauCeti
