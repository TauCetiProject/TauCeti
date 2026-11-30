/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
public import TauCeti.Dynamics.TopologicalMixing
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Orbit transitions for mixing maps

For a topologically mixing map of a pseudometric space, any two totally bounded sets, in
particular any two compact sets, admit a uniform time threshold at each scale. After that
threshold, one can connect the neighborhoods of any point of the first set to those of any point
of the second in any prescribed number of iterates. On a compact space this applies to all pairs
of points.
-/

public section

namespace TauCeti

open Filter Function Set

variable {X : Type*} [PseudoMetricSpace X]

/-- Each sufficiently long orbit length connects the balls of a prescribed positive radius around
any point of a totally bounded set `K` to those around any point of a totally bounded set `L`, for
a topologically mixing map. -/
theorem IsTopologicallyMixing.eventually_orbit_transitions_of_totallyBounded {f : X → X}
    (hf : IsTopologicallyMixing f) {K L : Set X} (hK : TotallyBounded K) (hL : TotallyBounded L)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, ∀ z ∈ L, ∃ y, dist y x < ε ∧ dist (f^[n] y) z < ε := by
  let B (x : X) := Metric.ball x (ε / 2)
  have hne (x : X) : (B x).Nonempty := ⟨x, Metric.mem_ball_self (half_pos hε)⟩
  obtain ⟨s, hs, hKs⟩ := Metric.totallyBounded_iff.mp hK (ε / 2) (half_pos hε)
  obtain ⟨t, ht, hLt⟩ := Metric.totallyBounded_iff.mp hL (ε / 2) (half_pos hε)
  have hlarge : ∀ᶠ n : ℕ in atTop, ∀ a ∈ s, ∀ b ∈ t,
      (f^[n] '' B a ∩ B b).Nonempty :=
    (hs.eventually_all).mpr fun a _ ↦ (ht.eventually_all).mpr fun b _ ↦
      isTopologicallyMixing_iff.mp hf Metric.isOpen_ball (hne a) Metric.isOpen_ball (hne b)
  filter_upwards [hlarge] with n hn
  intro x hx z hz
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hKs hx)
  obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp (hLt hz)
  obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hn a ha b hb
  have htri (p q r : X) (hp : p ∈ B q) (hr : r ∈ B q) : dist p r < ε := by
    calc
      _ ≤ dist p q + dist q r := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp hp)
        (by simpa only [dist_comm] using Metric.mem_ball.mp hr)
      _ = ε := add_halves ε
  exact ⟨y, htri y a x hy hxa, htri (f^[n] y) b z hy' hzb⟩

/-- Each sufficiently long orbit length connects any two balls of a prescribed positive radius
for a topologically mixing map on a compact space. -/
theorem IsTopologicallyMixing.eventually_orbit_transitions [CompactSpace X] {f : X → X}
    (hf : IsTopologicallyMixing f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x z : X, ∃ y, dist y x < ε ∧ dist (f^[n] y) z < ε :=
  (hf.eventually_orbit_transitions_of_totallyBounded isCompact_univ.totallyBounded
    isCompact_univ.totallyBounded hε).mono fun _ hn x z ↦ hn x (mem_univ x) z (mem_univ z)

end TauCeti
