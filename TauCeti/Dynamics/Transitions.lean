/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Transitive
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Compactness.Compact

/-!
# Bounded orbit transitions

For a topologically transitive monoid action on a compact pseudometric space and any positive
tolerance, a finite set of times suffices to connect neighborhoods of arbitrary pairs of points
(`MulAction.exists_finite_transitions`). Neither continuity of the action nor an order on the
monoid is needed. For the action by the iterates of a map, these times have a common
natural-number bound (`MulAction.exists_bounded_iterate_transitions`).
-/

public section

open Set Pointwise

namespace MulAction

variable (M : Type*) {X : Type*} [Monoid M] [PseudoMetricSpace X] [CompactSpace X]

/-- A topologically transitive action on a compact space has a finite set of times at which one
can connect any two balls of a fixed positive radius. -/
@[to_additive /-- A topologically transitive additive action on a compact space has a finite set
of times at which one can connect any two balls of a fixed positive radius. -/]
theorem exists_finite_transitions [MulAction M X] [IsTopologicallyTransitive M X] {ε : ℝ}
    (hε : 0 < ε) : ∃ s : Finset M, ∀ x z : X, ∃ m ∈ s, ∃ y,
      dist y x < ε ∧ dist (m • y) z < ε := by
  classical
  let U (a : M × X) := Metric.ball a.2 ε ×ˢ Metric.ball (a.1 • a.2) ε
  have hopen (a : M × X) : IsOpen (U a) := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hcover : (univ : Set (X × X)) ⊆ ⋃ a, U a := by
    rintro ⟨x, z⟩ -
    obtain ⟨m, q, ⟨y, hy, rfl⟩, hz⟩ := IsTopologicallyTransitive.exists_smul_inter (M := M)
      Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩
      Metric.isOpen_ball ⟨z, Metric.mem_ball_self hε⟩
    exact mem_iUnion.mpr ⟨(m, y), ⟨by rwa [Metric.mem_ball, dist_comm] at hy,
      by rwa [Metric.mem_ball, dist_comm] at hz⟩⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  refine ⟨s.image Prod.fst, fun x z ↦ ?_⟩
  obtain ⟨⟨m, y⟩, hm, hx, hz⟩ := mem_iUnion₂.mp (hs (mem_univ (x, z)))
  exact ⟨m, Finset.mem_image_of_mem _ hm, y,
    by rwa [Metric.mem_ball, dist_comm] at hx, by rwa [Metric.mem_ball, dist_comm] at hz⟩

/-- For a forward-transitive self-map of a compact pseudometric space, orbit transition lengths
admit a uniform bound at each positive tolerance. -/
theorem exists_bounded_iterate_transitions (f : X → X)
    [IsTopologicallyTransitive (IterateMulAct f) X] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x z : X, ∃ n ≤ N, ∃ y, dist y x < ε ∧ dist (f^[n] y) z < ε := by
  obtain ⟨s, hs⟩ := exists_finite_transitions (X := X) (IterateMulAct f) hε
  refine ⟨s.sup IterateMulAct.val, fun x z ↦ ?_⟩
  obtain ⟨⟨n⟩, hn, y, hxy, hyz⟩ := hs x z
  exact ⟨n, Finset.le_sup (f := IterateMulAct.val) hn, y, hxy, hyz⟩

end MulAction
