/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Transitive
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Bounded orbit transitions

For a topologically transitive monoid action on a compact uniform space and any entourage `U`,
a finite set of times suffices to connect the `U`-neighborhoods of arbitrary pairs of points
(`MulAction.exists_finite_transitions`). Neither continuity of the action nor an order on the
monoid is needed. For the action by the iterates of a map, these times have a common
natural-number bound (`MulAction.exists_bounded_iterate_transitions`). The `_of_metric` forms
state both results for balls of a positive radius in a compact pseudometric space.
-/

public section

open Set Pointwise Uniformity

namespace MulAction

section UniformSpace

variable (M : Type*) {X : Type*} [Monoid M] [UniformSpace X] [CompactSpace X]

/-- A topologically transitive action on a compact uniform space has a finite set of times at
which one can connect the `U`-neighborhoods of any two points, for each entourage `U`. -/
@[to_additive /-- A topologically transitive additive action on a compact uniform space has a
finite set of times at which one can connect the `U`-neighborhoods of any two points, for each
entourage `U`. -/]
theorem exists_finite_transitions [MulAction M X] [IsTopologicallyTransitive M X]
    {U : SetRel X X} (hU : U ∈ 𝓤 X) :
    ∃ s : Finset M, ∀ x z : X, ∃ m ∈ s, ∃ y, (y, x) ∈ U ∧ (m • y, z) ∈ U := by
  classical
  obtain ⟨V, ⟨hV, hVo, hVs⟩, hVU⟩ := uniformity_hasBasis_open_symmetric.mem_iff.mp hU
  let W (a : M × X) := V.ball a.2 ×ˢ V.ball (a.1 • a.2)
  have hopen (a : M × X) : IsOpen (W a) :=
    (UniformSpace.isOpen_ball _ hVo).prod (UniformSpace.isOpen_ball _ hVo)
  have hcover : (univ : Set (X × X)) ⊆ ⋃ a, W a := by
    rintro ⟨x, z⟩ -
    obtain ⟨m, q, ⟨y, hy, rfl⟩, hz⟩ := IsTopologicallyTransitive.exists_smul_inter (M := M)
      (UniformSpace.isOpen_ball x hVo) ⟨x, refl_mem_uniformity hV⟩
      (UniformSpace.isOpen_ball z hVo) ⟨z, refl_mem_uniformity hV⟩
    exact mem_iUnion.mpr ⟨(m, y), V.symm hy, V.symm hz⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hopen hcover
  refine ⟨s.image Prod.fst, fun x z ↦ ?_⟩
  obtain ⟨⟨m, y⟩, hm, hx, hz⟩ := mem_iUnion₂.mp (hs (mem_univ (x, z)))
  exact ⟨m, Finset.mem_image_of_mem _ hm, y, hVU (V.symm hx), hVU (V.symm hz)⟩

/-- For a forward-transitive self-map of a compact uniform space, orbit transition lengths
admit a uniform bound for each entourage. -/
theorem exists_bounded_iterate_transitions (f : X → X)
    [IsTopologicallyTransitive (IterateMulAct f) X] {U : SetRel X X} (hU : U ∈ 𝓤 X) :
    ∃ N : ℕ, ∀ x z : X, ∃ n ≤ N, ∃ y, (y, x) ∈ U ∧ (f^[n] y, z) ∈ U := by
  obtain ⟨s, hs⟩ := exists_finite_transitions (IterateMulAct f) hU
  refine ⟨s.sup IterateMulAct.val, fun x z ↦ ?_⟩
  obtain ⟨⟨n⟩, hn, y, hxy, hyz⟩ := hs x z
  exact ⟨n, Finset.le_sup (f := IterateMulAct.val) hn, y, hxy,
    IterateMulAct.mk_smul (f := f) n y ▸ hyz⟩

end UniformSpace

section PseudoMetricSpace

variable (M : Type*) {X : Type*} [Monoid M] [PseudoMetricSpace X] [CompactSpace X]

/-- A topologically transitive action on a compact pseudometric space has a finite set of times
at which one can connect any two balls of a fixed positive radius. -/
@[to_additive /-- A topologically transitive additive action on a compact pseudometric space has
a finite set of times at which one can connect any two balls of a fixed positive radius. -/]
theorem exists_finite_transitions_of_metric [MulAction M X] [IsTopologicallyTransitive M X]
    {ε : ℝ} (hε : 0 < ε) : ∃ s : Finset M, ∀ x z : X, ∃ m ∈ s, ∃ y,
      dist y x < ε ∧ dist (m • y) z < ε :=
  exists_finite_transitions M (Metric.dist_mem_uniformity hε)

/-- For a forward-transitive self-map of a compact pseudometric space, orbit transition lengths
admit a uniform bound at each positive tolerance. -/
theorem exists_bounded_iterate_transitions_of_metric (f : X → X)
    [IsTopologicallyTransitive (IterateMulAct f) X] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x z : X, ∃ n ≤ N, ∃ y, dist y x < ε ∧ dist (f^[n] y) z < ε :=
  exists_bounded_iterate_transitions f (Metric.dist_mem_uniformity hε)

end PseudoMetricSpace

end MulAction
