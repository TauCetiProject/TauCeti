/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.TopologicalMixing
public import TauCeti.Topology.Instances.AddCircle.Flow
public import TauCeti.Examples.Dynamics.Flow.Transitive

/-!
# Checks: the flow on a periodic orbit is transitive and not mixing

The identity of a Hausdorff space with two points is not topologically mixing
(`TauCeti.Examples.FlowMixing.not_isTopologicallyMixing_id`). Hence a real flow on such a space
whose time-`t` map is the identity for some `t > 0` is not mixing
(`TauCeti.Examples.FlowMixing.not_isTopologicallyMixing_of_apply_eq_id`): a mixing flow has
mixing time-`t` maps (`Flow.IsTopologicallyMixing.isTopologicallyMixing_apply`).

For the flow on a periodic orbit of period `p > 0`, the translation flow `x ↦ x + t` on
`AddCircle p`, this gives a flow that is topologically transitive, every orbit being the whole
circle (`TauCeti.Examples.FlowTransitive.isTopologicallyTransitive_translationFlow`), and not
mixing (`TauCeti.Examples.FlowMixing.not_isTopologicallyMixing_translationFlow`), its time-`p` map
being the identity.
-/

public section

open Set Filter

namespace TauCeti.Examples.FlowMixing

/-- The identity of a Hausdorff space with two distinct points is not topologically mixing:
disjoint nonempty open sets never meet under its iterates. -/
theorem not_isTopologicallyMixing_id {X : Type*} [TopologicalSpace X] [T2Space X]
    [Nontrivial X] : ¬ IsTopologicallyMixing (id : X → X) := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  obtain ⟨n, hn⟩ := (TauCeti.isTopologicallyMixing_iff.1 h hU ⟨x, hxU⟩ hV ⟨y, hyV⟩).exists
  rw [Function.iterate_id, image_id] at hn
  exact hUV.inter_eq ▸ hn |>.ne_empty rfl

/-- A real flow on a Hausdorff space with two distinct points whose time-`t` map is the identity
for some `t > 0` is not topologically mixing. -/
theorem not_isTopologicallyMixing_of_apply_eq_id {X : Type*} [TopologicalSpace X] [T2Space X]
    [Nontrivial X] {ϕ : Flow ℝ X} {t : ℝ} (ht : 0 < t) (hϕ : ϕ t = id) :
    ¬ ϕ.IsTopologicallyMixing := fun h ↦
  not_isTopologicallyMixing_id (hϕ ▸ h.isTopologicallyMixing_apply ht)

/-- **Check: the flow on a periodic orbit is not mixing.** For `p > 0`, the translation flow on
`AddCircle p` is not topologically mixing: its time-`p` map is the identity. -/
theorem not_isTopologicallyMixing_translationFlow (p : ℝ) [Fact (0 < p)] :
    ¬ (AddCircle.translationFlow p).IsTopologicallyMixing :=
  not_isTopologicallyMixing_of_apply_eq_id (Fact.out : 0 < p)
    ((AddCircle.translationFlow_eq_id_iff p).2 (AddSubgroup.mem_zmultiples p))

end TauCeti.Examples.FlowMixing
