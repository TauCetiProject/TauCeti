/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.ComponentSize

/-!
# The vertices in large components, and when there is only one large component

Fix a threshold `k` and call a component of a finite graph `G` large when it has at least `k`
vertices. Let `Z` be the number of vertices in large components, `#{w | k ≤ G.componentSize w}`.
Each large component has at most `Z` vertices, and two different ones have at most `Z` vertices
together. So `Z` is the size of the large component when there is exactly one, and there is exactly
one as soon as every large component contains more than half of the `Z` vertices.

This turns a count of the vertices in large components, which is accessible to moment methods, into
the size of the largest component of a random graph.

## Main results

* `SimpleGraph.componentSize_le_card_le_componentSize`,
  `SimpleGraph.componentSize_add_componentSize_le_card_le_componentSize`: one large component, or
  two different ones, have at most `Z` vertices.
* `SimpleGraph.card_le_componentSize_eq_componentSize`: if there is exactly one large component,
  then it has `Z` vertices.
* `SimpleGraph.exists_forall_le_componentSize_iff_reachable_iff`: there is exactly one large
  component if and only if there is a large component and each one has more than `Z / 2` vertices.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Lemma 4.14.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {v w : V}

/-- If the component of `v` is the only one with at least `k` vertices, then it is a largest
component. -/
theorem componentSize_le_of_forall_le_componentSize_iff_reachable
    (h : ∀ w, k ≤ G.componentSize w ↔ G.Reachable v w) (w : V) :
    G.componentSize w ≤ G.componentSize v := by
  rcases le_or_gt k (G.componentSize w) with hw | hw
  · exact ((h w).1 hw).componentSize_eq.ge
  · exact hw.le.trans ((h v).2 .rfl)

variable [Fintype V]

/-- A component with at least `k` vertices has at most as many vertices as there are vertices in
components with at least `k` vertices. -/
theorem componentSize_le_card_le_componentSize (hv : k ≤ G.componentSize v) :
    G.componentSize v ≤ #{u | k ≤ G.componentSize u} :=
  componentSize_le_card (by simpa using hv) fun x hx y hxy ↦ by
    simpa [← hxy.reachable.componentSize_eq] using hx

/-- Two different components with at least `k` vertices each have together at most as many vertices
as there are vertices in components with at least `k` vertices. -/
theorem componentSize_add_componentSize_le_card_le_componentSize (hvw : ¬ G.Reachable v w)
    (hv : k ≤ G.componentSize v) (hw : k ≤ G.componentSize w) :
    G.componentSize v + G.componentSize w ≤ #{u | k ≤ G.componentSize u} := by
  have hdisj : Disjoint {y | G.Reachable v y} {y | G.Reachable w y} :=
    Set.disjoint_left.2 fun y h₁ h₂ ↦ hvw (h₁.trans h₂.symm)
  rw [componentSize_eq_ncard, componentSize_eq_ncard, ← Set.ncard_union_eq hdisj,
    ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_
  rintro y (hy | hy)
  · simpa [← Reachable.componentSize_eq hy] using hv
  · simpa [← Reachable.componentSize_eq hy] using hw

/-- If the component of `v` is the only one with at least `k` vertices, then its size is the number
of vertices in components with at least `k` vertices. -/
theorem card_le_componentSize_eq_componentSize
    (h : ∀ w, k ≤ G.componentSize w ↔ G.Reachable v w) :
    #{u | k ≤ G.componentSize u} = G.componentSize v := by
  rw [componentSize_eq_ncard, ← Set.ncard_coe_finset]
  simp [h]

/-- **Exactly one large component.** Exactly one component of `G` has at least `k` vertices if and
only if there is such a component and each of them has more than half of the vertices that lie in
such components. -/
theorem exists_forall_le_componentSize_iff_reachable_iff :
    (∃ v, ∀ w, k ≤ G.componentSize w ↔ G.Reachable v w) ↔
      (∃ v, k ≤ G.componentSize v) ∧
        ∀ v, k ≤ G.componentSize v → #{u | k ≤ G.componentSize u} < 2 * G.componentSize v := by
  refine ⟨fun ⟨v, h⟩ ↦ ⟨⟨v, (h v).2 .rfl⟩, fun w hw ↦ ?_⟩, fun ⟨⟨v, hv⟩, h⟩ ↦ ⟨v, fun w ↦ ?_⟩⟩
  · rw [card_le_componentSize_eq_componentSize h, ((h w).1 hw).componentSize_eq]
    have : 0 < G.componentSize w := componentSize_pos
    omega
  · refine ⟨fun hw ↦ ?_, fun hw ↦ hw.componentSize_eq ▸ hv⟩
    by_contra hvw
    have := componentSize_add_componentSize_le_card_le_componentSize hvw hv hw
    have := h v hv
    have := h w hw
    omega

end SimpleGraph
