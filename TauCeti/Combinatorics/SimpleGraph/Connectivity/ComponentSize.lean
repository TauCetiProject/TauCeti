/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

/-!
# The size of the connected component of a vertex

The size of the connected component of a vertex `v` of a graph `G` is `G.componentSize v`, the
number of vertices reachable from `v`, with the convention that it is `0` when the component is
infinite. It is constant on each component, and positive when the component is finite. When the
component is finite, a set of vertices reachable from `v` bounds it from below; a finite set
containing `v` and closed under adjacency bounds it from above.

On a finite vertex type, `G.maxComponentSize` is the largest component size, the number of
vertices of a largest connected component; it is `0` on the empty vertex type.

## Main definitions

* `SimpleGraph.componentSize`: the number of vertices of the connected component of a vertex.
* `SimpleGraph.maxComponentSize`: the number of vertices of a largest connected component of a
  graph on a finite vertex type.

## Main results

* `SimpleGraph.componentSize_eq_ncard`: the component size counts the vertices reachable from `v`.
* `SimpleGraph.Reachable.componentSize_eq`: vertices of the same component have the same
  component size.
* `SimpleGraph.componentSize_pos`: the size of a finite component is positive.
* `SimpleGraph.card_le_componentSize`, `SimpleGraph.componentSize_le_card`: a bound below by a set
  of reachable vertices, when the component is finite; a bound above by a finite set closed under
  adjacency.
* `SimpleGraph.lt_maxComponentSize_iff`: the largest component has more than `k` vertices exactly
  when the component of some vertex does.
* `SimpleGraph.le_maxComponentSize_iff`: for positive `k`, the largest component has at least `k`
  vertices exactly when the component of some vertex does.
* `SimpleGraph.maxComponentSize_le_card`: the largest component has at most as many vertices as
  the graph.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The number of vertices of the connected component of `v` in `G`; it is `0` when that
component is infinite. -/
noncomputable def componentSize (v : V) : ℕ :=
  Nat.card (G.connectedComponentMk v).supp

theorem componentSize_def (v : V) :
    G.componentSize v = Nat.card (G.connectedComponentMk v).supp :=
  (rfl)

/-- The component size of `v` counts the vertices reachable from `v`. -/
theorem componentSize_eq_ncard (v : V) : G.componentSize v = {w | G.Reachable v w}.ncard := by
  rw [componentSize, Nat.card_coe_set_eq]
  congr 1
  ext w
  exact ConnectedComponent.mem_supp_connectedComponentMk_iff

variable {G}

/-- Vertices of the same component have the same component size. -/
theorem Reachable.componentSize_eq {v w : V} (h : G.Reachable v w) :
    G.componentSize v = G.componentSize w := by
  rw [componentSize, componentSize, ConnectedComponent.eq.2 h]

/-- When the component of `v` is finite, it has at least one vertex. -/
@[simp]
theorem componentSize_pos {v : V} [Finite (G.connectedComponentMk v).supp] :
    0 < G.componentSize v :=
  Nat.card_pos_iff.2 ⟨⟨⟨v, ConnectedComponent.connectedComponentMk_mem⟩⟩, inferInstance⟩

/-- When the component of `v` is finite, a set of vertices reachable from `v` has at most
`G.componentSize v` elements. -/
theorem card_le_componentSize {v : V} [Finite (G.connectedComponentMk v).supp] {s : Finset V}
    (hs : ∀ w ∈ s, G.Reachable v w) : #s ≤ G.componentSize v := by
  rw [componentSize, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun w hw ↦ ConnectedComponent.mem_supp_connectedComponentMk_iff.2
    (hs w hw)) (Set.toFinite _)

/-- A finite set of vertices that contains `v` and every neighbour of each of its vertices
contains the component of `v`, so it has at least `G.componentSize v` elements. -/
theorem componentSize_le_card {v : V} {s : Finset V} (hv : v ∈ s)
    (hs : ∀ x ∈ s, ∀ y, G.Adj x y → y ∈ s) : G.componentSize v ≤ #s := by
  rw [componentSize_eq_ncard, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun w hw ↦ Reachable.imp_of_adj (p := (· ∈ s))
    (fun a b hab ha ↦ hs a ha b hab) hw hv) s.finite_toSet

/-! ### The largest component -/

section MaxComponentSize

variable [Fintype V]

variable (G) in
/-- The number of vertices of a largest connected component of a graph on a finite vertex type,
the largest component size of a vertex; it is `0` when there is no vertex. -/
noncomputable def maxComponentSize : ℕ :=
  univ.sup G.componentSize

variable (G) in
theorem maxComponentSize_def : G.maxComponentSize = univ.sup G.componentSize :=
  (rfl)

variable (G) in
/-- On the empty vertex type the largest component size is `0`. -/
@[simp]
theorem maxComponentSize_of_isEmpty [IsEmpty V] : G.maxComponentSize = 0 := by
  simp [maxComponentSize]

variable (G) in
/-- The component of every vertex has at most `G.maxComponentSize` vertices. -/
theorem componentSize_le_maxComponentSize (v : V) : G.componentSize v ≤ G.maxComponentSize :=
  le_sup (mem_univ v)

/-- The largest component has at most `k` vertices exactly when the component of every vertex
does. -/
@[simp]
theorem maxComponentSize_le_iff {k : ℕ} :
    G.maxComponentSize ≤ k ↔ ∀ v, G.componentSize v ≤ k := by
  simp [maxComponentSize]

/-- The largest component has more than `k` vertices exactly when the component of some vertex
does. -/
@[simp]
theorem lt_maxComponentSize_iff {k : ℕ} :
    k < G.maxComponentSize ↔ ∃ v, k < G.componentSize v := by
  simp [maxComponentSize, Finset.lt_sup_iff]

/-- For positive `k`, the largest component has at least `k` vertices exactly when the component
of some vertex does. -/
@[simp]
theorem le_maxComponentSize_iff {k : ℕ} (hk : 0 < k) :
    k ≤ G.maxComponentSize ↔ ∃ v, k ≤ G.componentSize v := by
  simp [maxComponentSize, Finset.le_sup_iff hk]

variable (G) in
/-- On a nonempty finite vertex type the largest component size is attained by a vertex. -/
theorem exists_componentSize_eq_maxComponentSize [Nonempty V] :
    ∃ v, G.componentSize v = G.maxComponentSize := by
  obtain ⟨v, -, hv⟩ := exists_mem_eq_sup univ univ_nonempty G.componentSize
  exact ⟨v, hv.symm⟩

variable (G) in
/-- The largest component has at most as many vertices as the graph. -/
theorem maxComponentSize_le_card : G.maxComponentSize ≤ Fintype.card V :=
  maxComponentSize_le_iff.2 fun v ↦
    card_univ (α := V) ▸ G.componentSize_le_card (mem_univ v) fun _ _ _ _ ↦ mem_univ _

end MaxComponentSize

end SimpleGraph
