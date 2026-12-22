/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Kempe chains of edge-colourings

For a proper edge-colouring `c` of a simple graph, this module defines the Kempe graph of two
colours `a` and `b`: the spanning subgraph of the edges coloured `a` or `b`. Each vertex has at
most one edge of each colour, so the Kempe graph has maximum degree at most `2`, and at most `1` at
a vertex missing `a` or `b`. Hence no three distinct vertices that each miss `a` or `b` lie in one
connected component of the Kempe graph.

Exchanging `a` and `b` on the edges of one connected component of the Kempe graph, the Kempe swap,
gives another proper edge-colouring. It fixes every other colour, and it keeps the missing colours
at the vertices outside the component. These are the Kempe-chain steps of the proof of Vizing's
theorem; the colours missing at a vertex are defined in `Edge/Basic.lean`, and the recolouring of
a single edge is in `Edge/Recolor.lean`.

The definitions and proofs are adapted from the Vizing's-theorem stack of Mathlib pull requests
[#43128](https://github.com/leanprover-community/mathlib4/pull/43128) and
[#43130](https://github.com/leanprover-community/mathlib4/pull/43130), by Yiyang He and
Daniel Raggi, to the `SimpleGraph.EdgeColoring` API of this library.

## Main declarations

* `SimpleGraph.EdgeColoring.kempeGraph`: the Kempe graph of two colours, with
  `encard_neighborSet_kempeGraph_le_two` and `encard_neighborSet_kempeGraph_le_one`.
* `SimpleGraph.EdgeColoring.eq_or_eq_of_reachable_kempeGraph`: a component of the Kempe graph
  contains at most two vertices missing `a` or `b`.
* `SimpleGraph.EdgeColoring.kempeSwap`: the Kempe swap at a vertex, with
  `missingColors_kempeSwap_of_not_reachable` and `mem_missingColors_kempeSwap_self`.
-/

public section

namespace SimpleGraph

namespace EdgeColoring

variable {V : Type*} {G : SimpleGraph V} {α : Type*}

/-! ### The Kempe graph of two colours -/

/-- The Kempe graph of the colours `a` and `b`: the spanning subgraph of the edges of `G`
coloured `a` or `b`, the union of their colour classes. -/
def kempeGraph (c : G.EdgeColoring α) (a b : α) : SimpleGraph V :=
  (c.colorClassSubgraph a ⊔ c.colorClassSubgraph b).spanningCoe

/-- Adjacency in the Kempe graph of `a` and `b`: an edge of `G` coloured `a` or `b`. -/
@[simp]
theorem kempeGraph_adj {c : G.EdgeColoring α} {a b : α} {v w : V} :
    (kempeGraph c a b).Adj v w ↔ ∃ h : G.Adj v w, c ⟨s(v, w), h⟩ = a ∨ c ⟨s(v, w), h⟩ = b := by
  simp [kempeGraph, exists_or]

/-- An edge of the Kempe graph of `a` and `b` is an edge of `G` coloured `a` or `b`. -/
@[simp]
theorem mem_edgeSet_kempeGraph {c : G.EdgeColoring α} {a b : α} {e : Sym2 V} :
    e ∈ (kempeGraph c a b).edgeSet ↔ ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = a ∨ c ⟨e, h⟩ = b := by
  simp [kempeGraph, Subgraph.edgeSet_spanningCoe, exists_or]

/-- The Kempe graph is a subgraph of `G`. -/
theorem kempeGraph_le (c : G.EdgeColoring α) (a b : α) : kempeGraph c a b ≤ G :=
  Subgraph.spanningCoe_le _

/-- The neighbours of `v` in the Kempe graph of `a` and `b` are its neighbours in the colour
classes of `a` and `b`. -/
theorem neighborSet_kempeGraph (c : G.EdgeColoring α) (a b : α) (v : V) :
    (kempeGraph c a b).neighborSet v =
      (c.colorClassSubgraph a).neighborSet v ∪ (c.colorClassSubgraph b).neighborSet v := by
  rw [kempeGraph, Subgraph.neighborSet_spanningCoe, Subgraph.neighborSet_sup]

/-- Each vertex has at most two neighbours in a Kempe graph. -/
theorem encard_neighborSet_kempeGraph_le_two (c : G.EdgeColoring α) (a b : α) (v : V) :
    ((kempeGraph c a b).neighborSet v).encard ≤ 2 := by
  rw [neighborSet_kempeGraph, ← one_add_one_eq_two]
  exact (Set.encard_union_le _ _).trans (add_le_add
    (Set.encard_le_one_iff_subsingleton.2 (subsingleton_neighborSet_colorClassSubgraph c v a))
    (Set.encard_le_one_iff_subsingleton.2 (subsingleton_neighborSet_colorClassSubgraph c v b)))

/-- A vertex missing one of the two colours has at most one neighbour in their Kempe graph. -/
theorem encard_neighborSet_kempeGraph_le_one (c : G.EdgeColoring α) {a b : α} {v : V}
    (h : a ∈ missingColors c v ∨ b ∈ missingColors c v) :
    ((kempeGraph c a b).neighborSet v).encard ≤ 1 := by
  obtain ⟨d, hsub⟩ : ∃ d, (kempeGraph c a b).neighborSet v ⊆
      (c.colorClassSubgraph d).neighborSet v := by
    rw [neighborSet_kempeGraph]
    rcases h with h | h
    · refine ⟨b, Set.union_subset (fun w hw ↦ ?_) subset_rfl⟩
      obtain ⟨hvw, hc⟩ := (colorClassSubgraph_adj c a).1 hw
      exact absurd hc (mem_missingColors.1 h ⟨_, hvw⟩ (Sym2.mem_mk_left v w))
    · refine ⟨a, Set.union_subset subset_rfl (fun w hw ↦ ?_)⟩
      obtain ⟨hvw, hc⟩ := (colorClassSubgraph_adj c b).1 hw
      exact absurd hc (mem_missingColors.1 h ⟨_, hvw⟩ (Sym2.mem_mk_left v w))
  exact (Set.encard_le_encard hsub).trans
    (Set.encard_le_one_iff_subsingleton.2 (subsingleton_neighborSet_colorClassSubgraph c v d))

/-- A component of the Kempe graph of `a` and `b` contains at most two vertices that miss `a` or
`b`: if `u ≠ w` are two of them in one component, every vertex missing `a` or `b` that is reachable
from `u` in the Kempe graph is `u` or `w`. -/
theorem eq_or_eq_of_reachable_kempeGraph (c : G.EdgeColoring α) {a b : α} {u v w : V}
    (huw : u ≠ w) (hu : a ∈ missingColors c u ∨ b ∈ missingColors c u)
    (hw : a ∈ missingColors c w ∨ b ∈ missingColors c w)
    (hv : a ∈ missingColors c v ∨ b ∈ missingColors c v)
    (h₁ : (kempeGraph c a b).Reachable u w) (h₂ : (kempeGraph c a b).Reachable u v) :
    v = u ∨ v = w :=
  eq_or_eq_of_reachable_of_encard_neighborSet_le_one (encard_neighborSet_kempeGraph_le_two c a b)
    huw (encard_neighborSet_kempeGraph_le_one c hu) (encard_neighborSet_kempeGraph_le_one c hw)
    (encard_neighborSet_kempeGraph_le_one c hv) h₁ h₂

/-! ### The Kempe swap -/

/-- The edges exchanged by the Kempe swap of `a` and `b` at `v`: those coloured `a` or `b` with an
end in the component of `v` in the Kempe graph. -/
def kempeEdges (c : G.EdgeColoring α) (a b : α) (v : V) : Set G.edgeSet :=
  {e | (c e = a ∨ c e = b) ∧ ∃ x ∈ (e : Sym2 V), (kempeGraph c a b).Reachable v x}

/-- Membership in the set of edges exchanged by a Kempe swap. -/
theorem mem_kempeEdges {c : G.EdgeColoring α} {a b : α} {v : V} {e : G.edgeSet} :
    e ∈ kempeEdges c a b v ↔
      (c e = a ∨ c e = b) ∧ ∃ x ∈ (e : Sym2 V), (kempeGraph c a b).Reachable v x :=
  Iff.rfl

/-- Both ends of an edge exchanged by a Kempe swap lie in the component of `v`. -/
theorem reachable_of_mem_kempeEdges {c : G.EdgeColoring α} {a b : α} {v : V} {e : G.edgeSet}
    (h : e ∈ kempeEdges c a b v) {y : V} (hy : y ∈ (e : Sym2 V)) :
    (kempeGraph c a b).Reachable v y := by
  obtain ⟨hc, x, hx, hreach⟩ := h
  by_cases hxy : x = y
  · exact hxy ▸ hreach
  · obtain ⟨e, he⟩ := e
    obtain rfl := (Sym2.mem_and_mem_iff hxy).1 ⟨hx, hy⟩
    exact hreach.trans (Adj.reachable (kempeGraph_adj.2 ⟨he, hc⟩))

/-- The colour of an edge after the Kempe swap of `a` and `b` at `v`. -/
private noncomputable def kempeSwapColor [DecidableEq α] (c : G.EdgeColoring α) (a b : α) (v : V)
    (e : G.edgeSet) : α :=
  open Classical in if e ∈ kempeEdges c a b v then Equiv.swap a b (c e) else c e

private theorem kempeSwapColor_of_mem [DecidableEq α] {c : G.EdgeColoring α} {a b : α} {v : V}
    {e : G.edgeSet} (he : e ∈ kempeEdges c a b v) :
    kempeSwapColor c a b v e = Equiv.swap a b (c e) := by
  simp [kempeSwapColor, he]

private theorem kempeSwapColor_of_notMem [DecidableEq α] {c : G.EdgeColoring α} {a b : α} {v : V}
    {e : G.edgeSet} (he : e ∉ kempeEdges c a b v) : kempeSwapColor c a b v e = c e := by
  simp [kempeSwapColor, he]

/-- A swapped colour is `a` or `b`. -/
private theorem swap_eq_or_eq_of_mem_kempeEdges [DecidableEq α] {c : G.EdgeColoring α} {a b : α}
    {v : V} {e : G.edgeSet} (he : e ∈ kempeEdges c a b v) :
    Equiv.swap a b (c e) = a ∨ Equiv.swap a b (c e) = b := by
  rcases he.1 with h | h <;> simp [h]

/-- An adjacent pair with exactly one edge exchanged keeps distinct colours. -/
private theorem kempeSwapColor_ne_of_mem_of_notMem [DecidableEq α] {c : G.EdgeColoring α}
    {a b : α} {v : V} {e₁ e₂ : G.edgeSet} {y : V} (hy₁ : y ∈ (e₁ : Sym2 V))
    (hy₂ : y ∈ (e₂ : Sym2 V)) (h₁ : e₁ ∈ kempeEdges c a b v) (h₂ : e₂ ∉ kempeEdges c a b v) :
    kempeSwapColor c a b v e₁ ≠ kempeSwapColor c a b v e₂ := by
  rw [kempeSwapColor_of_mem h₁, kempeSwapColor_of_notMem h₂]
  intro heq
  exact h₂ ⟨heq ▸ swap_eq_or_eq_of_mem_kempeEdges h₁, y, hy₂,
    reachable_of_mem_kempeEdges h₁ hy₁⟩

/-- The Kempe swap of `a` and `b` at `v`: exchange `a` and `b` on the edges of the component of
`v` in their Kempe graph. It is again a proper edge-colouring. -/
noncomputable def kempeSwap [DecidableEq α] (c : G.EdgeColoring α) (a b : α) (v : V) :
    G.EdgeColoring α :=
  mk (kempeSwapColor c a b v) fun e₁ e₂ y hne hy₁ hy₂ ↦ by
    by_cases h₁ : e₁ ∈ kempeEdges c a b v <;> by_cases h₂ : e₂ ∈ kempeEdges c a b v
    · rw [kempeSwapColor_of_mem h₁, kempeSwapColor_of_mem h₂]
      exact (Equiv.swap a b).injective.ne (ne_of_mem c hne hy₁ hy₂)
    · exact kempeSwapColor_ne_of_mem_of_notMem hy₁ hy₂ h₁ h₂
    · exact (kempeSwapColor_ne_of_mem_of_notMem hy₂ hy₁ h₂ h₁).symm
    · rw [kempeSwapColor_of_notMem h₁, kempeSwapColor_of_notMem h₂]
      exact ne_of_mem c hne hy₁ hy₂

private theorem kempeSwap_apply [DecidableEq α] (c : G.EdgeColoring α) (a b : α) (v : V)
    (e : G.edgeSet) : kempeSwap c a b v e = kempeSwapColor c a b v e := by
  simp [kempeSwap]

/-- The Kempe swap exchanges `a` and `b` on the edges of the component of `v`. -/
@[simp]
theorem kempeSwap_apply_of_mem [DecidableEq α] {c : G.EdgeColoring α} {a b : α} {v : V}
    {e : G.edgeSet} (he : e ∈ kempeEdges c a b v) :
    kempeSwap c a b v e = Equiv.swap a b (c e) := by
  rw [kempeSwap_apply, kempeSwapColor_of_mem he]

/-- The Kempe swap keeps the colour of every edge it does not exchange. -/
@[simp]
theorem kempeSwap_apply_of_notMem [DecidableEq α] {c : G.EdgeColoring α} {a b : α} {v : V}
    {e : G.edgeSet} (he : e ∉ kempeEdges c a b v) : kempeSwap c a b v e = c e := by
  rw [kempeSwap_apply, kempeSwapColor_of_notMem he]

/-- The Kempe swap at `v` keeps the colour of an edge with an end outside the component of
`v`. -/
theorem kempeSwap_apply_of_not_reachable [DecidableEq α] (c : G.EdgeColoring α) {a b : α}
    {v x : V} {e : G.edgeSet} (hx : x ∈ (e : Sym2 V)) (h : ¬ (kempeGraph c a b).Reachable v x) :
    kempeSwap c a b v e = c e := by
  rw [kempeSwap_apply, kempeSwapColor_of_notMem fun he ↦ h (reachable_of_mem_kempeEdges he hx)]

/-- The Kempe swap fixes every colour other than `a` and `b`. -/
theorem kempeSwap_apply_eq_iff_of_ne [DecidableEq α] (c : G.EdgeColoring α) {a b d : α} (v : V)
    (e : G.edgeSet) (hda : d ≠ a) (hdb : d ≠ b) : kempeSwap c a b v e = d ↔ c e = d := by
  rw [kempeSwap_apply]
  by_cases he : e ∈ kempeEdges c a b v
  · rw [kempeSwapColor_of_mem he]
    constructor
    · intro h
      rw [← Equiv.swap_apply_of_ne_of_ne hda hdb] at h
      exact (Equiv.swap a b).injective h
    · intro h
      rw [h, Equiv.swap_apply_of_ne_of_ne hda hdb]
  · rw [kempeSwapColor_of_notMem he]

/-- A colour other than `a` and `b` is missing at `w` after the swap exactly when it was before. -/
theorem mem_missingColors_kempeSwap_iff_of_ne [DecidableEq α] (c : G.EdgeColoring α) {a b d : α}
    (v w : V) (hda : d ≠ a) (hdb : d ≠ b) :
    d ∈ missingColors (kempeSwap c a b v) w ↔ d ∈ missingColors c w := by
  simp only [mem_missingColors, ne_eq, kempeSwap_apply_eq_iff_of_ne c v _ hda hdb]

/-- The Kempe swap at `v` keeps the set of missing colours at every vertex outside the component
of `v`. -/
theorem missingColors_kempeSwap_of_not_reachable [DecidableEq α] (c : G.EdgeColoring α)
    (a b : α) {v w : V} (h : ¬ (kempeGraph c a b).Reachable v w) :
    missingColors (kempeSwap c a b v) w = missingColors c w := by
  ext d
  simp only [mem_missingColors]
  refine forall_congr' fun e ↦ forall_congr' fun hw ↦ ?_
  rw [kempeSwap_apply_of_not_reachable c hw h]

/-- If `a` is missing at `v`, then `b` is missing at `v` after the Kempe swap of `a` and `b` at
`v`. -/
theorem mem_missingColors_kempeSwap_self [DecidableEq α] {c : G.EdgeColoring α} {a b : α}
    {v : V} (h : a ∈ missingColors c v) : b ∈ missingColors (kempeSwap c a b v) v := by
  refine mem_missingColors.2 fun e hv hb ↦ ?_
  rw [kempeSwap_apply] at hb
  by_cases he : e ∈ kempeEdges c a b v
  · rw [kempeSwapColor_of_mem he] at hb
    exact mem_missingColors.1 h e hv
      ((Equiv.swap a b).injective (hb.trans (Equiv.swap_apply_left a b).symm))
  · rw [kempeSwapColor_of_notMem he] at hb
    exact he (mem_kempeEdges.2 ⟨Or.inr hb, v, hv, .refl v⟩)

end EdgeColoring

end SimpleGraph
