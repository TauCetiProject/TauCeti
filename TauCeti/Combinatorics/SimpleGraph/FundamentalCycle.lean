/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.SpanningForest

/-!
# Fundamental cycles of spanning forests

The lemma `SimpleGraph.Walk.IsPath.cons_mapLe_isCycle` certifies the cycle formed by closing
a subgraph path with an edge outside the subgraph. For a spanning forest,
`SimpleGraph.IsSpanningForest.fundamentalCycle` uses its unique path, supplied by
`SimpleGraph.IsSpanningForest.existsUnique_path`. The lemma
`SimpleGraph.IsSpanningForest.mem_edges_fundamentalCycle_iff` describes the edges of that cycle.
-/

public section

namespace SimpleGraph

variable {V : Type*} {F G : SimpleGraph V} {u v : V}

/-- An edge of `G` outside a subgraph `F` closes a path in `F` into a cycle in `G`. -/
theorem Walk.IsPath.cons_mapLe_isCycle {p : F.Walk v u} (hp : p.IsPath) (hle : F ≤ G)
    (huv : G.Adj u v) (hnot : ¬ F.Adj u v) : (Walk.cons huv (p.mapLe hle)).IsCycle := by
  refine (Walk.cons_isCycle_iff _ huv).mpr ⟨hp.mapLe hle, ?_⟩
  rw [Walk.edges_mapLe_eq_edges]
  exact fun he ↦ hnot (p.adj_of_mem_edges he)

namespace IsSpanningForest

/-- For a spanning forest `F` of `G` and an edge `uv` in `G` but not in `F`, the fundamental
cycle starts at `u`, traverses `uv`, and returns along the unique path in `F`. -/
noncomputable def fundamentalCycle (hF : F.IsSpanningForest G) (huv : G.Adj u v)
    (hnot : ¬ F.Adj u v) : {c : G.Walk u u // c.IsCycle} :=
  let h := hF.existsUnique_path huv.symm.reachable
  ⟨Walk.cons huv (h.choose.mapLe hF.le), h.choose_spec.1.cons_mapLe_isCycle hF.le huv hnot⟩

/-- The underlying walk of `fundamentalCycle` follows `uv` and any forest path back to `u`.
This is not a simp lemma: the path `p` on the right is supplied by the caller. -/
theorem fundamentalCycle_val (hF : F.IsSpanningForest G) (huv : G.Adj u v)
    (hnot : ¬ F.Adj u v) {p : F.Walk v u} (hp : p.IsPath) :
    (hF.fundamentalCycle huv hnot).val = Walk.cons huv (p.mapLe hF.le) := by
  let h := hF.existsUnique_path huv.symm.reachable
  have heq : p = h.choose := h.unique hp h.choose_spec.1
  exact congrArg (fun q ↦ Walk.cons huv (q.mapLe hF.le)) heq.symm

/-- The edge list of `fundamentalCycle` starts with `uv`, followed by the forest path edges.
This is not a simp lemma: the left-hand side does not determine `p` by matching. -/
theorem edges_fundamentalCycle (hF : F.IsSpanningForest G) (huv : G.Adj u v)
    (hnot : ¬ F.Adj u v) {p : F.Walk v u} (hp : p.IsPath) :
    (hF.fundamentalCycle huv hnot).val.edges = s(u, v) :: p.edges := by
  rw [hF.fundamentalCycle_val huv hnot hp, Walk.edges_cons, Walk.edges_mapLe_eq_edges]

/-- An edge of the fundamental cycle of `uv` is either `uv` itself or an edge of the forest path
from `v` to `u`. This is not a simp lemma: the left-hand side does not determine `p` by matching. -/
theorem mem_edges_fundamentalCycle_iff (hF : F.IsSpanningForest G) (huv : G.Adj u v)
    (hnot : ¬ F.Adj u v) {p : F.Walk v u} (hp : p.IsPath) {e : Sym2 V} :
    e ∈ (hF.fundamentalCycle huv hnot).val.edges ↔ e = s(u, v) ∨ e ∈ p.edges := by
  rw [hF.edges_fundamentalCycle huv hnot hp, List.mem_cons]

/-- The closing edge `uv` belongs to the edge list of its `fundamentalCycle`. -/
@[simp]
theorem fundamentalCycle_mem_edges (hF : F.IsSpanningForest G) (huv : G.Adj u v)
    (hnot : ¬ F.Adj u v) : s(u, v) ∈ (hF.fundamentalCycle huv hnot).val.edges := by
  obtain ⟨p, hp, -⟩ := hF.existsUnique_path huv.symm.reachable
  exact (hF.mem_edges_fundamentalCycle_iff huv hnot hp).2 (Or.inl rfl)

end IsSpanningForest

end SimpleGraph
