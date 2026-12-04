/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.SpanningForest

/-!
# Fundamental cycles of spanning forests

`SimpleGraph.IsSpanningForest.fundamentalCycle` closes the unique forest path from `v` back to
`u` with the edge `uv`. The theorem `SimpleGraph.IsSpanningForest.mem_fundamentalCycle_iff`
characterizes its edges using `SimpleGraph.IsSpanningForest.existsUnique_path`.
-/

public section

namespace SimpleGraph.IsSpanningForest

variable {V : Type*} {F G : SimpleGraph V} {u v : V}

/-- For a spanning forest `F` of `G` and an edge `uv` in `G` but not in `F`, the fundamental
cycle starts at `u`, traverses `uv`, and returns along the unique path in `F`. -/
noncomputable def fundamentalCycle (hF : F.IsSpanningForest G) (huv : G.Adj u v)
    (hnot : ¬ F.Adj u v) : {c : G.Walk u u // c.IsCycle} :=
  let h := hF.existsUnique_path huv.symm.reachable
  let q := h.choose.mapLe hF.le
  have hq : q.IsPath := h.choose_spec.1.mapLe hF.le
  have he : s(u, v) ∉ q.edges :=
    fun hm ↦ hnot (h.choose.adj_of_mem_edges (Walk.edges_mapLe_eq_edges hF.le h.choose ▸ hm))
  ⟨Walk.cons huv q, (Walk.cons_isCycle_iff q huv).mpr ⟨hq, he⟩⟩

/-- The underlying walk of `fundamentalCycle` follows `uv` and the chosen forest path. -/
@[simp]
theorem fundamentalCycle_val (hF : F.IsSpanningForest G) (huv : G.Adj u v)
    (hnot : ¬ F.Adj u v) :
    (hF.fundamentalCycle huv hnot).val =
      Walk.cons huv ((hF.existsUnique_path huv.symm.reachable).choose.mapLe hF.le) := by
  rfl

/-- The edge list of `fundamentalCycle` starts with `uv`, followed by the edges of the path
selected by `existsUnique_path`. -/
@[simp↓]
theorem fundamentalCycle_edges (hF : F.IsSpanningForest G) (huv : G.Adj u v)
    (hnot : ¬ F.Adj u v) :
    (hF.fundamentalCycle huv hnot).val.edges =
      s(u, v) :: (hF.existsUnique_path huv.symm.reachable).choose.edges := by
  rw [fundamentalCycle_val, Walk.edges_cons, Walk.edges_mapLe_eq_edges]

/-- An edge of the fundamental cycle of `uv` is either `uv` itself or an edge of the
forest path from `v` to `u` selected by `existsUnique_path`. -/
@[simp↓]
theorem mem_fundamentalCycle_iff (hF : F.IsSpanningForest G) (huv : G.Adj u v)
    (hnot : ¬ F.Adj u v) {e : Sym2 V} :
    e ∈ (hF.fundamentalCycle huv hnot).val.edges ↔
      e = s(u, v) ∨ e ∈ (hF.existsUnique_path huv.symm.reachable).choose.edges := by
  rw [fundamentalCycle_edges, List.mem_cons]

end SimpleGraph.IsSpanningForest
