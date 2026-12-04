/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Cycle.PathGroup
public import TauCeti.Combinatorics.Graph.Serre.OfSimpleGraph
public import TauCeti.Combinatorics.SimpleGraph.IncMatrix.Oriented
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
selected by `existsUnique_path`. This is a rewrite lemma; `simp` already computes the edge
list via `fundamentalCycle_val`. -/
theorem fundamentalCycle_edges (hF : F.IsSpanningForest G) (huv : G.Adj u v)
    (hnot : ¬ F.Adj u v) :
    (hF.fundamentalCycle huv hnot).val.edges =
      s(u, v) :: (hF.existsUnique_path huv.symm.reachable).choose.edges := by
  rw [fundamentalCycle_val, Walk.edges_cons, Walk.edges_mapLe_eq_edges]

/-- An edge `e` of the fundamental cycle of `uv` is either `uv` itself or an edge of the
unique forest path `p` from `v` to `u`. -/
-- Intentionally not @[simp]: the forest path `p` cannot be inferred from the left-hand side.
theorem mem_fundamentalCycle_iff (hF : F.IsSpanningForest G) (huv : G.Adj u v)
    (hnot : ¬ F.Adj u v) {p : F.Walk v u} (hp : p.IsPath) {e : Sym2 V} :
    e ∈ (hF.fundamentalCycle huv hnot).val.edges ↔ e = s(u, v) ∨ e ∈ p.edges := by
  let h := hF.existsUnique_path huv.symm.reachable
  have hp_eq : h.choose = p := h.choose_eq_iff.mpr hp
  rw [fundamentalCycle_edges, hp_eq, List.mem_cons]

end SimpleGraph.IsSpanningForest

namespace TauCeti.SerreGraph.IsSpanningForest

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {O : DoubledQuiver.Orientation G}
  {F : Set G.Dart}

/-- A forest of oriented darts spans the underlying simple graph by its support. -/
theorem simpleGraph_support (hF : G.toSerreGraph.IsSpanningForest O.carrier F) :
    (G.toSerreGraph.supportGraph F).IsSpanningForest G where
  le := calc
    _ ≤ G.toSerreGraph.supportGraph O.carrier := G.toSerreGraph.supportGraph_mono hF.subset
    _ = G := O.supportGraph_toSerreGraph
  isAcyclic := hF.isAcyclic
  reachable_eq := hF.reachable_eq.trans (congrArg SimpleGraph.Reachable O.supportGraph_toSerreGraph)

/-- A chord of a forest of oriented darts is not an edge of the forest support. -/
theorem not_adj_support_of_mem_diff (hF : G.toSerreGraph.IsSpanningForest O.carrier F)
    (e : ↥(O.carrier \ F)) : ¬ (G.toSerreGraph.supportGraph F).Adj e.val.fst e.val.snd := by
  intro ha
  rcases (supportGraph_adj _ _ _ _).mp ha with ⟨-, ⟨d, hd, h₁, h₂⟩ | ⟨d, hd, h₁, h₂⟩⟩
  · have hde : d = e.val := Dart.ext _ _ (Prod.ext h₁ h₂)
    exact e.property.2 (hde ▸ hd)
  · have hde : d = e.val.symm := Dart.ext _ _ (Prod.ext h₁ h₂)
    exact ((O.symm_mem_iff_notMem e.val).mp (hde ▸ hF.subset hd)) e.property.1

/-- In the incidence kernel of an oriented simple graph, the basis vector of a chord is the
signed dart chain of its bundled `SimpleGraph.IsSpanningForest.fundamentalCycle`. The
orientation selects the direction of the initial traversal of the chord. -/
theorem coe_cycleBasis_eq_chain_fundamentalCycle
    (hF : G.toSerreGraph.IsSpanningForest O.carrier F) (R : Type*) [Ring R]
    (e : ↥(O.carrier \ F)) :
    (hF.cycleBasis R e).val =
      Path.chain G.toSerreGraph O.carrier R
        (hF.simpleGraph_support.fundamentalCycle e.val.adj
          (hF.not_adj_support_of_mem_diff e)).val.toSerrePath := by
  classical
  have hO : G.toSerreGraph.IsOrientation O.carrier := by
    refine (G.toSerreGraph.isOrientation_iff O.carrier).mpr (fun d ↦ ?_)
    rw [SimpleGraph.toSerreGraph_rev]
    exact (O.symm_notMem_iff_mem d).symm
  apply hF.eq_of_incidenceBoundary_eq_of_forall_notMem
  · rw [Path.incidenceBoundary_chain R hO, sub_self]
    exact (hF.cycleBasis R e).property
  intro f hf
  -- Expand the cycle chain into the chord contribution and the return-path contribution.
  rw [hF.cycleBasis_apply_chord (R := R) e ⟨f.val, f.property, hf⟩,
    SimpleGraph.IsSpanningForest.fundamentalCycle_val,
    Walk.toSerrePath_cons, Path.chain_comp, Path.chain_toPath, toSerreGraphArrow_val]
  have he : (⟨(e.val.fst, e.val.snd), e.val.adj⟩ : G.Dart) = e.val := Dart.ext _ _ rfl
  rw [he, dartChain_of_mem R hO e.property.1, Finsupp.add_apply]
  let p := (hF.simpleGraph_support.existsUnique_path e.val.adj.symm.reachable).choose
  let q := p.mapLe hF.simpleGraph_support.le
  have hzero : Path.chain G.toSerreGraph O.carrier R q.toSerrePath f = 0 := by
    apply Path.chain_apply_eq_zero
    intro d hd
    rw [Walk.darts_toSerrePath] at hd
    have hm : d.edge ∈ p.edges := by
      rw [← Walk.edges_mapLe_eq_edges hF.simpleGraph_support.le p]
      exact q.edge_mem_edges_of_mem_darts hd
    have hnot := hF.not_adj_support_of_mem_diff ⟨f.val, f.property, hf⟩
    refine ⟨fun h ↦ hnot (p.adj_of_mem_edges (h ▸ hm)), fun h ↦ ?_⟩
    have hedge : d.edge = f.val.edge := by
      simpa only [toSerreGraph_rev, Dart.edge_symm] using congrArg Dart.edge h
    have hf_mem : f.val.edge ∈ p.edges := by
      rw [← hedge]
      exact hm
    exact hnot (p.adj_of_mem_edges hf_mem)
  rw [hzero, add_zero, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hef : e.val = f.val <;> simp only [Subtype.ext_iff, hef, ite_true, ite_false]

end TauCeti.SerreGraph.IsSpanningForest
