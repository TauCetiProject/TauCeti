/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.ElectricalNetwork.UniformSpanningTree
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.Flow
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.TransferCurrent

/-!
# The weighted uniform spanning tree of small networks

The law `TauCeti.ElectricalNetwork.ust` of the weighted uniform spanning tree, computed on networks
with at most one cycle.

* Unit cycle on `n ≥ 3` vertices: the tree is the cycle without one edge, each with probability
  `1/n`.
* Triangle with positive conductances: the tree with the edges `xy` and `xz` has probability
  `c(x, y) c(x, z) / Z`, where `Z` is the sum of the three products of two conductances. On the
  unit triangle each tree has probability `1/3` and each edge lies in the tree with probability
  `2/3`. For `c(0, 1) = 1`, `c(1, 2) = 2` and `c(0, 2) = 3`, the trees `{01, 02}`, `{01, 12}` and
  `{02, 12}` have probabilities `3/11`, `2/11` and `6/11`.
* Parallel edges: the triangle with a doubled edge `01` is the network with `c(0, 1) = 2`. Its trees
  `{01, 02}`, `{01, 12}` and `{02, 12}` have probabilities `2/5`, `2/5` and `1/5`. This is the image
  of the uniform measure on the five spanning trees of the multigraph.
* Triangle with a pendant edge: the tree misses each edge of the triangle with probability `1/3`.
* An edge and an isolated vertex: there is no spanning tree, and the law is the zero measure.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Chapter 4.
-/

public section

open Finset MeasureTheory SimpleGraph

namespace TauCeti.Examples.ElectricalNetworkUniformSpanningTree

open TauCeti ElectricalNetwork ElectricalNetworkCommuteTime ElectricalNetworkFlow
  ElectricalNetworkTransferCurrent

/-! ### Unit cycles -/

/-- On the unit cycle on `n ≥ 3` vertices no edge is a bridge, and the resistances of the edges add
up to `n`. -/
private theorem sum_inv_edgeCond_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    [DecidableRel (cycleGraph n).unitNetwork.graph.Adj]
    [DecidablePred (cycleGraph n).unitNetwork.graph.IsBridge] :
    ∑ f ∈ (cycleGraph n).unitNetwork.graph.edgeFinset with
        ¬(cycleGraph n).unitNetwork.graph.IsBridge f,
      ((cycleGraph n).unitNetwork.edgeCond f)⁻¹ = n := by
  rw [filter_true_of_mem fun f _ => by simpa using not_isBridge_cycleGraph hn f,
    edgeFinset_graph_unitNetwork, sum_congr rfl fun f hf => by
      rw [edgeCond_unitNetwork_of_mem_edgeSet _ (mem_edgeFinset.1 hf), inv_one],
    sum_const, card_edgeFinset_cycleGraph hn, nsmul_one]

/-- The unit cycle on `n ≥ 3` vertices has as many edges as vertices. -/
private theorem card_edgeFinset_graph_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    [DecidableRel (cycleGraph n).unitNetwork.graph.Adj] :
    #(cycleGraph n).unitNetwork.graph.edgeFinset = Fintype.card (Fin n) := by
  rw [edgeFinset_graph_unitNetwork, card_edgeFinset_cycleGraph hn, Fintype.card_fin]

/-- **The uniform spanning tree of a cycle.** On the unit cycle on `n ≥ 3` vertices, the uniform
spanning tree is the cycle without the edge `e` with probability `1/n`, for every edge `e`. -/
theorem ust_cycleGraph {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)} (he : e ∈ (cycleGraph n).edgeSet) :
    (cycleGraph n).unitNetwork.ust.real {(cycleGraph n).edgeFinset.erase e} = 1 / n := by
  classical
  rw [← edgeFinset_graph_unitNetwork, ust_real_singleton_erase_edgeFinset
    (by simpa using preconnected_cycleGraph) (card_edgeFinset_graph_cycleGraph hn)
    (by simpa using he) (by simpa using not_isBridge_cycleGraph hn e),
    sum_inv_edgeCond_cycleGraph hn, edgeCond_unitNetwork_of_mem_edgeSet _ he, inv_one]

/-- On the unit cycle on `n ≥ 3` vertices, each edge lies in the uniform spanning tree with
probability `1 - 1/n`. -/
theorem ust_cycleGraph_mem {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)}
    (he : e ∈ (cycleGraph n).edgeSet) :
    (cycleGraph n).unitNetwork.ust.real {T | e ∈ T} = 1 - 1 / n := by
  classical
  have hG : (cycleGraph n).unitNetwork.graph.Preconnected := by simpa using preconnected_cycleGraph
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have := (cycleGraph n).unitNetwork.isProbabilityMeasure_ust ⟨hG⟩
  have h := ust_real_notMem_of_not_isBridge hG (card_edgeFinset_graph_cycleGraph hn)
    (e := e) (by simpa using he) (by simpa using not_isBridge_cycleGraph hn e)
  rw [sum_inv_edgeCond_cycleGraph hn, edgeCond_unitNetwork_of_mem_edgeSet _ he, inv_one] at h
  rw [← h, ← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  congr 1
  ext; simp

/-! ### Triangles -/

/-- **The weighted uniform spanning tree of a triangle.** On a network on three vertices `x, y, z`
in which all conductances between distinct vertices are positive, the tree with the edges `xy` and
`xz` has probability `c(x, y) c(x, z) / Z`, where
`Z = c(x, y) c(x, z) + c(x, y) c(y, z) + c(x, z) c(y, z)`. -/
theorem ust_triangle {N : ElectricalNetwork (Fin 3)} {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (h₁ : 0 < N.cond x y) (h₂ : 0 < N.cond x z) (h₃ : 0 < N.cond y z) :
    N.ust.real {{s(x, y), s(x, z)}} = N.cond x y * N.cond x z /
      (N.cond x y * N.cond x z + N.cond x y * N.cond y z + N.cond x z * N.cond y z) := by
  classical
  have hN : N.graph = ⊤ := by
    have h (i : Fin 3) : i = x ∨ i = y ∨ i = z := by omega
    ext i j
    rcases h i with hi | hi | hi <;> rcases h j with hj | hj | hj <;>
      simp [hi, hj, h₁, h₂, h₃, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm, N.symm y x, N.symm z x,
        N.symm z y]
  have hE : N.graph.edgeFinset = {s(y, z), s(x, y), s(x, z)} := by
    have h : N.graph.edgeFinset = (⊤ : SimpleGraph (Fin 3)).edgeFinset := by ext; simp [hN]
    have h' : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
        (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(y, z), s(x, y), s(x, z)} := by decide
    rw [h, h' x y z hxy hxz hyz]
  have hne : s(y, z) ∉ ({s(x, y), s(x, z)} : Finset (Sym2 (Fin 3))) := by
    simp [hxy.symm, hxz.symm, hyz]
  have hne' : s(x, y) ∉ ({s(x, z)} : Finset (Sym2 (Fin 3))) := by simp [hyz, hxz]
  have hb (f) : ¬N.graph.IsBridge f := by
    rw [hN, ← cycleGraph_three_eq_top]
    exact not_isBridge_cycleGraph le_rfl f
  have h := ust_real_singleton_erase_edgeFinset (N := N) (e := s(y, z))
    (by simp [hN]) (by rw [hE, card_insert_of_notMem hne, card_insert_of_notMem hne']; simp)
    (by simpa [hN] using hyz) (hb _)
  rw [filter_true_of_mem fun f _ => hb f, hE, erase_insert hne, sum_insert hne, sum_insert hne',
    sum_singleton] at h
  rw [h]
  simp only [edgeCond_mk]
  field_simp
  ring

/-- On the unit triangle, each of the three spanning trees has probability `1/3`. -/
theorem ust_unitTriangle {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    unitTriangle.ust.real {{s(x, y), s(x, z)}} = 1 / 3 := by
  rw [unitTriangle_eq_complete, ust_triangle hxy hxz hyz] <;>
    norm_num [unitNetwork_cond, hxy, hxz, hyz]

/-- On the unit triangle, each edge lies in the uniform spanning tree with probability `2/3`. -/
theorem ust_unitTriangle_mem {x y : Fin 3} (hxy : x ≠ y) :
    unitTriangle.ust.real {T | s(x, y) ∈ T} = 2 / 3 := by
  have h : unitTriangle = (cycleGraph 3).unitNetwork := by
    rw [unitTriangle_eq_complete]
    ext i j
    simp only [unitNetwork_cond, cycleGraph_three_eq_top]
  rw [h, ust_cycleGraph_mem le_rfl (by simpa [cycleGraph_three_eq_top] using hxy)]
  norm_num

/-- On the triangle with `c(0, 1) = 1`, `c(1, 2) = 2` and `c(0, 2) = 3`, the trees `{01, 02}`,
`{01, 12}` and `{02, 12}` have weights `3`, `2` and `6`, and probabilities `3/11`, `2/11` and
`6/11`. -/
theorem ust_weightedTriangle :
    weightedTriangle.ust.real {{s(0, 1), s(0, 2)}} = 3 / 11 ∧
      weightedTriangle.ust.real {{s(1, 0), s(1, 2)}} = 2 / 11 ∧
      weightedTriangle.ust.real {{s(2, 0), s(2, 1)}} = 6 / 11 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [ust_triangle (by decide) (by decide) (by decide)] <;>
    norm_num [weightedTriangle_cond]

/-! ### Parallel edges -/

/-- The unit triangle on `0, 1, 2` with the edge `01` doubled. The two parallel edges are merged
into one of conductance `2`. -/
noncomputable def doubledTriangle : ElectricalNetwork (Fin 3) where
  cond i j := ![![0, 2, 1], ![2, 0, 1], ![1, 1, 0]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The conductances of the triangle with a doubled edge. -/
theorem doubledTriangle_cond (i j : Fin 3) :
    doubledTriangle.cond i j = ![![0, 2, 1], ![2, 0, 1], ![1, 1, 0]] i j :=
  (rfl)

/-- On the triangle with a doubled edge `01`, the trees `{01, 02}`, `{01, 12}` and `{02, 12}` have
probabilities `2/5`, `2/5` and `1/5`. -/
theorem ust_doubledTriangle :
    doubledTriangle.ust.real {{s(0, 1), s(0, 2)}} = 2 / 5 ∧
      doubledTriangle.ust.real {{s(1, 0), s(1, 2)}} = 2 / 5 ∧
      doubledTriangle.ust.real {{s(2, 0), s(2, 1)}} = 1 / 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [ust_triangle (by decide) (by decide) (by decide)] <;>
    norm_num [doubledTriangle_cond]

/-- The four edges of the multigraph on `0, 1, 2` with two parallel edges `01`, an edge `02` and an
edge `12`, with their ends. -/
def multiTriangleEnds : Fin 4 → Sym2 (Fin 3) :=
  ![s(0, 1), s(0, 1), s(0, 2), s(1, 2)]

/-- The ends of the four edges of the multigraph with two parallel edges `01`. -/
theorem multiTriangleEnds_apply (i : Fin 4) :
    multiTriangleEnds i = ![s(0, 1), s(0, 1), s(0, 2), s(1, 2)] i :=
  (rfl)

/-- The spanning trees of the multigraph with edges `multiTriangleEnds`: the sets of edges that
contain no two parallel edges and whose pairs of ends form a spanning tree of the triangle, the
cycle graph on three vertices. -/
def multiTriangleSpanningTrees : Set (Finset (Fin 4)) :=
  {S | Set.InjOn multiTriangleEnds S ∧
    S.image multiTriangleEnds ∈ (cycleGraph 3).spanningTrees}

/-- A set of edges is a spanning tree of the multigraph exactly when it contains no two parallel
edges and its pairs of ends form a spanning tree of the triangle. -/
theorem mem_multiTriangleSpanningTrees_iff {S : Finset (Fin 4)} :
    S ∈ multiTriangleSpanningTrees ↔ Set.InjOn multiTriangleEnds S ∧
      S.image multiTriangleEnds ∈ (cycleGraph 3).spanningTrees :=
  Iff.rfl

/-- The multigraph with two parallel edges `01` has five spanning trees: the pairs of its four edges
other than the two parallel ones. -/
theorem multiTriangleSpanningTrees_eq :
    multiTriangleSpanningTrees =
      (({{0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) :
        Set (Finset (Fin 4))) := by
  ext S
  rw [mem_multiTriangleSpanningTrees_iff, spanningTrees_cycleGraph le_rfl, mem_coe]
  revert S
  decide

/-- Under the uniform measure on the spanning trees of the multigraph, the pairs of ends form `T`
with probability the number of these trees over `T`, divided by `5`. -/
private theorem map_uniformOn_multiTriangleSpanningTrees_singleton (T : Finset (Sym2 (Fin 3))) :
    ((ProbabilityTheory.uniformOn multiTriangleSpanningTrees).map
      (Finset.image multiTriangleEnds)) {T} =
        #{S ∈ ({{0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) |
          S.image multiTriangleEnds = T} / 5 := by
  have hpre : Finset.image multiTriangleEnds ⁻¹' {T} =
      (({S | S.image multiTriangleEnds = T} : Finset (Finset (Fin 4))) :
        Set (Finset (Fin 4))) := by ext; simp
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton T), hpre,
    multiTriangleSpanningTrees_eq, ProbabilityTheory.uniformOn_apply_finset]
  congr 2
  exact congrArg _ (by ext; simp)

/-- **Merging parallel edges.** The weighted uniform spanning tree of the triangle with an edge of
conductance `2` is the image of the uniform measure on the five spanning trees of the multigraph in
which that edge is doubled. -/
theorem ust_doubledTriangle_eq_map_uniformOn :
    doubledTriangle.ust = (ProbabilityTheory.uniformOn multiTriangleSpanningTrees).map
      (Finset.image multiTriangleEnds) := by
  classical
  have hG : doubledTriangle.graph = cycleGraph 3 := by
    rw [cycleGraph_three_eq_top]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [doubledTriangle_cond]
  refine Measure.ext_of_singleton fun T => ?_
  have := doubledTriangle.isFiniteMeasure_ust
  rw [map_uniformOn_multiTriangleSpanningTrees_singleton, ← ofReal_measureReal]
  by_cases hT : T ∈ (cycleGraph 3).spanningTrees
  · obtain ⟨h₁, h₂, h₃⟩ := ust_doubledTriangle
    have hT' : T = {s(0, 1), s(0, 2)} ∨ T = {s(1, 0), s(1, 2)} ∨ T = {s(2, 0), s(2, 1)} := by
      have h : (cycleGraph 3).edgeFinset.image (cycleGraph 3).edgeFinset.erase =
          {{s(0, 1), s(0, 2)}, {s(1, 0), s(1, 2)}, {s(2, 0), s(2, 1)}} := by decide
      rw [spanningTrees_cycleGraph le_rfl, h] at hT
      simpa using hT
    rcases hT' with rfl | rfl | rfl
    · rw [h₁, show #_ = 2 by decide, ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    · rw [h₂, show #_ = 2 by decide, ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    · rw [h₃, show #_ = 1 by decide, ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
  · -- No tree of the multigraph lies over an edge set that is not a spanning tree.
    rw [ust_real_singleton_of_notMem _ (by simpa [subset_iff, hG] using hT),
      filter_eq_empty_iff.2 fun S hS h => hT ?_]
    · simp
    · rw [← mem_coe, ← multiTriangleSpanningTrees_eq] at hS
      exact h ▸ (mem_multiTriangleSpanningTrees_iff.1 hS).2

/-! ### A bridge -/

/-- On the triangle `0, 1, 2` with a pendant edge `23`, the uniform spanning tree misses each edge
of the triangle with probability `1/3`; the bridge `23` does not count. -/
theorem ust_pendantTriangle_notMem {x y : Fin 4} (hx : x ≠ 3) (hy : y ≠ 3) (hxy : x ≠ y) :
    pendantTriangle.ust.real {T | s(x, y) ∉ T} = 1 / 3 := by
  classical
  have hE : pendantTriangle.graph.edgeFinset = {s(0, 1), s(0, 2), s(1, 2), s(2, 3)} := by
    ext e
    induction e with | _ x y
    fin_cases x <;> fin_cases y <;> simp [pendantTriangle_cond]
  have h01 : pendantTriangle.graph.Adj 0 1 := by simp [pendantTriangle_cond]
  have h12 : pendantTriangle.graph.Adj 1 2 := by simp [pendantTriangle_cond]
  have h20 : pendantTriangle.graph.Adj 2 0 := by simp [pendantTriangle_cond]
  -- The cycle `0, 1, 2, 0` of the network.
  have hc : (Walk.cons h01 (.cons h12 (.cons h20 .nil))).IsCycle := by
    simp [Walk.cons_isCycle_iff]
  have hcard : #pendantTriangle.graph.edgeFinset = Fintype.card (Fin 4) := by rw [hE]; decide
  have hb {e} (he : e ∈ pendantTriangle.graph.edgeSet) :=
    hc.mem_edges_iff_not_isBridge pendantTriangle_preconnected hcard he
  have hS : ({f ∈ pendantTriangle.graph.edgeFinset | ¬pendantTriangle.graph.IsBridge f}) =
      {s(0, 1), s(1, 2), s(2, 0)} := by
    ext e
    rw [mem_filter]
    constructor
    · rintro ⟨he, h⟩
      simpa using (hb (mem_edgeFinset.1 he)).2 h
    · intro h
      have he : e ∈ pendantTriangle.graph.edgeFinset := by
        rw [hE]
        revert e
        decide
      exact ⟨he, (hb (mem_edgeFinset.1 he)).1 (by simpa using h)⟩
  have hone : ∀ f ∈ ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 4))),
      (pendantTriangle.edgeCond f)⁻¹ = 1 := by
    simp [pendantTriangle_cond]
  have he : s(x, y) ∈ ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 4))) := by
    revert x y
    decide
  have he' := he
  rw [← hS, mem_filter, mem_edgeFinset] at he'
  rw [ust_real_notMem_of_not_isBridge pendantTriangle_preconnected hcard he'.1 he'.2, hS,
    hone _ he, sum_congr rfl hone, sum_const]
  norm_num [show #({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 4))) = 3 by decide]

/-! ### An isolated vertex -/

/-- On the unit edge `01` with an isolated vertex `2` there is no spanning tree, and the weighted
uniform spanning tree is the zero measure. -/
theorem ust_unitEdgeAndPoint : unitEdgeAndPoint.ust = 0 :=
  unitEdgeAndPoint.ust_eq_zero_of_not_connected not_connected_unitEdgeAndPoint

end TauCeti.Examples.ElectricalNetworkUniformSpanningTree
