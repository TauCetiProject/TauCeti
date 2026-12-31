/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Combinatorics.ElectricalNetwork.UniformSpanningTree
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Combinatorics.SimpleGraph.TreeStep
import TauCeti.Probability.MarkovChain.Classification

/-!
# The rooted-tree chain of a network

A rooted spanning tree `(r, T)` of a network moves with its root: when the root steps from `r` to
`r'`, the tree `T` becomes `SimpleGraph.treeStep T r r'`, which gains the edge `s(r, r')` and loses
the first edge of its path from `r'` to `r`. Moving the root by the random walk of the network, with
transition probabilities `c(r, r') / c(r)`, gives a Markov chain on the rooted spanning trees.

This file proves that the weight `c(r) w(T)` of rooted spanning trees, `w(T) = ∏_{e ∈ T} c e` the
product of the conductances of the edges of `T`, is stationary for this chain: for every vertex
`r'` and every spanning tree `T'`,

`∑_r ∑_{T : treeStep T r r' = T'} c(r, r') w(T) = c(r') w(T')`,

the inner sum running over the spanning trees. The term `r = r'` is the loop at `r'`, which leaves
the tree unchanged. For `r ≠ r'` adjacent to `r'` in `T'`, the spanning trees `T` with
`treeStep T r r' = T'` are those obtained from `T'` by replacing `s(r, r')` with an edge `s(u, r')`
of the network, `u` running over the side of `r` once `s(r, r')` is deleted; these sides partition
the vertices other than `r'`, so the terms add up to `c(r') w(T')`. This stationarity is the key
input to the Aldous–Broder theorem, by which the first-entrance tree of the random walk has the law
of the weighted uniform spanning tree.

As a Markov kernel on `V × Finset (Sym2 V)`, the chain is
`TauCeti.ElectricalNetwork.rootedTreeWalk`. It never leaves the rooted spanning trees, and it moves
from any of them to any other, by `SimpleGraph.reflTransGen_treeStep`. The stationarity above says
that the law of an independent pair of a stationary vertex of the walk and a weighted uniform
spanning tree, which gives `(r, T)` a mass proportional to `c(r) w(T)`, is invariant; by
irreducibility it is the only invariant probability measure on rooted spanning trees. The factor
`c(r)` cannot be left out: on a preconnected network, a vertex of law `ν` with an independent
weighted uniform spanning tree is invariant exactly when `ν` is invariant for the walk.

## Main definitions

* `TauCeti.ElectricalNetwork.rootedTreeWalk`: the rooted-tree chain, a Markov kernel.

## Main results

* `TauCeti.ElectricalNetwork.sum_cond_mul_forestWeight_edgeCond_treeStep`: the rooted weight
  `c(r) w(T)` is stationary for the rooted-tree chain.
* `TauCeti.ElectricalNetwork.sum_filter_cond_mul_forestWeight_edgeCond_treeStep`: the part of this
  weight that flows into `(r', T')` through one edge `s(r, r')` of `T'`.
* `TauCeti.ElectricalNetwork.communicatingClass_rootedTreeWalk`: the rooted spanning trees form one
  communicating class of the chain, closed by
  `TauCeti.ElectricalNetwork.isClosedSet_rootedTreeWalk`.
* `TauCeti.ElectricalNetwork.invariant_rootedTreeWalk`: the normalized rooted weight is invariant.
* `TauCeti.ElectricalNetwork.invariant_rootedTreeWalk_iff`: it is the only invariant probability
  measure on rooted spanning trees.
* `TauCeti.ElectricalNetwork.invariant_rootedTreeWalk_prod_ust_iff`: with a root of law `ν`, the
  product with the weighted uniform spanning tree is invariant exactly when `ν` is invariant for
  the walk.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §4.4: the forward procedure (4.20), p. 117, and Exercises 4.11 and 4.12 (a), p. 118.
* D. Aldous, *The random walk construction of uniform spanning trees and uniform labelled trees*,
  SIAM J. Discrete Math. 3 (1990), 450–465.
* A. Broder, *Generating random spanning trees*, 30th Annual Symposium on Foundations of Computer
  Science (1989), 442–447.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [DecidableEq V] (N : ElectricalNetwork V) [DecidableRel N.graph.Adj]
  [Fintype V]

open Classical in
/-- **The weight flowing into a rooted spanning tree through one edge.** Let `T'` be a spanning tree
through `s(r, r')`. The spanning trees `T` with `treeStep T r r' = T'` are those obtained from `T'`
by replacing `s(r, r')` with an edge `s(u, r')`, `u` on the side of `r` in `T'` with `s(r, r')`
deleted, and `c(r, r') w(T) = c(r', u) w(T')`. So they contribute the conductances from `r'` to the
side of `r`, times `w(T')`. -/
theorem sum_filter_cond_mul_forestWeight_edgeCond_treeStep {r r' : V} {T' : Finset (Sym2 V)}
    (hT' : T' ∈ N.graph.spanningTrees) (hrr' : s(r, r') ∈ T') :
    ∑ T ∈ N.graph.spanningTrees with treeStep T r r' = T', N.cond r r' * forestWeight N.edgeCond T =
      ∑ u with (fromEdgeSet ((T'.erase s(r, r') : Finset (Sym2 V)) : Set (Sym2 V))).Reachable r u,
        N.cond r' u * forestWeight N.edgeCond T' := by
  have h : r ≠ r' := (adj_of_mk_mem_spanningTrees hT' hrr').ne
  set F := T'.erase s(r, r') with hF
  have hFr := erase_mem_rootedForests_pair hT' hrr'
  rw [← hF] at hFr
  -- Deleting `s(r, r')` separates `r` from `r'`.
  have hsep : ∀ {u}, (fromEdgeSet (F : Set (Sym2 V))).Reachable r u →
      ¬(fromEdgeSet (F : Set (Sym2 V))).Reachable u r' := fun hru hur' =>
    (reachable_erase_iff_not_reachable_erase hT' hrr' r).1 .rfl (hru.trans hur')
  -- An edge `s(u, r')` with `u` on the side of `r` is not in `F`.
  have hnotMem : ∀ {u}, (fromEdgeSet (F : Set (Sym2 V))).Reachable r u → s(u, r') ∉ F :=
    fun hru hu => hsep hru <| ((fromEdgeSet_adj _).2 ⟨hu, fun h => hsep hru (h ▸ .rfl)⟩).reachable
  have hpos : 0 < forestWeight N.edgeCond T' := forestWeight_pos fun e he =>
    N.edgeCond_pos_of_mem_edgeSet (mem_edgeFinset.1 ((mem_spanningTrees.1 hT').1 he))
  symm
  refine sum_bij_ne_zero (fun u _ _ => insert s(u, r') F) (fun u hu hc => ?_)
    (fun u₁ hu₁ _ u₂ _ _ h => ?_) (fun T hT _ => ?_) (fun u hu _ => ?_)
  · -- `T'` with `s(r, r')` replaced by `s(u, r')` is a spanning tree, moved by `treeStep` to `T'`.
    have hru := (mem_filter.1 hu).2
    have hur' : u ≠ r' := fun h => hsep hru (h ▸ .rfl)
    have hadj : N.graph.Adj u r' := N.graph_adj.2 ⟨hur', (N.nonneg u r').lt_of_ne
      (by rw [N.symm]; exact (left_ne_zero_of_mul hc).symm)⟩
    have hT := insert_mem_spanningTrees_of_reachable hFr h hru hadj
    refine mem_filter.2 ⟨hT, ?_⟩
    rw [treeStep_eq_insert_erase hT (mem_insert_self _ _) (by rwa [erase_insert (hnotMem hru)]),
      erase_insert (hnotMem hru), hF, insert_erase hrr']
  · -- Distinct `u` give distinct trees.
    have h₁ := h ▸ mem_insert_self s(u₁, r') F
    rcases mem_insert.1 h₁ with h₁ | h₁
    · exact Sym2.congr_left.1 h₁
    · exact absurd h₁ (hnotMem (mem_filter.1 hu₁).2)
  · -- Every spanning tree `T` moved to `T'` arises so, from its first edge `s(w, r')` towards `r`.
    obtain ⟨hT, hTT'⟩ := mem_filter.1 hT
    obtain ⟨w, ⟨hw, hrw⟩, -⟩ := existsUnique_mk_mem_reachable_erase hT h
    rw [treeStep_eq_insert_erase hT hw hrw] at hTT'
    have hrr'T : s(r, r') ∉ T.erase s(w, r') := fun hm =>
      (reachable_erase_iff_not_reachable_erase hT hw r).1 hrw
        ((fromEdgeSet_adj _).2 ⟨hm, h⟩).reachable
    have hFT : F = T.erase s(w, r') := by rw [hF, ← hTT', erase_insert hrr'T]
    have hc : 0 < N.cond r' w := by
      rw [N.symm]; exact N.cond_pos_of_adj (adj_of_mk_mem_spanningTrees hT hw)
    exact ⟨w, mem_filter.2 ⟨mem_univ _, hFT ▸ hrw⟩, (mul_pos hc hpos).ne',
      by rw [hFT, insert_erase hw]⟩
  · -- The weights match: both sides are `c(r, r') c(r', u) w(F)`.
    rw [forestWeight_insert _ (hnotMem (mem_filter.1 hu).2), ← mul_forestWeight_erase _ hrr', ← hF,
      N.edgeCond_mk, N.edgeCond_mk, N.symm u r']
    ring

/-- **The rooted weight is stationary for the rooted-tree chain.** On every network, for every
vertex `r'` and every spanning tree `T'`, the weights `c(r) w(T)` of the rooted spanning trees
`(r, T)`, carried to `(r', treeStep T r r')` with probability `c(r, r') / c(r)`, add up at
`(r', T')` to `c(r') w(T')`; here `w(T) = ∏_{e ∈ T} c e`. -/
theorem sum_cond_mul_forestWeight_edgeCond_treeStep (r' : V) {T' : Finset (Sym2 V)}
    (hT' : T' ∈ N.graph.spanningTrees) :
    ∑ r, ∑ T ∈ N.graph.spanningTrees with treeStep T r r' = T',
        N.cond r r' * forestWeight N.edgeCond T =
      N.weight r' * forestWeight N.edgeCond T' := by
  classical
  set W := forestWeight N.edgeCond T'
  -- The vertex `r'` itself: the loop at `r'` leaves `T'` unchanged.
  have h₁ : ∑ T ∈ N.graph.spanningTrees with treeStep T r' r' = T',
      N.cond r' r' * forestWeight N.edgeCond T = N.cond r' r' * W := by
    simp only [treeStep_self]
    rw [filter_eq', ite_eq_left hT', sum_singleton]
  -- A vertex `r ≠ r'` contributes through the vertices `u` on its side of `s(r, r') ∈ T'`.
  have h₂ : ∀ r ∈ univ.erase r', ∑ T ∈ N.graph.spanningTrees with treeStep T r r' = T',
      N.cond r r' * forestWeight N.edgeCond T = ∑ u, if s(r, r') ∈ T' ∧
        (fromEdgeSet ((T'.erase s(r, r') : Finset (Sym2 V)) : Set (Sym2 V))).Reachable r u
        then N.cond r' u * W else 0 := by
    intro r hr
    by_cases hrr' : s(r, r') ∈ T'
    · simp only [hrr', true_and]
      rw [sum_filter_cond_mul_forestWeight_edgeCond_treeStep N hT' hrr', sum_filter]
    · simp only [hrr', false_and, ite_false, sum_const_zero]
      refine sum_eq_zero fun T hT => absurd ?_ hrr'
      exact (mem_filter.1 hT).2 ▸ mk_mem_treeStep T (ne_of_mem_erase hr).symm
  -- The sides of the neighbours `r` of `r'` in `T'` partition the vertices other than `r'`.
  have h₃ : ∀ u, ∑ r ∈ univ.erase r', (if s(r, r') ∈ T' ∧
      (fromEdgeSet ((T'.erase s(r, r') : Finset (Sym2 V)) : Set (Sym2 V))).Reachable r u
      then N.cond r' u * W else 0) = if u = r' then 0 else N.cond r' u * W := by
    intro u
    split_ifs with hu
    · subst hu
      refine sum_eq_zero fun r _ => ite_eq_right fun ⟨hrr', hru⟩ => ?_
      exact (reachable_erase_iff_not_reachable_erase hT' hrr' r).1 .rfl hru
    · obtain ⟨w, ⟨hw, huw⟩, hwu⟩ := existsUnique_mk_mem_reachable_erase hT' hu
      rw [sum_eq_single_of_mem w
        (mem_erase.2 ⟨(adj_of_mk_mem_spanningTrees hT' hw).ne, mem_univ _⟩),
        ite_eq_left ⟨hw, huw.symm⟩]
      exact fun b _ hb => ite_eq_right fun ⟨hb₁, hb₂⟩ => hb (hwu b ⟨hb₁, hb₂.symm⟩)
  calc ∑ r, ∑ T ∈ N.graph.spanningTrees with treeStep T r r' = T',
        N.cond r r' * forestWeight N.edgeCond T
      = N.cond r' r' * W + ∑ u, ∑ r ∈ univ.erase r', (if s(r, r') ∈ T' ∧
          (fromEdgeSet ((T'.erase s(r, r') : Finset (Sym2 V)) : Set (Sym2 V))).Reachable r u
          then N.cond r' u * W else 0) := by
        rw [← add_sum_erase _ _ (mem_univ r'), h₁, sum_congr rfl h₂, sum_comm]
    _ = N.cond r' r' * W + ∑ u ∈ univ.erase r', N.cond r' u * W := by
        rw [sum_congr rfl fun u _ => h₃ u, ← add_sum_erase _ _ (mem_univ r'), ite_eq_left rfl,
          zero_add]
        exact congrArg _ (sum_congr rfl fun u hu => ite_eq_right (ne_of_mem_erase hu))
    _ = N.weight r' * W := by
        rw [add_sum_erase _ (fun u => N.cond r' u * W) (mem_univ r'), weight_eq_sum, sum_mul]

/-! ### The rooted-tree chain as a Markov kernel -/

section Kernel

omit [DecidableRel N.graph.Adj]

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- The **rooted-tree chain** of a network: from the rooted tree `(r, T)`, the root moves by one
step of the random walk of the network, from `r` to `y`, and the tree becomes `treeStep T r y`. -/
noncomputable def rootedTreeWalk : Kernel (V × Finset (Sym2 V)) (V × Finset (Sym2 V)) :=
  Kernel.ofPMF fun p => (N.walkPMF p.1).map fun y => (y, treeStep p.2 p.1 y)

instance : IsMarkovKernel N.rootedTreeWalk := by
  unfold rootedTreeWalk
  infer_instance

/-- The row of the rooted-tree chain at `(r, T)` is the image of the row of the walk at `r`. -/
theorem rootedTreeWalk_apply (p : V × Finset (Sym2 V)) :
    N.rootedTreeWalk p = (N.walk p.1).map fun y => (y, treeStep p.2 p.1 y) := by
  rw [rootedTreeWalk, Kernel.ofPMF_apply, walk_apply, PMF.toMeasure_map _ _ .of_discrete]

/-- The rooted-tree chain moves from `(r, T)` to `(r', T')` with the probability that the walk moves
from `r` to `r'` if `treeStep T r r' = T'`, and with probability `0` otherwise. -/
@[simp]
theorem rootedTreeWalk_apply_singleton (p q : V × Finset (Sym2 V)) :
    N.rootedTreeWalk p {q} = if treeStep p.2 p.1 q.1 = q.2 then N.walk p.1 {q.1} else 0 := by
  rw [rootedTreeWalk_apply, Measure.map_apply .of_discrete (measurableSet_singleton q)]
  split_ifs with h
  · congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff]
    exact ⟨fun hy => hy.1, fun hy => ⟨hy, hy ▸ h⟩⟩
  · convert measure_empty (μ := N.walk p.1)
    refine Set.eq_empty_of_forall_notMem fun y hy => h ?_
    obtain ⟨rfl, hy⟩ := Prod.ext_iff.1 (Set.mem_singleton_iff.1 hy)
    exact hy

/-- The root of the rooted-tree chain performs the random walk of the network. -/
@[simp]
theorem map_fst_rootedTreeWalk (p : V × Finset (Sym2 V)) :
    (N.rootedTreeWalk p).map Prod.fst = N.walk p.1 := by
  rw [rootedTreeWalk_apply, Measure.map_map measurable_fst .of_discrete]
  exact Measure.map_id

variable [DecidableRel N.graph.Adj]

/-- The rooted-tree chain never leaves the rooted spanning trees. -/
theorem isClosedSet_rootedTreeWalk :
    N.rootedTreeWalk.IsClosedSet {p | p.2 ∈ N.graph.spanningTrees} := by
  refine (Kernel.isClosedSet_def _ _).2 fun p hp => ?_
  refine (measure_null_iff_singleton (Set.to_countable _)).2 fun q hq => ?_
  rw [rootedTreeWalk_apply_singleton]
  refine ite_eq_right_iff.2 fun h => by_contra fun hpq => hq ?_
  rw [Set.mem_ofPred, ← h]
  by_cases hr : p.1 = q.1
  · rwa [← hr, treeStep_self]
  · exact treeStep_mem_spanningTrees hp (N.adj_of_walk_apply_singleton_ne_zero hr hpq)

/-- **The rooted-tree chain is irreducible on the rooted spanning trees**: it reaches every rooted
spanning tree from every other. -/
theorem reaches_rootedTreeWalk {p q : V × Finset (Sym2 V)} (hp : p.2 ∈ N.graph.spanningTrees)
    (hq : q.2 ∈ N.graph.spanningTrees) : N.rootedTreeWalk.Reaches p q := by
  have h := reflTransGen_treeStep hp hq p.1 q.1
  rw [Prod.mk.eta, Prod.mk.eta] at h
  clear hq
  induction h with
  | refl => exact Kernel.Reaches.refl _
  | tail _ hab ih =>
    refine ih.trans (Kernel.reaches_of_pos ?_)
    rw [rootedTreeWalk_apply_singleton, ite_eq_left hab.2.symm]
    exact N.walk_apply_singleton_pos (N.cond_pos_of_adj hab.1)

/-- The communicating class of a rooted spanning tree in the rooted-tree chain consists of all
rooted spanning trees. -/
theorem communicatingClass_rootedTreeWalk {p : V × Finset (Sym2 V)}
    (hp : p.2 ∈ N.graph.spanningTrees) :
    N.rootedTreeWalk.communicatingClass p = {q | q.2 ∈ N.graph.spanningTrees} := by
  ext q
  rw [Kernel.mem_communicatingClass_iff, Kernel.communicates_def]
  exact ⟨fun h => N.isClosedSet_rootedTreeWalk.mem_of_reaches .of_discrete hp h.1,
    fun hq => ⟨N.reaches_rootedTreeWalk hp hq, N.reaches_rootedTreeWalk hq hp⟩⟩

omit [DecidableEq V] in
/-- **The normalized rooted weight.** An independent pair of a vertex drawn from the stationary
measure of the walk and a weighted uniform spanning tree is the rooted spanning tree `(r, T)` with
probability `c(r) w(T) / (c_G Z)`, where `w(T) = ∏_{e ∈ T} c e` and `Z = ∑_T w(T)`. -/
@[simp]
theorem stationaryMeasure_prod_ust_singleton_of_mem (r : V) {T : Finset (Sym2 V)}
    (hT : T ∈ N.graph.spanningTrees) :
    N.stationaryMeasure.prod N.ust {(r, T)} =
      ENNReal.ofReal ((N.weight r * forestWeight N.edgeCond T) /
        (N.totalWeight * ∑ T' ∈ N.graph.spanningTrees, forestWeight N.edgeCond T')) := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, stationaryMeasure_singleton,
    N.ust_singleton_of_mem hT,
    ← ENNReal.ofReal_mul (div_nonneg (N.weight_nonneg r) N.totalWeight_nonneg), div_mul_div_comm]

omit [DecidableEq V] [DiscreteMeasurableSpace V] in
/-- An independent pair of a vertex drawn from the stationary measure of the walk and a weighted
uniform spanning tree is almost surely a rooted spanning tree: `(r, T)` has mass `0` if `T` is not a
spanning tree.

Not a `simp` lemma: on the left-hand side, `simp` looks for a `DiscreteMeasurableSpace V` instance,
and this search times out for a general `V`. -/
theorem stationaryMeasure_prod_ust_singleton_of_notMem (r : V) {T : Finset (Sym2 V)}
    (hT : T ∉ N.graph.spanningTrees) : N.stationaryMeasure.prod N.ust {(r, T)} = 0 := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, N.ust_singleton_of_notMem hT, mul_zero]

/-- The mass flowing in one step of the rooted-tree chain from `(r, T)` to `(r', T')`, under the
normalized rooted weight: `c(r, r') w(T) / (c_G Z)` if `T` is a spanning tree and
`treeStep T r r' = T'`, and `0` otherwise. -/
private theorem prod_singleton_mul_rootedTreeWalk (r r' : V) (T T' : Finset (Sym2 V)) :
    N.stationaryMeasure.prod N.ust {(r, T)} * N.rootedTreeWalk (r, T) {(r', T')} =
      if T ∈ N.graph.spanningTrees ∧ treeStep T r r' = T' then
        ENNReal.ofReal (N.cond r r' * forestWeight N.edgeCond T /
          (N.totalWeight * ∑ T' ∈ N.graph.spanningTrees, forestWeight N.edgeCond T')) else 0 := by
  by_cases hT : T ∈ N.graph.spanningTrees
  swap
  · rw [N.stationaryMeasure_prod_ust_singleton_of_notMem r hT, zero_mul,
      ite_eq_right fun h => hT h.1]
  simp only [rootedTreeWalk_apply_singleton, hT, true_and, mul_ite, mul_zero]
  refine if_congr Iff.rfl ?_ rfl
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, mul_right_comm,
    stationaryMeasure_singleton_mul_walk_apply_singleton, N.ust_singleton_of_mem hT,
    ← ENNReal.ofReal_mul (div_nonneg (N.nonneg r r') N.totalWeight_nonneg), div_mul_div_comm]

omit [DecidableRel N.graph.Adj] in
/-- **The rooted weight is invariant.** The rooted-tree chain leaves invariant the law of an
independent pair of a vertex drawn from the stationary measure `c(r) / c_G` of the walk and a
weighted uniform spanning tree: the mass of a rooted spanning tree `(r, T)` is proportional to
`c(r) w(T)`. -/
theorem invariant_rootedTreeWalk :
    N.rootedTreeWalk.Invariant (N.stationaryMeasure.prod N.ust) := by
  classical
  refine Kernel.invariant_iff_singleton.2 fun ⟨r', T'⟩ => ?_
  by_cases hT' : T' ∈ N.graph.spanningTrees
  swap
  · -- No mass flows out of the spanning trees.
    rw [N.stationaryMeasure_prod_ust_singleton_of_notMem r' hT']
    refine tsum_eq_zero_iff.2 fun ⟨r, T⟩ => ?_
    by_cases hT : T ∈ N.graph.spanningTrees
    · exact mul_eq_zero_of_right _ <| measure_mono_null (Set.singleton_subset_iff.2 hT') <|
        (Kernel.isClosedSet_def _ _).1 N.isClosedSet_rootedTreeWalk (r, T) hT
    · rw [N.stationaryMeasure_prod_ust_singleton_of_notMem r hT, zero_mul]
  have h0 (r : V) (T : Finset (Sym2 V)) : 0 ≤ N.cond r r' * forestWeight N.edgeCond T /
      (N.totalWeight * ∑ T' ∈ N.graph.spanningTrees, forestWeight N.edgeCond T') :=
    div_nonneg (mul_nonneg (N.nonneg r r') (forestWeight_nonneg fun e _ => N.edgeCond_nonneg e))
      (mul_nonneg N.totalWeight_nonneg
        (sum_nonneg fun T _ => forestWeight_nonneg fun e _ => N.edgeCond_nonneg e))
  -- The mass flowing into `(r', T')` is a sum over the spanning trees that move to `T'`.
  rw [tsum_fintype, Fintype.sum_prod_type, N.stationaryMeasure_prod_ust_singleton_of_mem r' hT',
    ← N.sum_cond_mul_forestWeight_edgeCond_treeStep r' hT']
  simp_rw [prod_singleton_mul_rootedTreeWalk, ← sum_filter, filter_and, filter_mem_eq_inter,
    univ_inter, inter_filter, inter_univ, ← ENNReal.ofReal_sum_of_nonneg fun T _ => h0 _ T]
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => sum_nonneg fun T _ => h0 r T]
  simp_rw [← sum_div]

/-- **Uniqueness of the invariant law.** On a network of positive total weight, the law of an
independent pair of a stationary vertex of the walk and a weighted uniform spanning tree is the only
probability measure on rooted spanning trees left invariant by the rooted-tree chain. A network with
such a measure is connected, and the total weight of a connected network vanishes only on a single
vertex without a loop. -/
theorem invariant_rootedTreeWalk_iff (hN₀ : 0 < N.totalWeight)
    {μ : Measure (V × Finset (Sym2 V))} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.2 ∈ N.graph.spanningTrees) :
    N.rootedTreeWalk.Invariant μ ↔ μ = N.stationaryMeasure.prod N.ust := by
  refine ⟨fun h => ?_, fun h => h ▸ N.invariant_rootedTreeWalk⟩
  obtain ⟨p, hp⟩ := hμ.exists
  have := N.isProbabilityMeasure_ust (spanningTrees_nonempty_iff.1 ⟨p.2, hp⟩)
  have := N.isProbabilityMeasure_stationaryMeasure hN₀
  have hS := N.communicatingClass_rootedTreeWalk hp
  refine (Kernel.IsClosedSet.existsUnique_invariant_probability_of_finite_communicatingClass
    (κ := N.rootedTreeWalk) (x := p) (hS ▸ N.isClosedSet_rootedTreeWalk) (Set.toFinite _)).unique
    ⟨inferInstance, h, hS ▸ hμ⟩ ⟨inferInstance, N.invariant_rootedTreeWalk, hS ▸ ?_⟩
  exact Measure.quasiMeasurePreserving_snd.ae N.ae_ust_mem_spanningTrees

omit [DecidableRel N.graph.Adj] in
/-- **The law of the root determines invariance.** On a preconnected network, a vertex of law `ν`
and an independent weighted uniform spanning tree form an invariant law of the rooted-tree chain
exactly when `ν` is invariant for the walk. In particular the weight `w(T)` alone, the case of the
counting measure `ν`, is invariant only if the counting measure is invariant for the walk. -/
theorem invariant_rootedTreeWalk_prod_ust_iff (hN : N.graph.Preconnected) {ν : Measure V} :
    N.rootedTreeWalk.Invariant (ν.prod N.ust) ↔ N.walk.Invariant ν := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have := N.isProbabilityMeasure_ust ⟨hN⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- The root performs the walk, and its law is `ν`.
    simpa using h.map_of_map_apply measurable_fst N.map_fst_rootedTreeWalk
  rcases N.totalWeight_nonneg.eq_or_lt with hN₀ | hN₀
  · -- Without conductances the chain does not move.
    have hwalk (r : V) : N.walk r = Measure.dirac r :=
      N.walk_apply_of_weight_eq_zero (N.totalWeight_eq_zero_iff.1 hN₀.symm r)
    have hid : N.rootedTreeWalk = Kernel.id := Kernel.ext fun p => by
      rw [rootedTreeWalk_apply, hwalk, Measure.map_dirac' .of_discrete, treeStep_self,
        Kernel.id_apply]
    exact hid ▸ Kernel.Invariant.id _
  · have := N.isProbabilityMeasure_stationaryMeasure hN₀
    have := N.isIrreducible_walk hN
    rw [h.eq_measure_univ_smul N.invariant_walk, Measure.prod_smul_left]
    exact N.invariant_rootedTreeWalk.smul _

end Kernel

end TauCeti.ElectricalNetwork
