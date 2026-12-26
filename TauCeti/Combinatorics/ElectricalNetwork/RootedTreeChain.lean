/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Basic
public import TauCeti.Combinatorics.SimpleGraph.RootedForest
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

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

## Main results

* `TauCeti.ElectricalNetwork.sum_cond_mul_prod_edgeCond_treeStep`: the rooted weight
  `c(r) w(T)` is stationary for the rooted-tree chain.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §4.4: the forward procedure (4.20), p. 117, and Exercise 4.12 (a), p. 118.
* D. Aldous, *The random walk construction of uniform spanning trees and uniform labelled trees*,
  SIAM J. Discrete Math. 3 (1990), 450–465.
* A. Broder, *Generating random spanning trees*, 30th Annual Symposium on Foundations of Computer
  Science (1989), 442–447.
-/

public section

open Finset SimpleGraph

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [DecidableEq V] (N : ElectricalNetwork V) [DecidableRel N.graph.Adj]
  [Fintype V]

open Classical in
/-- For a spanning tree `T'` through `s(r, r')`, the spanning trees `T` with
`treeStep T r r' = T'` are those obtained from `T'` by replacing `s(r, r')` with an edge `s(u, r')`,
`u` on the side of `r` in `T'` with `s(r, r')` deleted; and `c(r, r') w(T) = c(r', u) w(T')`. -/
private theorem sum_filter_treeStep_eq {r r' : V} {T' : Finset (Sym2 V)}
    (hT' : T' ∈ N.graph.spanningTrees) (hrr' : s(r, r') ∈ T') :
    ∑ T ∈ N.graph.spanningTrees with treeStep T r r' = T', N.cond r r' * ∏ e ∈ T, N.edgeCond e =
      ∑ u with (fromEdgeSet ((T'.erase s(r, r') : Finset (Sym2 V)) : Set (Sym2 V))).Reachable r u,
        N.cond r' u * ∏ e ∈ T', N.edgeCond e := by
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
  have hpos : 0 < ∏ e ∈ T', N.edgeCond e := prod_pos fun e he =>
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
    rw [prod_insert (hnotMem (mem_filter.1 hu).2), ← mul_prod_erase T' N.edgeCond hrr', ← hF,
      N.edgeCond_mk, N.edgeCond_mk, N.symm u r']
    ring

/-- **The rooted weight is stationary for the rooted-tree chain.** On every network, for every
vertex `r'` and every spanning tree `T'`, the weights `c(r) w(T)` of the rooted spanning trees
`(r, T)`, carried to `(r', treeStep T r r')` with probability `c(r, r') / c(r)`, add up at
`(r', T')` to `c(r') w(T')`; here `w(T) = ∏_{e ∈ T} c e`. -/
theorem sum_cond_mul_prod_edgeCond_treeStep (r' : V) {T' : Finset (Sym2 V)}
    (hT' : T' ∈ N.graph.spanningTrees) :
    ∑ r, ∑ T ∈ N.graph.spanningTrees with treeStep T r r' = T',
        N.cond r r' * ∏ e ∈ T, N.edgeCond e =
      N.weight r' * ∏ e ∈ T', N.edgeCond e := by
  classical
  set W := ∏ e ∈ T', N.edgeCond e
  -- The vertex `r'` itself: the loop at `r'` leaves `T'` unchanged.
  have h₁ : ∑ T ∈ N.graph.spanningTrees with treeStep T r' r' = T',
      N.cond r' r' * ∏ e ∈ T, N.edgeCond e = N.cond r' r' * W := by
    simp only [treeStep_self]
    rw [filter_eq', ite_eq_left hT', sum_singleton]
  -- A vertex `r ≠ r'` contributes through the vertices `u` on its side of `s(r, r') ∈ T'`.
  have h₂ : ∀ r ∈ univ.erase r', ∑ T ∈ N.graph.spanningTrees with treeStep T r r' = T',
      N.cond r r' * ∏ e ∈ T, N.edgeCond e = ∑ u, if s(r, r') ∈ T' ∧
        (fromEdgeSet ((T'.erase s(r, r') : Finset (Sym2 V)) : Set (Sym2 V))).Reachable r u
        then N.cond r' u * W else 0 := by
    intro r hr
    by_cases hrr' : s(r, r') ∈ T'
    · simp only [hrr', true_and]
      rw [sum_filter_treeStep_eq N hT' hrr', sum_filter]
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
        N.cond r r' * ∏ e ∈ T, N.edgeCond e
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

end TauCeti.ElectricalNetwork
