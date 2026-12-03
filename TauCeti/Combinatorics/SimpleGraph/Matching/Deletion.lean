/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.Polynomial

import TauCeti.Combinatorics.SimpleGraph.Matching.Basic
import TauCeti.Combinatorics.SimpleGraph.Subgraph

/-!
# Vertex deletion for the matching polynomial

A matching either misses a chosen vertex or uses exactly one edge incident to it. Removing that
edge leaves a matching avoiding both endpoints. This gives the vertex-deletion recurrence for
the matching polynomial, the basic reduction used to compare a graph with its path tree.

## References

* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8,
  Theorem 2.1(c).
-/

public section

open Polynomial

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v : V}

namespace Subgraph

/-- Removing the endpoints of an edge of a matching leaves a matching. -/
theorem IsMatching.deleteVerts_of_adj {M : G.Subgraph} (hM : M.IsMatching)
    (huv : M.Adj u v) : (M.deleteVerts {u, v}).IsMatching := by
  intro x hx
  obtain ⟨y, hxy, hy⟩ := hM hx.1
  have hxu : x ≠ u := fun h ↦ hx.2 (by simp [h])
  have hxv : x ≠ v := fun h ↦ hx.2 (by simp [h])
  have hyu : y ≠ u := fun h ↦ hxv (hM.eq_of_adj_left (h ▸ hxy.symm) huv)
  have hyv : y ≠ v := fun h ↦ hxu (hM.eq_of_adj_left (h ▸ hxy.symm) huv.symm)
  refine ⟨y, ?_, fun z hz ↦ hy z (deleteVerts_adj.1 hz).2.2.2.2⟩
  exact deleteVerts_adj.2 ⟨hx.1, hx.2, hxy.snd_mem, by simpa using And.intro hyu hyv, hxy⟩

/-- An edge of a matching and the matching left after removing its endpoints recover the original
matching. -/
theorem IsMatching.deleteVerts_sup_subgraphOfAdj {M : G.Subgraph} (hM : M.IsMatching)
    (huv : M.Adj u v) : M.deleteVerts {u, v} ⊔ G.subgraphOfAdj (M.adj_sub huv) = M := by
  ext x y
  · simp only [verts_sup, deleteVerts_verts, subgraphOfAdj_verts, Set.mem_union,
      Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hu := huv.fst_mem
    have hv := huv.snd_mem
    grind
  · simp only [sup_adj, deleteVerts_adj, subgraphOfAdj_adj, Sym2.eq_iff]
    constructor
    · rintro (⟨-, -, -, -, h⟩ | h)
      · exact h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · exact huv.symm
    · intro hxy
      by_cases hx : x ∈ ({u, v} : Set V)
      · right
        rcases hx with hx | hx
        · subst x
          exact Or.inl ⟨rfl, hM.eq_of_adj_left huv hxy⟩
        · have hx' : x = v := hx
          subst x
          exact Or.inr ⟨hM.eq_of_adj_left huv.symm hxy, rfl⟩
      · left
        refine ⟨hxy.fst_mem, hx, hxy.snd_mem, ?_, hxy⟩
        intro hy
        rcases hy with hy | hy
        · subst y
          exact hx (by simp [hM.eq_of_adj_left huv hxy.symm])
        · have hy' : y = v := hy
          subst y
          exact hx (by simp [hM.eq_of_adj_left huv.symm hxy.symm])

/-- Adding an edge disjoint from the vertices of a matching gives a matching. -/
theorem IsMatching.sup_subgraphOfAdj {M : G.Subgraph} (hM : M.IsMatching)
    (huv : G.Adj u v) (havoid : M.verts ⊆ ({u, v} : Set V)ᶜ) :
    (M ⊔ G.subgraphOfAdj huv).IsMatching := by
  refine hM.sup (.subgraphOfAdj huv) ?_
  rw [hM.support_eq_verts, (IsMatching.subgraphOfAdj huv).support_eq_verts,
    subgraphOfAdj_verts, Set.disjoint_left]
  exact fun _ hx hy ↦ havoid hx hy

end Subgraph

/-- Adjoining a fixed edge identifies matchings avoiding both endpoints with matchings containing
that edge. The inverse removes the endpoints. -/
def matchingContainingEdgeEquiv (huv : G.Adj u v) :
    {M : {M : G.Subgraph // M.IsMatching} // M.val.verts ⊆ ({u, v} : Set V)ᶜ} ≃
      {M : {M : G.Subgraph // M.IsMatching} // M.val.Adj u v} where
  toFun M := ⟨⟨M.val.val ⊔ G.subgraphOfAdj huv,
    M.val.property.sup_subgraphOfAdj huv M.property⟩,
    Subgraph.sup_adj.2 (.inr (subgraphOfAdj_adj_self huv))⟩
  invFun M := ⟨⟨M.val.val.deleteVerts {u, v},
    M.val.property.deleteVerts_of_adj M.property⟩, fun _ hx ↦ hx.2⟩
  left_inv M := Subtype.ext (Subtype.ext (Subgraph.deleteVerts_sup_subgraphOfAdj huv M.property))
  right_inv M := Subtype.ext (Subtype.ext (M.val.property.deleteVerts_sup_subgraphOfAdj M.property))

/-- The forward direction adjoins the specified edge. -/
@[simp]
theorem matchingContainingEdgeEquiv_apply_coe (huv : G.Adj u v)
    (M : {M : {M : G.Subgraph // M.IsMatching} // M.val.verts ⊆ ({u, v} : Set V)ᶜ}) :
    (matchingContainingEdgeEquiv huv M).val.val = M.val.val ⊔ G.subgraphOfAdj huv := (rfl)

/-- The inverse direction removes the endpoints of the specified edge. -/
@[simp]
theorem matchingContainingEdgeEquiv_symm_apply_coe (huv : G.Adj u v)
    (M : {M : {M : G.Subgraph // M.IsMatching} // M.val.Adj u v}) :
    ((matchingContainingEdgeEquiv huv).symm M).val.val = M.val.val.deleteVerts {u, v} := (rfl)

private theorem sum_matchingPolynomial_summand_of_adj [Finite V] (huv : G.Adj u v) :
    (∑ᶠ (M : {M : G.Subgraph // M.IsMatching}) (_ : M.val.Adj u v),
      C ((-1 : ℤ) ^ M.val.edgeSet.ncard) * X ^ (Nat.card V - 2 * M.val.edgeSet.ncard)) =
      -(G.induce ({u, v}ᶜ : Set V)).matchingPolynomial := by
  classical
  rw [← finsum_subtype_eq_finsum_cond,
    ← finsum_comp_equiv (matchingContainingEdgeEquiv huv), matchingPolynomial_induce,
    ← finsum_subtype_eq_finsum_cond, ← finsum_neg_distrib]
  refine finsum_congr fun M ↦ ?_
  have hnot : s(u, v) ∉ M.val.val.edgeSet := by
    intro h
    exact M.property (Subgraph.mem_edgeSet.1 h).fst_mem (by simp)
  have hcard : (M.val.val ⊔ G.subgraphOfAdj huv).edgeSet.ncard =
      M.val.val.edgeSet.ncard + 1 := by
    rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.union_singleton,
      Set.ncard_insert_of_notMem hnot]
  rw [matchingContainingEdgeEquiv_apply_coe, hcard, Set.ncard_compl,
    Set.ncard_pair huv.ne, pow_succ, C_mul, map_neg, map_one]
  have hexp : Nat.card V - 2 * (M.val.val.edgeSet.ncard + 1) =
      Nat.card V - 2 - 2 * M.val.val.edgeSet.ncard := by omega
  rw [hexp]
  ring

private theorem sum_matchingPolynomial_summand_of_notMem [Finite V] (G : SimpleGraph V) (u : V) :
    (∑ᶠ (M : {M : G.Subgraph // M.IsMatching}) (_ : u ∉ M.val.verts),
      C ((-1 : ℤ) ^ M.val.edgeSet.ncard) * X ^ (Nat.card V - 2 * M.val.edgeSet.ncard)) =
      X * (G.induce ({u}ᶜ : Set V)).matchingPolynomial := by
  classical
  have := Fintype.ofFinite {M : G.Subgraph // M.IsMatching}
  simp only [matchingPolynomial_induce, finsum_eq_if, finsum_eq_sum_of_fintype,
    Set.subset_compl_singleton_iff, Finset.mul_sum]
  have hs : ({u}ᶜ : Set V).ncard = Nat.card V - 1 := by
    rw [Set.ncard_compl, Set.ncard_singleton]
  rw [hs]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hu : u ∉ M.val.verts
  · simp only [hu, not_false_eq_true, ↓reduceIte]
    have hbound : 2 * M.val.edgeSet.ncard < Nat.card V := by
      rw [← M.property.ncard_verts]
      exact Set.ncard_lt_card fun h ↦ hu (h ▸ Set.mem_univ u)
    have hexp : Nat.card V - 2 * M.val.edgeSet.ncard =
        (Nat.card V - 1 - 2 * M.val.edgeSet.ncard) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  · simp [hu]

open Classical in
private theorem matching_summand_partition [Fintype V] (G : SimpleGraph V) (u : V)
    (M : {M : G.Subgraph // M.IsMatching}) (a : ℤ[X]) :
    a = (if u ∉ M.val.verts then a else 0) +
      ∑ w : G.neighborSet u, if M.val.Adj u w then a else 0 := by
  classical
  by_cases hu : u ∉ M.val.verts
  · simp only [hu, not_false_eq_true, ↓reduceIte]
    have hn (w : G.neighborSet u) : ¬M.val.Adj u w := fun h ↦ hu h.fst_mem
    simp [hn]
  · obtain ⟨w, huw, hw⟩ := M.property (not_not.1 hu)
    let w' : G.neighborSet u := ⟨w, M.val.adj_sub huw⟩
    rw [ite_eq_right hu, zero_add, Finset.sum_eq_single w']
    · simp [w', huw]
    · intro b _ hb
      rw [ite_eq_right]
      exact fun h ↦ hb (Subtype.ext (hw b h))
    · simp

open Classical in
/-- The vertex-deletion recurrence: matchings either miss `u` or contain its unique incident
matching edge `uw`. The latter contribute the negative matching polynomial with both endpoints
deleted. -/
theorem matchingPolynomial_eq_X_mul_sub_sum [Fintype V] (G : SimpleGraph V) (u : V) :
    G.matchingPolynomial = X * (G.induce ({u}ᶜ : Set V)).matchingPolynomial -
      ∑ w : G.neighborSet u, (G.induce ({u, w.val}ᶜ : Set V)).matchingPolynomial := by
  classical
  have := Fintype.ofFinite {M : G.Subgraph // M.IsMatching}
  rw [matchingPolynomial_eq_finsum, finsum_eq_sum_of_fintype]
  conv_lhs =>
    arg 2
    ext M
    rw [matching_summand_partition G u M
      (C ((-1 : ℤ) ^ M.val.edgeSet.ncard) * X ^ (Nat.card V - 2 * M.val.edgeSet.ncard))]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hmiss := sum_matchingPolynomial_summand_of_notMem G u
  have hedge (w : G.neighborSet u) := sum_matchingPolynomial_summand_of_adj w.property
  simp only [finsum_eq_if, finsum_eq_sum_of_fintype] at hmiss hedge
  rw [hmiss]
  simp_rw [hedge]
  rw [Finset.sum_neg_distrib, sub_eq_add_neg]

end SimpleGraph
