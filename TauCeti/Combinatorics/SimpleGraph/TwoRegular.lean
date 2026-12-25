/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Option

/-!
# Counting two-regular labelled graphs

The numbers `r n` of graphs on `n` labelled vertices in which every vertex has exactly two
neighbours are determined by `r 0 = 1` and `r (n + 1) = n * r n + (n choose 2) * r (n - 2)`. The
first values are `1, 0, 0, 1, 3, 12, 70`.

The recurrence comes from deleting one vertex of a graph on `n + 1` vertices. Its two neighbours
`a ≠ b` are then the only vertices with a single neighbour left. If they are not adjacent, joining
them gives a graph on `n` vertices in which every vertex has two neighbours, with `ab` as a chosen
edge, and there are `n` edges to choose from. If they are adjacent, they form an edge on its own,
and removing it gives a graph on the other `n - 2` vertices in which every vertex has two
neighbours.

## Main results

* `TauCeti.natCard_ncard_neighborSet_eq_two_succ`: the recurrence.
* `TauCeti.natCard_ncard_neighborSet_eq_eq_natCard_fin`: the number of graphs in which every vertex
  has exactly `d` neighbours depends only on the number of vertices.

## References

* The On-Line Encyclopedia of Integer Sequences, A001205 (number of undirected two-regular labelled
  graphs), for the values and the recurrence.
-/

public section

open Finset
open scoped symmDiff

namespace TauCeti

open SimpleGraph

/-- The number of graphs on a finite vertex type in which every vertex has exactly `d` neighbours
depends only on the number of vertices. -/
theorem natCard_ncard_neighborSet_eq_eq_natCard_fin (V : Type*) [Finite V] (d : ℕ) :
    Nat.card {G : SimpleGraph V // ∀ v, (G.neighborSet v).ncard = d} =
      Nat.card {G : SimpleGraph (Fin (Nat.card V)) // ∀ v, (G.neighborSet v).ncard = d} := by
  let e := Finite.equivFin V
  refine Nat.card_congr (e.simpleGraph.subtypeEquiv fun G ↦ ?_)
  rw [Equiv.simpleGraph_apply, ← e.forall_congr_right]
  refine forall_congr' fun v ↦ ?_
  rw [neighborSet_comap, Set.ncard_preimage_of_injective_subset_range e.symm.injective (by simp),
    e.symm_apply_apply]

end TauCeti

namespace SimpleGraph

variable {V : Type*}

/-- The graphs on `V` in which the vertices of `s` have no neighbour and all others have exactly
`d` are counted by the graphs on the complement of `s` in which every vertex has `d` neighbours. -/
private theorem natCard_ncard_neighborSet_eq_ite (s : Set V) [DecidablePred (· ∈ s)] [Finite V]
    (d : ℕ) :
    Nat.card {G : SimpleGraph V // ∀ v, (G.neighborSet v).ncard = if v ∈ s then 0 else d} =
      Nat.card {G : SimpleGraph ↥sᶜ // ∀ v, (G.neighborSet v).ncard = d} := by
  -- A vertex outside `s` has as many neighbours in a graph on `sᶜ` as in the graph it spans on `V`.
  have hcard (G : SimpleGraph ↥sᶜ) (v : ↥sᶜ) :
      (G.spanningCoe.neighborSet v).ncard = (G.neighborSet v).ncard := by
    rw [← Function.Embedding.subtype_apply, neighborSet_map,
      Set.ncard_image_of_injective _ (Function.Embedding.injective _)]
  symm
  refine Nat.card_congr <| Equiv.ofBijective
    (fun G ↦ ⟨G.val.spanningCoe, fun v ↦ ?_⟩) ⟨fun G H h ↦ ?_, fun G ↦ ?_⟩
  · split_ifs with hv
    · rw [Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
      exact fun w hw ↦ Subgraph.mem_of_adj_spanningCoe _ hw hv
    · exact (hcard G.val ⟨v, hv⟩).trans (G.property _)
  · exact Subtype.ext (map_injective _ (congrArg Subtype.val h))
  · have hG : (G.val.induce sᶜ).spanningCoe = G.val := by
      refine spanningCoe_induce_eq_self.2 fun v ⟨w, hw⟩ hv ↦ ?_
      have h := G.property v
      rw [ite_eq_left hv, Set.ncard_eq_zero] at h
      exact (Set.eq_empty_iff_forall_notMem.1 h w) hw
    refine ⟨⟨G.val.induce sᶜ, fun v ↦ ?_⟩, Subtype.ext hG⟩
    rw [← hcard, hG, G.property, ite_eq_right v.property]

/-- The graphs in which the two vertices of `s` have one neighbour each and all others have two are
as many as the graphs of the following two kinds together, by toggling the edge between the vertices
of `s`: those in which every vertex has two neighbours and the vertices of `s` are adjacent, and
those in which the vertices of `s` have no neighbour and all others have two. -/
private theorem natCard_ncard_neighborSet_add_ite_eq_two [Finite V] [DecidableEq V] {s : Finset V}
    (hs : #s = 2) :
    Nat.card {G : SimpleGraph V // ∀ v, (G.neighborSet v).ncard + (if v ∈ s then 1 else 0) = 2} =
      Nat.card {G : SimpleGraph V // (∀ v, (G.neighborSet v).ncard = 2) ∧ G.IsNClique 2 s} +
        Nat.card {G : SimpleGraph V // ∀ v, (G.neighborSet v).ncard = if v ∈ s then 0 else 2} := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hs
  have hinv : Function.Involutive fun G : SimpleGraph V ↦ G ∆ fromEdgeSet {s(a, b)} :=
    fun G ↦ symmDiff_symmDiff_cancel_right _ _
  have hpair (p : V → Prop) : (∀ v, p v) ↔ p a ∧ p b ∧ ∀ v, v ≠ a → v ≠ b → p v := by grind
  have hiff (G : SimpleGraph V) :
      (∀ v, ((G ∆ fromEdgeSet {s(a, b)}).neighborSet v).ncard +
          (if v ∈ ({a, b} : Finset V) then 1 else 0) = 2) ↔
        ((∀ v, (G.neighborSet v).ncard = 2) ∧ G.IsNClique 2 {a, b}) ∨
          ∀ v, (G.neighborSet v).ncard = if v ∈ ({a, b} : Finset V) then 0 else 2 := by
    have ha := ncard_neighborSet_symmDiff_fromEdgeSet G hab
    have hb := ncard_neighborSet_symmDiff_fromEdgeSet G hab.symm
    rw [Sym2.eq_swap, G.adj_comm] at hb
    have hclique : G.IsNClique 2 {a, b} ↔ G.Adj a b := by
      simp [isNClique_iff, hab]
    rw [hpair, hpair fun v ↦ (G.neighborSet v).ncard = 2, hpair fun v ↦ _ = ite _ _ _, hclique,
      ha, hb]
    have hpos (h : G.Adj a b) : 0 < (G.neighborSet a).ncard ∧ 0 < (G.neighborSet b).ncard :=
      ⟨(Set.ncard_pos).2 ⟨b, h⟩, (Set.ncard_pos).2 ⟨a, h.symm⟩⟩
    have hne (v : V) (h₁ : v ≠ a) (h₂ : v ≠ b) := neighborSet_symmDiff_fromEdgeSet_of_ne G h₁ h₂
    grind
  rw [← Nat.card_congr (hinv.toPerm.subtypeEquiv fun G ↦ (hiff G).symm)]
  simp only [Nat.card_eq_fintype_card]
  refine Fintype.card_subtype_or_disjoint _ _ ?_
  -- The vertices of `s` have two neighbours in the first kind of graph and none in the second.
  rw [Pi.disjoint_iff]
  refine fun G ↦ Prop.disjoint_iff.2 fun ⟨⟨h₁, _⟩, h₂⟩ ↦ ?_
  simpa [h₁ a] using h₂ a

/-- A graph on `n` vertices in which every vertex has two neighbours has `n` edges, so the pairs of
such a graph and one of its edges are `n` times as many as these graphs. -/
private theorem sum_natCard_ncard_neighborSet_eq_two_and_isNClique [Fintype V] :
    ∑ s ∈ powersetCard 2 (univ : Finset V),
        Nat.card {G : SimpleGraph V // (∀ v, (G.neighborSet v).ncard = 2) ∧ G.IsNClique 2 s} =
      Fintype.card V * Nat.card {G : SimpleGraph V // ∀ v, (G.neighborSet v).ncard = 2} := by
  classical
  have hcard (G : SimpleGraph V) (hG : ∀ v, (G.neighborSet v).ncard = 2) :
      #{s ∈ powersetCard 2 (univ : Finset V) | G.IsNClique 2 s} = Fintype.card V := by
    have h₁ : ({s ∈ powersetCard 2 univ | G.IsNClique 2 s} : Finset (Finset V)) =
        G.cliqueFinset 2 := by
      ext s
      simpa [mem_cliqueFinset_iff] using fun h : G.IsNClique 2 s ↦ h.card_eq
    have h₂ : G.IsRegularOfDegree 2 := fun v ↦ by rw [← ncard_neighborSet, hG v]
    rw [h₁, card_cliqueFinset_two]
    exact Nat.eq_of_mul_eq_mul_left two_pos (h₂.two_mul_card_edgeFinset.trans (mul_comm _ _))
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, ← filter_filter]
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := powersetCard 2 (univ : Finset V))
    (t := ({G | ∀ v, (G.neighborSet v).ncard = 2} : Finset (SimpleGraph V)))
    fun s G ↦ G.IsNClique 2 s
  simp only [bipartiteAbove, bipartiteBelow] at h
  rw [h, sum_congr rfl fun G hG ↦ hcard G (mem_filter.1 hG).2, sum_const, smul_eq_mul, mul_comm]

/-- The graphs on `Option V` in which every vertex has two neighbours, counted by the set `s` of the
two neighbours of `none`: deleting `none` leaves the graphs on `V` in which the vertices of `s` have
one neighbour and all others have two. -/
private theorem natCard_option_ncard_neighborSet_eq_two [Fintype V] [DecidableEq V] :
    Nat.card {G : SimpleGraph (Option V) // ∀ v, (G.neighborSet v).ncard = 2} =
      ∑ s ∈ powersetCard 2 (univ : Finset V), Nat.card {G : SimpleGraph V //
        ∀ v, (G.neighborSet v).ncard + (if v ∈ s then 1 else 0) = 2} := by
  classical
  have hiff (p : Set V × SimpleGraph V) :
      (∀ v, ((optionEquiv.symm p).neighborSet v).ncard = 2) ↔
        p.1.ncard = 2 ∧ ∀ v, (p.2.neighborSet v).ncard + (if v ∈ p.1 then 1 else 0) = 2 := by
    simp only [Option.forall, ncard_neighborSet_optionEquiv_symm_none,
      ncard_neighborSet_optionEquiv_symm_some]
  let e : {G : SimpleGraph (Option V) // ∀ v, (G.neighborSet v).ncard = 2} ≃
      Σ s : powersetCard 2 (univ : Finset V), {G : SimpleGraph V //
        ∀ v, (G.neighborSet v).ncard + (if v ∈ s.val then 1 else 0) = 2} :=
    { toFun G :=
        have h := (hiff (optionEquiv G.val)).1 (by simpa using G.property)
        ⟨⟨(optionEquiv G.val).1.toFinset, mem_powersetCard.2
            ⟨subset_univ _, (Set.ncard_eq_toFinset_card' _).symm.trans h.1⟩⟩,
          (optionEquiv G.val).2, by simpa using h.2⟩
      invFun q := ⟨optionEquiv.symm (q.1.val, q.2.val), (hiff _).2
        ⟨by simpa using (mem_powersetCard.1 q.1.property).2, by simpa using q.2.property⟩⟩
      left_inv G := by simp [-optionEquiv_snd]
      right_inv q := by
        refine Sigma.subtype_ext (Subtype.ext ?_) ?_ <;> simp }
  rw [Nat.card_congr e, Nat.card_sigma, sum_coe_sort (powersetCard 2 univ) fun s ↦
    Nat.card {G : SimpleGraph V // ∀ v, (G.neighborSet v).ncard + (if v ∈ s then 1 else 0) = 2}]

end SimpleGraph

namespace TauCeti

open SimpleGraph

/-- **The recurrence for two-regular labelled graphs.** The numbers `r n` of graphs on `n` labelled
vertices in which every vertex has exactly two neighbours satisfy
`r (n + 1) = n * r n + (n choose 2) * r (n - 2)`. The first term counts the graphs in which the two
neighbours of a fixed vertex are not adjacent, and the second those in which they are, so that the
fixed vertex lies in a triangle. For `n < 2` the binomial coefficient is `0`. -/
theorem natCard_ncard_neighborSet_eq_two_succ (n : ℕ) :
    Nat.card {G : SimpleGraph (Fin (n + 1)) // ∀ v, (G.neighborSet v).ncard = 2} =
      n * Nat.card {G : SimpleGraph (Fin n) // ∀ v, (G.neighborSet v).ncard = 2} +
        n.choose 2 *
          Nat.card {G : SimpleGraph (Fin (n - 2)) // ∀ v, (G.neighborSet v).ncard = 2} := by
  classical
  have hopt := natCard_ncard_neighborSet_eq_eq_natCard_fin (Option (Fin n)) 2
  rw [Finite.card_option, Nat.card_fin] at hopt
  have hs (s : Finset (Fin n)) (hs : #s = 2) :
      Nat.card {G : SimpleGraph (Fin n) //
          ∀ v, (G.neighborSet v).ncard + (if v ∈ s then 1 else 0) = 2} =
        Nat.card {G : SimpleGraph (Fin n) //
            (∀ v, (G.neighborSet v).ncard = 2) ∧ G.IsNClique 2 s} +
          Nat.card {G : SimpleGraph (Fin (n - 2)) // ∀ v, (G.neighborSet v).ncard = 2} := by
    have h := natCard_ncard_neighborSet_eq_ite (s : Set (Fin n)) 2
    rw [natCard_ncard_neighborSet_eq_eq_natCard_fin, Nat.card_coe_set_eq, Set.ncard_compl,
      Set.ncard_coe_finset, hs, Nat.card_fin] at h
    simp only [mem_coe] at h
    rw [natCard_ncard_neighborSet_add_ite_eq_two hs, h]
  rw [← hopt, natCard_option_ncard_neighborSet_eq_two,
    sum_congr rfl fun s h ↦ hs s (mem_powersetCard.1 h).2, sum_add_distrib,
    sum_natCard_ncard_neighborSet_eq_two_and_isNClique, sum_const, card_powersetCard, card_univ,
    Fintype.card_fin, smul_eq_mul]

end TauCeti
