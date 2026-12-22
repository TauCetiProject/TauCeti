/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.TwoGraph.Defs
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Sym
import TauCeti.Order.Hom.PowersetCard

/-!
# Triples spanning an odd number of edges

`G.oddTripleSet` is the set of three-element vertex sets spanning an odd number of edges of `G`;
on a finite vertex type, `G.oddTripleFinset` enumerates this set. Reading `G` as a binary
one-cochain on the full simplex on its vertices, these are the two-dimensional faces on which the
coboundary is nonzero. Their number is the size of the coboundary of `G`. They need not be triangles
of `G` in the sense of `G.cliqueFinset 3`: a triple spanning a single edge is odd.
On a linearly ordered vertex type,
`SimpleGraph.card_filter_lt_xor_adj_triple_eq_card_powersetCard_three_odd` identifies these
three-element sets bijectively with the strictly increasing triples `(u, v, w)` satisfying
`Xor (G.Adj u v) (Xor (G.Adj v w) (G.Adj w u))`.

For any vertex type, `SimpleGraph.sum_powersetCard_ncard_edgeSet_inter_sym2` counts edges
spanned by the `k`-element subsets of a finite vertex set `s`: each edge spanned by `s` is
counted `(#s - 2).choose (k - 2)` times. On the whole of a finite vertex type at `k = 3`,
this gives the factor `card V - 2` for triples.

`SimpleGraph.isTwoGraph_oddTripleFinset` proves `Finset.IsTwoGraph` for the odd triples of a graph
using `SimpleGraph.sum_powersetCard_three_card_edgeFinset_inter_sym2`, a local double count of
edges spanned by triples.

The main counting identity expresses the number of these triples in terms of vertex degrees:
`#G.oddTripleFinset + 2 * ∑ v, (G.degree v).choose 2 = (card V - 2) * #G.edgeFinset +
4 * #(G.cliqueFinset 3)`. It follows from two double counts over all triples: every edge lies
in `card V - 2` triples, and every pair of edges at a common vertex spans exactly one triple.
For a triangle-free graph, such as a bipartite one, the clique term vanishes.

The identity is the general counting step behind the odd-triangle counts of binary cochains
on a simplex in D. N. Kozlov, *The first Cheeger constant of a simplex*, arXiv:1610.07136v2,
cf. (2.5) and Lemma 3.10, where the graphs are bipartite and the clique term is absent.
-/

public section

open Finset

namespace SimpleGraph

/-- Counting incidences between edges and `k`-element subsets of `s`: each edge spanned by
`s` lies in `(#s - 2).choose (k - 2)` such subsets when `2 ≤ k`. -/
theorem sum_powersetCard_ncard_edgeSet_inter_sym2 {V : Type*} (G : SimpleGraph V) (s : Finset V)
    {k : ℕ} (hk : 2 ≤ k) :
    ∑ t ∈ s.powersetCard k, (G.edgeSet ∩ (t : Set V).sym2).ncard =
      (#s - 2).choose (k - 2) * (G.edgeSet ∩ (s : Set V).sym2).ncard := by
  classical
  let edges (t : Finset V) := t.sym2.filter (· ∈ G.edgeSet)
  have hcard (t : Finset V) : (G.edgeSet ∩ (t : Set V).sym2).ncard = #(edges t) := by
    have hcoe : (G.edgeSet ∩ (t : Set V).sym2) = (edges t : Set (Sym2 V)) := by
      ext e
      simp only [edges, mem_coe, mem_filter, Set.mem_inter_iff, ← coe_sym2, and_comm]
    rw [hcoe, Set.ncard_coe_finset]
  have hAbove (t : Finset V) (ht : t ∈ s.powersetCard k) :
      (edges s).bipartiteAbove (fun t e => e ∈ t.sym2) t = edges t := by
    have hts : t.sym2 ⊆ s.sym2 := sym2_mono (mem_powersetCard.mp ht).1
    ext e
    simp only [mem_bipartiteAbove, edges, mem_filter]
    exact ⟨fun ⟨⟨_, he⟩, ht⟩ => ⟨ht, he⟩, fun ⟨ht, he⟩ => ⟨⟨hts ht, he⟩, ht⟩⟩
  have hBelow (e : Sym2 V) (he : e ∈ edges s) :
      #((s.powersetCard k).bipartiteBelow (fun t e => e ∈ t.sym2) e) =
        (#s - 2).choose (k - 2) := by
    obtain ⟨hes, heG⟩ := mem_filter.mp he
    have he2 : #e.toFinset = 2 :=
      Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet heG)
    have hmem {t : Finset V} : e ∈ t.sym2 ↔ e.toFinset ⊆ t := by
      simp only [mem_sym2_iff, subset_iff, Sym2.mem_toFinset]
    have hsub : (s.powersetCard k).bipartiteBelow (fun t e => e ∈ t.sym2) e =
        (s.powersetCard k).filter (e.toFinset ⊆ ·) := by
      ext t
      simp only [mem_bipartiteBelow, mem_filter, hmem]
    have heSub : e.toFinset ⊆ s := hmem.mp hes
    have hek : #e.toFinset ≤ k := by simpa only [he2] using hk
    rw [hsub, card_filter_powersetCard_subset _ _ _ heSub hek, he2]
  simp only [hcard]
  calc
    (∑ t ∈ s.powersetCard k, #(edges t)) =
        ∑ t ∈ s.powersetCard k, #((edges s).bipartiteAbove (fun t e => e ∈ t.sym2) t) :=
      sum_congr rfl fun t ht => congrArg card (hAbove t ht).symm
    _ = ∑ e ∈ edges s, #((s.powersetCard k).bipartiteBelow (fun t e => e ∈ t.sym2) e) := by
      exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := s.powersetCard k) (t := edges s) (fun t e => e ∈ t.sym2)
    _ = ∑ _ ∈ edges s, (#s - 2).choose (k - 2) := sum_congr rfl hBelow
    _ = #(edges s) * (#s - 2).choose (k - 2) := sum_const _
    _ = (#s - 2).choose (k - 2) * #(edges s) := Nat.mul_comm _ _

/-- The three-element vertex sets spanning an odd number of edges of `G`. -/
def oddTripleSet {V : Type*} (G : SimpleGraph V) : Set (Finset V) :=
  {t | t.card = 3 ∧ Odd (G.edgeSet ∩ (t : Set V).sym2).ncard}

/-- Membership in `G.oddTripleSet` is the size-three and odd edge-count condition. -/
@[simp, grind =]
theorem mem_oddTripleSet {V : Type*} {G : SimpleGraph V} {t : Finset V} :
    t ∈ G.oddTripleSet ↔ t.card = 3 ∧ Odd (G.edgeSet ∩ (t : Set V).sym2).ncard := Iff.rfl
section DecidableEq

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The edges spanned by three distinct vertices are counted pair by pair. -/
theorem ncard_edgeSet_inter_sym2_triple [DecidableRel G.Adj] {a b c : V} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (G.edgeSet ∩ (({a, b, c} : Finset V) : Set V).sym2).ncard =
      (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) +
        (if G.Adj b c then 1 else 0) := by
  have h : G.edgeSet ∩ (({a, b, c} : Finset V) : Set V).sym2 =
      ↑(({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)).filter (· ∈ G.edgeSet)) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_inter_iff, ← coe_sym2, mem_coe, mem_sym2_iff, Sym2.mem_iff,
        mem_filter, mem_insert, mem_singleton, mem_edgeSet, Sym2.eq_iff]
      constructor
      · rintro ⟨hxy, hx⟩
        have hx' := hx x (Or.inl rfl)
        have hy' := hx y (Or.inr rfl)
        refine ⟨?_, hxy⟩
        rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> simp_all
      · grind
  rw [h, Set.ncard_coe_finset, card_filter]
  rw [sum_insert, sum_insert, sum_singleton]
  · simp [add_assoc]
  · simp [hab, hbc.symm]
  · simp [hbc, hab.symm, hac]

/-- Three vertices form an odd triple exactly when an odd number of the three pairs are
adjacent. If two of the vertices coincide, both sides are false. -/
@[simp 1100, grind =]
theorem triple_mem_oddTripleSet_iff {a b c : V} :
    {a, b, c} ∈ G.oddTripleSet ↔ Xor (G.Adj a b) (Xor (G.Adj a c) (G.Adj b c)) := by
  classical
  by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · obtain ⟨hab, hac, hbc⟩ := h
    rw [mem_oddTripleSet, ncard_edgeSet_inter_sym2_triple hab hac hbc]
    have h3 : #({a, b, c} : Finset V) = 3 := card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    by_cases h₁ : G.Adj a b <;> by_cases h₂ : G.Adj a c <;> by_cases h₃ : G.Adj b c <;>
      simp [h₁, h₂, h₃, h3, xor_def, Nat.odd_iff]
  · simp only [not_and_or, not_not] at h
    have hlt : #({a, b, c} : Finset V) < 3 := by
      rcases h with rfl | rfl | rfl
      · rw [card_insert_of_mem (by simp)]
        exact card_le_two.trans_lt (by omega)
      · rw [card_insert_of_mem (by simp)]
        exact card_le_two.trans_lt (by omega)
      · rw [insert_eq_of_mem (mem_singleton_self b)]
        exact card_le_two.trans_lt (by omega)
    rw [mem_oddTripleSet, iff_false_intro fun h3 : _ ∧ _ => hlt.ne h3.1]
    rcases h with rfl | rfl | rfl <;> simp [G.adj_comm, xor_def]

/-- The number of edges spanned by `t` can be computed using the finite edge set. -/
@[simp]
theorem ncard_edgeSet_inter_sym2 (G : SimpleGraph V) [Fintype G.edgeSet] (t : Finset V) :
    (G.edgeSet ∩ (t : Set V).sym2).ncard = #(G.edgeFinset ∩ t.sym2) := by
  rw [← coe_edgeFinset, ← coe_sym2, ← coe_inter, Set.ncard_coe_finset]

section EdgeSet

variable [Fintype G.edgeSet]

/-- The edges spanned by three distinct vertices are counted pair by pair. -/
theorem card_edgeFinset_inter_sym2_triple [DecidableRel G.Adj] {a b c : V} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    #(G.edgeFinset ∩ ({a, b, c} : Finset V).sym2) =
      (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) +
        (if G.Adj b c then 1 else 0) := by
  simpa only [ncard_edgeSet_inter_sym2] using G.ncard_edgeSet_inter_sym2_triple hab hac hbc

/-- Each edge spanned by `s` lies in `#s - 2` triples of `s`, so summing the edge counts over
these triples counts every edge spanned by `s` that many times. -/
theorem sum_powersetCard_three_card_edgeFinset_inter_sym2 (G : SimpleGraph V)
    [Fintype G.edgeSet] (s : Finset V) :
    ∑ t ∈ s.powersetCard 3, #(G.edgeFinset ∩ t.sym2) =
      (#s - 2) * #(G.edgeFinset ∩ s.sym2) := by
  calc
    _ = ∑ t ∈ s.powersetCard 3, (G.edgeSet ∩ (t : Set V).sym2).ncard :=
      sum_congr rfl fun t _ => (G.ncard_edgeSet_inter_sym2 t).symm
    _ = _ := by
      rw [G.sum_powersetCard_ncard_edgeSet_inter_sym2 s (by decide), ncard_edgeSet_inter_sym2,
        Nat.choose_one_right]

variable [Fintype V]

variable (G) in
/-- Every edge lies in `card V - 2` triples, so the edges spanned by the triples add up to
`card V - 2` times the number of edges. -/
theorem sum_powersetCard_three_card_edgeFinset_inter_sym2_univ :
    ∑ t ∈ univ.powersetCard 3, #(G.edgeFinset ∩ t.sym2) =
      (Fintype.card V - 2) * #G.edgeFinset := by
  simpa only [card_univ, sym2_univ, inter_univ] using
    G.sum_powersetCard_three_card_edgeFinset_inter_sym2 univ

end EdgeSet

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The three-element vertex sets spanning an odd number of edges of `G`. -/
def oddTripleFinset : Finset (Finset V) :=
  {t ∈ univ.powersetCard 3 | Odd #(G.edgeFinset ∩ t.sym2)}

variable {G}

/-- A set of vertices is an odd triple when it has three elements spanning an odd number of
edges. -/
@[simp, grind =]
theorem mem_oddTripleFinset {t : Finset V} :
    t ∈ G.oddTripleFinset ↔ #t = 3 ∧ Odd #(G.edgeFinset ∩ t.sym2) := by
  simp [oddTripleFinset]

/-- The odd triples of `G` form a two-graph: in any four-element vertex set, each edge is
counted in two triples, so the number of triples with odd edge count is even. -/
theorem isTwoGraph_oddTripleFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.oddTripleFinset.IsTwoGraph := by
  refine ⟨fun {t} ht => (mem_oddTripleFinset.mp ht).1, fun {s} hs => ?_⟩
  have hfilter : G.oddTripleFinset.filter (· ⊆ s) =
      {t ∈ s.powersetCard 3 | Odd #(G.edgeFinset ∩ t.sym2)} := by
    ext t
    simp only [mem_filter, mem_oddTripleFinset, mem_powersetCard]
    exact ⟨fun ⟨⟨hc, ho⟩, hts⟩ => ⟨⟨hts, hc⟩, ho⟩,
      fun ⟨⟨hts, hc⟩, ho⟩ => ⟨⟨hc, ho⟩, hts⟩⟩
  rw [hfilter, ← even_sum_iff_even_card_odd,
    G.sum_powersetCard_three_card_edgeFinset_inter_sym2, hs]
  exact even_two_mul _

/-- Coercing the finite collection of odd triples gives the set of odd triples. -/
@[simp, norm_cast]
theorem coe_oddTripleFinset : (G.oddTripleFinset : Set (Finset V)) = G.oddTripleSet := by
  ext t
  simp only [mem_coe, mem_oddTripleFinset, mem_oddTripleSet, ncard_edgeSet_inter_sym2]

/-- Three vertices form a member of `G.oddTripleFinset` exactly when an odd number of the
three pairs are adjacent. If two of the vertices coincide, both sides are false. -/
@[simp 1100, grind =]
theorem triple_mem_oddTripleFinset_iff {a b c : V} :
    {a, b, c} ∈ G.oddTripleFinset ↔ Xor (G.Adj a b) (Xor (G.Adj a c) (G.Adj b c)) := by
  rw [← mem_coe, coe_oddTripleFinset, triple_mem_oddTripleSet_iff]

omit [DecidableEq V] in
/-- The odd triples containing two distinct vertices `a` and `b` are the triples `{a, b, c}`
with an odd number of edges, one for each such third vertex `c`. -/
theorem ncard_sep_oddTripleSet_mem_and_mem {a b : V} (hab : a ≠ b) :
    {t ∈ G.oddTripleSet | a ∈ t ∧ b ∈ t}.ncard =
      #{c | Xor (G.Adj a b) (Xor (G.Adj a c) (G.Adj b c))} := by
  classical
  have hne {c : V} (hc : Xor (G.Adj a b) (Xor (G.Adj a c) (G.Adj b c))) : c ≠ a ∧ c ≠ b := by
    constructor <;> rintro rfl <;> simp [G.adj_comm, xor_def] at hc
  have h : {t ∈ G.oddTripleSet | a ∈ t ∧ b ∈ t} =
      (({c | Xor (G.Adj a b) (Xor (G.Adj a c) (G.Adj b c))} : Finset V).image
        fun c ↦ {a, b, c} : Finset (Finset V)) := by
    ext t
    simp only [Set.mem_ofPred_eq, coe_image, coe_filter, mem_univ, true_and, Set.mem_image]
    constructor
    · rintro ⟨ht, ha, hb⟩
      have hb' : b ∈ t.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
      have hc : #((t.erase a).erase b) = 1 := by
        rw [card_erase_of_mem hb', card_erase_of_mem ha, (mem_oddTripleSet.mp ht).1]
      obtain ⟨c, hc⟩ := card_eq_one.mp hc
      have ht' : t = {a, b, c} := by rw [← hc, insert_erase hb', insert_erase ha]
      exact ⟨c, triple_mem_oddTripleSet_iff.mp (ht' ▸ ht), ht'.symm⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨triple_mem_oddTripleSet_iff.mpr hc, by simp, by simp⟩
  rw [h, Set.ncard_coe_finset, card_image_of_injOn]
  intro c hc c' hc' hcc'
  have hc := hne (mem_filter.mp hc).2
  have hc' := hne (mem_filter.mp hc').2
  have hcc' : ({a, b, c} : Finset V) = {a, b, c'} := hcc'
  have hmem : c ∈ ({a, b, c'} : Finset V) := hcc' ▸ by simp
  simp only [mem_insert, mem_singleton] at hmem
  tauto

variable (G)

/-- The triples containing `v` whose other two vertices are neighbours of `v` correspond to
the pairs of neighbours of `v`. -/
private theorem card_filter_erase_subset_neighborFinset (v : V) :
    #{t ∈ (univ : Finset V).powersetCard 3 | v ∈ t ∧ t.erase v ⊆ G.neighborFinset v} =
      (G.degree v).choose 2 := by
  have hv : v ∉ G.neighborFinset v := by simp
  have h : {t ∈ (univ : Finset V).powersetCard 3 | v ∈ t ∧ t.erase v ⊆ G.neighborFinset v} =
      {t ∈ (insert v (G.neighborFinset v)).powersetCard 3 | {v} ⊆ t} := by
    ext t
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, singleton_subset_iff,
      subset_insert_iff]
    tauto
  rw [h, card_filter_powersetCard_subset _ _ _ (by simp) (by simp), card_insert_of_notMem hv,
    card_neighborFinset_eq_degree]
  simp

/-- In a triple spanning `k` edges, exactly `k.choose 2` vertices are joined to both others. -/
private theorem card_filter_erase_subset_neighborFinset_of_card_eq_three {t : Finset V}
    (ht : #t = 3) :
    #{v ∈ t | t.erase v ⊆ G.neighborFinset v} = (#(G.edgeFinset ∩ t.sym2)).choose 2 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht
  have ea : ({a, b, c} : Finset V).erase a = {b, c} := by ext; simp; grind
  have eb : ({a, b, c} : Finset V).erase b = {a, c} := by ext; simp; grind
  have ec : ({a, b, c} : Finset V).erase c = {a, b} := by ext; simp; grind
  rw [card_edgeFinset_inter_sym2_triple hab hac hbc, card_filter, sum_insert, sum_insert,
    sum_singleton, ea, eb, ec]
  · by_cases h₁ : G.Adj a b <;> by_cases h₂ : G.Adj a c <;> by_cases h₃ : G.Adj b c <;>
      simp [h₁, h₂, h₃, insert_subset_iff, G.adj_comm b a, G.adj_comm c a, G.adj_comm c b]
  · simp [hbc]
  · simp [hab, hac]

/-- Summing `k.choose 2` over all triples, where `k` is the number of edges a triple spans,
gives `∑ v, (G.degree v).choose 2`: both count the pairs of edges that share a vertex. -/
theorem sum_powersetCard_three_card_edgeFinset_inter_sym2_choose_two :
    ∑ t ∈ univ.powersetCard 3, (#(G.edgeFinset ∩ t.sym2)).choose 2 =
      ∑ v, (G.degree v).choose 2 := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset V)) (t := univ.powersetCard 3)
    (r := fun v t => v ∈ t ∧ t.erase v ⊆ G.neighborFinset v)
  simp only [bipartiteAbove, bipartiteBelow, card_filter_erase_subset_neighborFinset] at h
  rw [h]
  refine sum_congr rfl fun t ht => ?_
  rw [← card_filter_erase_subset_neighborFinset_of_card_eq_three G (mem_powersetCard.mp ht).2]
  congr 1
  ext v
  simp

/-- The odd-triple count for a single triple: if it spans `k` edges, then
`[k odd] + 2 * k.choose 2 = k + 4 * [k = 3]`, and `k = 3` exactly when it is a triangle of `G`. -/
private theorem odd_add_two_mul_choose_two_of_card_eq_three {t : Finset V} (ht : #t = 3) :
    (if Odd #(G.edgeFinset ∩ t.sym2) then 1 else 0) + 2 * (#(G.edgeFinset ∩ t.sym2)).choose 2 =
      #(G.edgeFinset ∩ t.sym2) + 4 * (if G.IsNClique 3 t then 1 else 0) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht
  rw [card_edgeFinset_inter_sym2_triple hab hac hbc]
  by_cases h₁ : G.Adj a b <;> by_cases h₂ : G.Adj a c <;> by_cases h₃ : G.Adj b c <;>
    simp [h₁, h₂, h₃, Nat.odd_iff, is3Clique_triple_iff]

/-- **Odd-triple count.** The number of triples spanning an odd number of edges of `G`,
plus twice the number of pairs of edges at a common vertex, is `card V - 2` times the number
of edges plus four times the number of triangles of `G`. -/
theorem card_oddTripleFinset_add_two_mul_sum_degree_choose_two :
    #G.oddTripleFinset + 2 * ∑ v, (G.degree v).choose 2 =
      (Fintype.card V - 2) * #G.edgeFinset + 4 * #(G.cliqueFinset 3) := by
  have hclique : G.cliqueFinset 3 =
      {t ∈ (univ : Finset V).powersetCard 3 | G.IsNClique 3 t} := by
    ext t
    simp only [mem_cliqueFinset_iff, mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨fun h => ⟨h.card_eq, h⟩, And.right⟩
  -- Express both sides as a single sum over all triples to apply the pointwise identity.
  rw [← sum_powersetCard_three_card_edgeFinset_inter_sym2_univ,
    ← sum_powersetCard_three_card_edgeFinset_inter_sym2_choose_two, hclique, oddTripleFinset,
    card_filter, card_filter, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun t ht =>
    odd_add_two_mul_choose_two_of_card_eq_three G (mem_powersetCard.mp ht).2

variable {G} in
/-- The odd-triple count of a triangle-free graph, for instance a bipartite one. -/
theorem CliqueFree.card_oddTripleFinset_add_two_mul_sum_degree_choose_two
    (hG : G.CliqueFree 3) :
    #G.oddTripleFinset + 2 * ∑ v, (G.degree v).choose 2 =
      (Fintype.card V - 2) * #G.edgeFinset := by
  rw [G.card_oddTripleFinset_add_two_mul_sum_degree_choose_two, hG.cliqueFinset, card_empty,
    mul_zero, add_zero]

end DecidableEq

section LinearOrder

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- On a finite linear order, strictly increasing triples `(u, v, w)` with odd edge parity around
the triangle correspond bijectively to `3`-element subsets of `V` spanning an odd number of edges
in `G`. -/
theorem card_filter_lt_xor_adj_triple_eq_card_powersetCard_three_odd :
    #{t : V × V × V | t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
        Xor (G.Adj t.1 t.2.1) (Xor (G.Adj t.2.1 t.2.2) (G.Adj t.2.2 t.1))} =
      #{s ∈ (univ : Finset V).powersetCard 3 |
        Odd #{e ∈ G.edgeFinset | e.toFinset ⊆ s}} := by
  have hfinset : {s ∈ (univ : Finset V).powersetCard 3 |
      Odd #{e ∈ G.edgeFinset | e.toFinset ⊆ s}} = G.oddTripleFinset := by
    simp only [oddTripleFinset, filter_edgeFinset_toFinset_subset]
  rw [hfinset]
  refine card_bij
    (fun t ht =>
      (Set.powersetCard.ofLtTriple ⟨t, (mem_filter.mp ht).2.1, (mem_filter.mp ht).2.2.1⟩).val)
    (fun t ht => ?_) (fun _ _ _ _ heq => ?_) (fun s hs => ?_)
  · obtain ⟨-, h₁, h₂, hxor⟩ := mem_filter.mp ht
    rw [Set.powersetCard.val_ofLtTriple, triple_mem_oddTripleFinset_iff,
      xor_comm (G.Adj t.1 t.2.2), G.adj_comm t.1 t.2.2]
    exact hxor
  · exact congrArg Subtype.val
      (Set.powersetCard.ofLtTriple.injective (Subtype.ext heq))
  · let u := Set.powersetCard.ofLtTriple.symm ⟨s, (mem_oddTripleFinset.mp hs).1⟩
    have hval : (Set.powersetCard.ofLtTriple u).val = s :=
      congrArg Subtype.val (Set.powersetCard.ofLtTriple.apply_symm_apply _)
    refine ⟨u.val, mem_filter.mpr ⟨mem_univ _, u.property.1, u.property.2, ?_⟩, hval⟩
    have hmem : (Set.powersetCard.ofLtTriple u).val ∈ G.oddTripleFinset := hval.symm ▸ hs
    rwa [Set.powersetCard.val_ofLtTriple, triple_mem_oddTripleFinset_iff,
      xor_comm (G.Adj u.val.1 u.val.2.2), G.adj_comm u.val.1 u.val.2.2] at hmem

end LinearOrder

end SimpleGraph
