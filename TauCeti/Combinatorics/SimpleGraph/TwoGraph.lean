/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Ring.Nat
public import TauCeti.Combinatorics.SimpleGraph.OddTriple

/-!
# Two-graphs

`TauCeti.IsTwoGraph` is the four-point parity condition on a set of triples, and
`TauCeti.IsRegularTwoGraph Δ a` says that every pair of distinct points lies in exactly `a`
members of `Δ`.
`SimpleGraph.isTwoGraph_oddTripleSet` applies the edge-incidence count in
`SimpleGraph.sum_powersetCard_ncard_edgeSet_inter_sym2` to show that the odd triples of any graph
form a two-graph (Brouwer–Haemers, *Spectra of Graphs*, §10.2). The four-point condition
determines all coherent triples from those through any fixed vertex. Conversely, every two-graph
is realized by a graph. Prescribing an isolated vertex gives a unique realization whose edges
correspond to the coherent triples through that vertex (ibid., pp. 148–149).
-/

public section

namespace TauCeti

variable {V : Type*}

/-- A two-graph is a set `Δ` of three-element vertex sets such that every four-element vertex
set contains an even number of members of `Δ`. -/
def IsTwoGraph (Δ : Set (Finset V)) : Prop :=
  (∀ t ∈ Δ, t.card = 3) ∧
    ∀ s : Finset V, s.card = 4 → Even {t | t ⊆ s ∧ t ∈ Δ}.ncard

/-- A set `Δ` is a two-graph exactly when all its members are triples and every
four-element set contains an even number of members of `Δ`. -/
@[simp]
theorem isTwoGraph_iff {Δ : Set (Finset V)} :
    IsTwoGraph Δ ↔ (∀ t ∈ Δ, t.card = 3) ∧
      ∀ s : Finset V, s.card = 4 → Even {t | t ⊆ s ∧ t ∈ Δ}.ncard :=
  Iff.rfl

/-- A set `Δ` of vertex sets is **regular of degree `a`** when every pair of distinct points lies
in exactly `a` members of `Δ`. For a two-graph `Δ` this is a regular two-graph. The condition is
meant for a finite vertex type: `Set.ncard` is `0` on an infinite set. -/
def IsRegularTwoGraph (Δ : Set (Finset V)) (a : ℕ) : Prop :=
  ∀ x y : V, x ≠ y → {t ∈ Δ | x ∈ t ∧ y ∈ t}.ncard = a

/-- A set `Δ` is regular of degree `a` exactly when every pair of distinct points lies in
exactly `a` members of `Δ`. -/
theorem isRegularTwoGraph_iff {Δ : Set (Finset V)} {a : ℕ} :
    IsRegularTwoGraph Δ a ↔ ∀ x y : V, x ≠ y → {t ∈ Δ | x ∈ t ∧ y ∈ t}.ncard = a :=
  Iff.rfl

namespace IsTwoGraph

open Finset

variable {Δ Γ : Set (Finset V)}

/-- A triple avoiding a fixed vertex is coherent exactly when an odd number of the other
triples on the same four vertices are coherent. -/
theorem mem_iff_odd_ncard [DecidableEq V] (hΔ : IsTwoGraph Δ) {t : Finset V}
    (ht : t.card = 3) {o : V} (ho : o ∉ t) :
    t ∈ Δ ↔ Odd {u : Finset V | u ⊆ insert o t ∧ o ∈ u ∧ u ∈ Δ}.ncard := by
  classical
  obtain ⟨hcard, hparity⟩ := isTwoGraph_iff.mp hΔ
  let s := insert o t
  let rooted : Set (Finset V) := {u | u ⊆ s ∧ o ∈ u ∧ u ∈ Δ}
  have hfinite : rooted.Finite :=
    s.powerset.finite_toSet.subset fun u hu => mem_powerset.mpr hu.1
  have heven := hparity s (by simp [s, ho, ht])
  have hface {u : Finset V} (hu : u ⊆ s) (hcoh : u ∈ Δ) (h : o ∉ u) : u = t :=
    eq_of_subset_of_card_le ((subset_insert_iff_of_notMem h).mp hu)
      (by rw [ht, hcard u hcoh])
  by_cases h : t ∈ Δ
  · have heq : {u | u ⊆ s ∧ u ∈ Δ} = insert t rooted := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, rooted]
      grind [Finset.subset_insert]
    rw [heq, Set.even_card_insert_iff (by simp [rooted, ho]) hfinite] at heven
    exact iff_of_true h heven
  · have heq : {u | u ⊆ s ∧ u ∈ Δ} = rooted := by
      ext u
      simp only [rooted, Set.mem_ofPred_eq]
      grind only
    rw [heq] at heven
    exact iff_of_false h (Nat.not_odd_iff_even.mpr heven)

/-- A two-graph is determined by the coherent triples through any fixed vertex. -/
theorem eq_of_triple_mem_iff [DecidableEq V] (hΔ : IsTwoGraph Δ) (hΓ : IsTwoGraph Γ)
    (o : V) (h : ∀ a b, {o, a, b} ∈ Δ ↔ {o, a, b} ∈ Γ) : Δ = Γ := by
  have hcardΔ := (isTwoGraph_iff.mp hΔ).1
  have hcardΓ := (isTwoGraph_iff.mp hΓ).1
  have rooted {t : Finset V} (ho : o ∈ t) (ht : t.card = 3) : t ∈ Δ ↔ t ∈ Γ := by
    obtain ⟨a, b, _, hab⟩ := card_eq_two.mp (by rw [card_erase_of_mem ho, ht] :
      (t.erase o).card = 2)
    simpa only [← hab, insert_erase ho] using h a b
  ext t
  by_cases ht : t.card = 3
  · by_cases ho : o ∈ t
    · exact rooted ho ht
    rw [hΔ.mem_iff_odd_ncard ht ho, hΓ.mem_iff_odd_ncard ht ho]
    suffices heq : {u : Finset V | u ⊆ insert o t ∧ o ∈ u ∧ u ∈ Δ} =
        {u : Finset V | u ⊆ insert o t ∧ o ∈ u ∧ u ∈ Γ} by rw [heq]
    ext u
    simp only [Set.mem_ofPred_eq]
    grind only
  · exact iff_of_false (fun h => ht (hcardΔ t h)) (fun h => ht (hcardΓ t h))

end IsTwoGraph

end TauCeti

namespace SimpleGraph

variable {V : Type*}

/-- The odd triples of `G` form a two-graph. -/
theorem isTwoGraph_oddTripleSet (G : SimpleGraph V) : TauCeti.IsTwoGraph G.oddTripleSet := by
  classical
  refine TauCeti.isTwoGraph_iff.mpr ⟨fun _ ht => (mem_oddTripleSet.mp ht).1, ?_⟩
  intro s hs
  let edgeCount (t : Finset V) := (G.edgeSet ∩ (t : Set V).sym2).ncard
  let triples := s.powersetCard 3
  have hcoe : {t | t ⊆ s ∧ t ∈ G.oddTripleSet} =
      (↑(triples.filter (fun t => Odd (edgeCount t))) : Set (Finset V)) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
      triples, edgeCount, mem_oddTripleSet, and_assoc]
  have hsum : ∑ t ∈ triples, edgeCount t = 2 * edgeCount s := by
    simpa only [edgeCount, triples, hs, Nat.reduceSub, Nat.choose_one_right] using
      G.sum_powersetCard_ncard_edgeSet_inter_sym2 s (k := 3) (by decide)
  rw [hcoe, Set.ncard_coe_finset, ← Finset.even_sum_iff_even_card_odd, hsum]
  exact even_two_mul _

end SimpleGraph

namespace TauCeti.IsTwoGraph

open Finset

variable {V : Type*} {Δ : Set (Finset V)}

/-- For any prescribed vertex there is a unique graph realizing the two-graph in which
that vertex is isolated. -/
theorem existsUnique_oddTripleSet_eq_and_isIsolated (hΔ : IsTwoGraph Δ) (o : V) :
    ∃! G : SimpleGraph V, G.oddTripleSet = Δ ∧ G.IsIsolated o := by
  classical
  have hpair (a b : V) : ({a, b} : Finset V) ∉ Δ := fun h =>
    (card_le_two (a := a) (b := b)).not_gt (by rw [(isTwoGraph_iff.mp hΔ).1 _ h]; decide)
  let G := SimpleGraph.fromRel fun a b => ({o, a, b} : Finset V) ∈ Δ
  have adj (a b : V) : G.Adj a b ↔ {o, a, b} ∈ Δ := by
    rw [SimpleGraph.fromRel_adj, pair_comm b a, or_self]
    exact and_iff_right_of_imp fun h heq => by
      subst b
      exact hpair o a (by simpa using h)
  have iso (v : V) : ¬G.Adj o v := by simpa [adj] using hpair o v
  refine ⟨G, ⟨G.isTwoGraph_oddTripleSet.eq_of_triple_mem_iff hΔ o ?_, iso⟩, ?_⟩
  · intro a b
    rw [SimpleGraph.triple_mem_oddTripleSet_iff]
    simp [iso, adj, xor_def]
  · rintro H ⟨hH, ho⟩
    ext a b
    rw [adj, ← hH, SimpleGraph.triple_mem_oddTripleSet_iff]
    simp [ho a, ho b]

/-- Every two-graph is the family of odd triples of a graph on the same vertex type. -/
theorem exists_oddTripleSet_eq (hΔ : IsTwoGraph Δ) : ∃ G : SimpleGraph V, G.oddTripleSet = Δ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨⊥, ?_⟩
    ext t
    have ht : t.card ≠ 3 := by simp [Subsingleton.elim t ∅]
    exact iff_of_false (fun h => ht (SimpleGraph.mem_oddTripleSet.mp h).1)
      (fun h => ht ((isTwoGraph_iff.mp hΔ).1 t h))
  · obtain ⟨o⟩ := hV
    obtain ⟨G, ⟨hG, _⟩, _⟩ := hΔ.existsUnique_oddTripleSet_eq_and_isIsolated o
    exact ⟨G, hG⟩

end TauCeti.IsTwoGraph
