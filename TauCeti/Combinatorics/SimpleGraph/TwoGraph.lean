/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Combinatorics.SimpleGraph.OddTriple

/-!
# Two-graphs

`SimpleGraph.IsTwoGraph` is the four-point parity condition on a set of triples.
`SimpleGraph.isTwoGraph_oddTriples` applies the edge-incidence count in
`SimpleGraph.sum_powersetCard_ncard_edgeSet_inter_sym2` to show that the odd triples of any graph
form a two-graph (Brouwer–Haemers, *Spectra of Graphs*, §10.2).
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- A two-graph is a set `Δ` of three-element vertex sets such that every four-element vertex
set contains an even number of members of `Δ`. -/
def IsTwoGraph (Δ : Set (Finset V)) : Prop :=
  (∀ t ∈ Δ, t.card = 3) ∧
    ∀ s : Finset V, s.card = 4 → Even {t | t ⊆ s ∧ t ∈ Δ}.ncard

/-- A set of triples is a two-graph exactly when its members have size three and every
four-element set contains an even number of its triples. -/
theorem isTwoGraph_iff (Δ : Set (Finset V)) :
    IsTwoGraph Δ ↔ (∀ t ∈ Δ, t.card = 3) ∧
      ∀ s : Finset V, s.card = 4 → Even {t | t ⊆ s ∧ t ∈ Δ}.ncard := Iff.rfl

/-- The three-element vertex sets spanning an odd number of edges of `G`. -/
def oddTriples (G : SimpleGraph V) : Set (Finset V) :=
  {t | t.card = 3 ∧ Odd (G.edgeSet ∩ (t : Set V).sym2).ncard}

/-- The odd triples of `G` form a two-graph: in any four-element vertex set, each edge is
counted twice across its three-element subsets. -/
theorem isTwoGraph_oddTriples (G : SimpleGraph V) : IsTwoGraph G.oddTriples := by
  classical
  refine ⟨fun _ ht => ht.1, ?_⟩
  intro s hs
  let edgeCount (t : Finset V) := (G.edgeSet ∩ (t : Set V).sym2).ncard
  let triples := s.powersetCard 3
  let oddSubsets := triples.filter (fun t => Odd (edgeCount t))
  have hcoe : {t | t ⊆ s ∧ t ∈ G.oddTriples} = (oddSubsets : Set (Finset V)) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
      triples, oddSubsets, edgeCount, oddTriples, and_assoc]
  have hsum : ∑ t ∈ triples, edgeCount t = 2 * edgeCount s := by
    simpa only [edgeCount, triples, hs, Nat.reduceSub, Nat.choose_one_right] using
      G.sum_powersetCard_ncard_edgeSet_inter_sym2 s (k := 3) (by decide)
  have hparity : (∑ t ∈ triples, if Odd (edgeCount t) then 1 else 0) ≡
      (∑ t ∈ triples, edgeCount t) [MOD 2] := by
    refine Nat.ModEq.sum fun t _ => ?_
    by_cases ht : Odd (edgeCount t)
    · simpa only [ite_eq_left ht, Nat.ModEq, Nat.reduceMod] using (Nat.odd_iff.mp ht).symm
    · have he : Even (edgeCount t) := Nat.not_odd_iff_even.mp ht
      simpa only [ite_eq_right ht, Nat.ModEq, Nat.zero_mod] using (Nat.even_iff.mp he).symm
  rw [Finset.sum_boole, hsum] at hparity
  rw [hcoe, Set.ncard_coe_finset, Nat.even_iff]
  exact hparity.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 _))

end SimpleGraph
