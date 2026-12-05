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
form a two-graph (Brouwer–Haemers, *Spectra of Graphs*, §10.2).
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
