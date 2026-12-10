/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Algebra.Order.Group.Action.End
public import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Transitive.Hom

/-!
# The clique–coclique bound

For a finite vertex-transitive graph, the product of its independence number and clique
number is at most the number of vertices
(`SimpleGraph.indepNum_mul_cliqueNum_le_of_isPretransitive`).
The per-set bound `SimpleGraph.card_mul_card_le_of_isPretransitive` gives the same
estimate for any independent set and clique, without requiring either to be maximum. It is the
case of a complete source graph in the no-homomorphism lemma
`SimpleGraph.card_mul_card_le_indepNum_mul_card_of_hom`.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- In a finite vertex-transitive graph, the product of the sizes of an independent set `s`
and a clique `t` is at most the number of vertices. -/
theorem card_mul_card_le_of_isPretransitive [Finite V]
    (hG : MulAction.IsPretransitive (G ≃g G) V)
    {s t : Finset V} (hs : G.IsIndepSet (s : Set V)) (ht : G.IsClique (t : Set V)) :
    s.card * t.card ≤ Nat.card V := by
  classical
  have := Fintype.ofFinite V
  -- The clique `t` induces a complete graph, whose cocliques have at most one vertex.
  have hα : (G.induce (t : Set V)).indepNum ≤ 1 := by
    obtain ⟨u, hu⟩ := (G.induce (t : Set V)).exists_isNIndepSet_indepNum
    rw [← hu.card_eq, Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    exact hu.isIndepSet ha hb hab (ht a.property b.property (Subtype.coe_ne_coe.mpr hab))
  -- Apply the no-homomorphism bound to the inclusion of the clique and the coclique `s`.
  have h := card_mul_card_le_indepNum_mul_card_of_hom
    (isVertexTransitive_iff_isPretransitive.mpr hG) (Embedding.induce (t : Set V)).toHom hs
  rw [Fintype.card_eq_nat_card (α := (t : Set V)), Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
  rw [Nat.card_eq_fintype_card, mul_comm]
  exact h.trans (by simpa using Nat.mul_le_mul_right (Fintype.card V) hα)

/-- In a finite vertex-transitive graph, the product of the independence number and clique
number is at most `Fintype.card V` (the clique–coclique bound; see Godsil–Royle, §7.2). -/
theorem indepNum_mul_cliqueNum_le_of_isPretransitive [Fintype V]
    (hG : MulAction.IsPretransitive (G ≃g G) V) :
    G.indepNum * G.cliqueNum ≤ Fintype.card V := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨t, ht⟩ := G.exists_isNClique_cliqueNum
  rw [← hs.card_eq, ← ht.card_eq, ← Nat.card_eq_fintype_card]
  exact card_mul_card_le_of_isPretransitive hG hs.isIndepSet ht.isClique

end SimpleGraph
