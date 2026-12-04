/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.Polynomial
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Tactic.LinearCombination

/-!
# Edge deletion for the matching polynomial

Deleting an edge partitions the matchings into those avoiding the edge and those containing it.
The latter contribute the negative matching polynomial of the graph with both endpoints removed.
Thus `matchingPolynomial_eq_deleteEdges_sub` computes the change in the matching polynomial when
one edge is deleted. The vertex-deletion recurrence supplies the identity by comparing the
recurrences at one endpoint before and after edge deletion.

## References

* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8,
  Theorem 2.1(b).
-/

public section

open Polynomial

namespace SimpleGraph

variable {V : Type*}

/-- The edge-deletion recurrence for the matching polynomial: deleting an edge adds the matching
polynomial of the graph with both endpoints removed. -/
theorem matchingPolynomial_eq_deleteEdges_sub [Finite V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) :
    G.matchingPolynomial = (G.deleteEdges {s(u, v)}).matchingPolynomial -
      (G.induce ({u, v}ᶜ : Set V)).matchingPolynomial := by
  classical
  let := Fintype.ofFinite V
  let D := G.deleteEdges {s(u, v)}
  have hind (s : Set V) (hs : u ∉ s) : D.induce s = G.induce s := by
    ext a b
    simp only [D, induce_adj, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    have ha : (a : V) ≠ u := fun h ↦ hs (h ▸ a.property)
    have hb : (b : V) ≠ u := fun h ↦ hs (h ▸ b.property)
    tauto
  have hrec (H : SimpleGraph V) :
      H.matchingPolynomial = X * (H.induce ({u}ᶜ : Set V)).matchingPolynomial -
        ∑ w : V, if H.Adj u w then (H.induce ({u, w}ᶜ : Set V)).matchingPolynomial else 0 := by
    have h := H.matchingPolynomial_eq_X_mul_sub_sum u
    rw [← finsum_eq_sum_of_fintype] at h
    rw [finsum_set_coe_eq_finsum_mem (f := fun w : V ↦
      (H.induce ({u, w}ᶜ : Set V)).matchingPolynomial) (H.neighborSet u)] at h
    simp only [finsum_eq_if, finsum_eq_sum_of_fintype, mem_neighborSet] at h
    exact h
  have hD := hrec D
  rw [hind _ (by simp)] at hD
  have hindPair (w : V) := hind ({u, w}ᶜ : Set V) (by simp)
  simp_rw [hindPair] at hD
  have hsplit (w : V) :
      (if G.Adj u w then (G.induce ({u, w}ᶜ : Set V)).matchingPolynomial else 0) =
        (if D.Adj u w then (G.induce ({u, w}ᶜ : Set V)).matchingPolynomial else 0) +
          (if w = v then (G.induce ({u, w}ᶜ : Set V)).matchingPolynomial else 0) := by
    by_cases hw : w = v
    · subst w
      simp [D, deleteEdges_adj, huv]
    · simp [D, deleteEdges_adj, hw, huv.ne]
  have hG := hrec G
  simp_rw [hsplit] at hG
  rw [Finset.sum_add_distrib] at hG
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hG
  linear_combination hG - hD

end SimpleGraph
