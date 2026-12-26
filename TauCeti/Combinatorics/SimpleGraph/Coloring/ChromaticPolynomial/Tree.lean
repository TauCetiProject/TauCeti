/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Pendant
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# The chromatic polynomial of trees

By induction on the number of vertices, using the pendant-removal formula, a tree on `n`
vertices has chromatic polynomial `P = X (X - 1) ^ (n - 1)`.

## Main results

* `SimpleGraph.IsTree.chromaticPolynomial_eq`: a tree has `P = X * (X - 1) ^ (Nat.card V - 1)`.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993, Chapter 9,
  pp. 64–65, and Corollary 9.4, p. 65.

The colouring count for a tree by removal of a leaf (`IsTree.chromaticPolynomial_eq`) follows
the corresponding result in B. Braams,
`lean-ASGT`, file `ASGT/GraphPolynomials/Chromatic.lean`
(<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Polynomial

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Trees.** A tree on `n` vertices has chromatic polynomial `X * (X - 1) ^ (n - 1)`. -/
theorem IsTree.chromaticPolynomial_eq [Fintype G.edgeSet] (hG : G.IsTree) :
    G.chromaticPolynomial = X * (X - 1) ^ (Nat.card V - 1) := by
  have : Finite V := hG.connected.preconnected.finite_support_iff_finite.1
    (finite_edgeSet_iff_finite_support.1 (Set.toFinite _))
  have := hG.connected.nonempty
  obtain ⟨n, hn⟩ : ∃ n, Nat.card V = n + 1 := Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  rw [hn, Nat.add_sub_cancel]
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := (Nat.card_eq_one_iff_unique.1 hn).1
    obtain rfl : G = ⊥ := Subsingleton.elim _ _
    rw [chromaticPolynomial_bot, hn, pow_zero, mul_one, zero_add, pow_one]
  | succ n ih =>
    classical
    have := Fintype.ofFinite V
    have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨x, hx⟩ := hG.exists_vert_degree_one_of_nontrivial
    obtain ⟨y, hxy, hy⟩ := degree_eq_one_iff_existsUnique_adj.1 hx
    have hG' : (G.induce {x}ᶜ).IsTree := hG.induce_compl_singleton_of_degree_eq_one hx
    have hcard : Nat.card ({x}ᶜ : Set V) = n + 1 := by
      rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, hn, Nat.add_sub_cancel]
    have := Fintype.ofFinite (G.induce {x}ᶜ).edgeSet
    rw [chromaticPolynomial_eq_sub_one_mul_of_forall_adj_eq hxy fun z hz ↦ hy z hz,
      ih hG' inferInstance hG'.connected.nonempty hcard, pow_succ]
    ring

end SimpleGraph
