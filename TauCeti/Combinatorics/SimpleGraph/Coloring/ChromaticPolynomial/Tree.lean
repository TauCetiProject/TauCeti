/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Basic
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Pendant
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Finite.Sum

/-!
# The chromatic polynomial of disjoint unions and of trees

The chromatic polynomial `P_G` of a finite graph is multiplicative over disjoint unions, and
removing a vertex `x` with exactly one neighbour divides it by `X - 1`: a proper colouring of `G`
is a proper colouring of `G - x` together with a colour for `x` other than the colour of its
neighbour. By induction on the number of vertices, a tree on `n` vertices has
`P = X (X - 1) ^ (n - 1)`.

## Main results

* `SimpleGraph.chromaticPolynomial_sum`: `P_{G ⊕g H} = P_G * P_H`.
* `SimpleGraph.chromaticPolynomial_eq_sub_one_mul_of_forall_adj_eq`: then
  `P_G = (X - 1) * P_{G - x}`.
* `SimpleGraph.IsTree.chromaticPolynomial_eq`: a tree has `P = X * (X - 1) ^ (Nat.card V - 1)`.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press, 1993, Chapter 9,
  pp. 64–65, and Corollary 9.4, p. 65.

The product formula `chromaticPolynomial_sum` and the colouring count for a tree by removal
of a leaf (`IsTree.chromaticPolynomial_eq`) follow the corresponding results in B. Braams,
`lean-ASGT`, file `ASGT/GraphPolynomials/Chromatic.lean`
(<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Polynomial

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {x y : V}

/-- **Disjoint unions.** The chromatic polynomial of a disjoint union of two graphs on finite
vertex types is the product of their chromatic polynomials. -/
@[simp]
theorem chromaticPolynomial_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype G.edgeSet] [Fintype H.edgeSet] [Fintype (G ⊕g H).edgeSet] :
    (G ⊕g H).chromaticPolynomial = G.chromaticPolynomial * H.chromaticPolynomial := by
  refine eq_of_infinite_eval_eq _ _ <| Set.infinite_of_injective_forall_mem Nat.cast_injective
    fun k ↦ ?_
  simp [eval_chromaticPolynomial, Nat.card_congr Coloring.sumEquiv, Nat.card_prod]

/-- **Removing a pendant vertex.** If `y` is the only neighbour of the vertex `x` of a graph on a
finite vertex type, then `P_G = (X - 1) * P_{G - x}`. -/
theorem chromaticPolynomial_eq_sub_one_mul_of_forall_adj_eq [Finite V] [Fintype G.edgeSet]
    [Fintype (G.induce {x}ᶜ).edgeSet] (hxy : G.Adj x y) (hy : ∀ z, G.Adj x z → z = y) :
    G.chromaticPolynomial = (X - 1) * (G.induce {x}ᶜ).chromaticPolynomial := by
  refine eq_of_infinite_eval_eq _ _ <| Set.infinite_of_injective_forall_mem
    (Nat.cast_injective.comp Nat.succ_injective) fun k ↦ ?_
  simp only [Set.mem_ofPred_eq, Function.comp_apply, eval_mul, eval_chromaticPolynomial]
  simp [natCard_coloring_fin_of_forall_adj_eq hxy hy]
  ring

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
    have hG' : (G.induce {x}ᶜ).IsTree :=
      ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hx, hG.isAcyclic.induce _⟩
    have hcard : Nat.card ({x}ᶜ : Set V) = n + 1 := by
      rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, hn, Nat.add_sub_cancel]
    have := Fintype.ofFinite (G.induce {x}ᶜ).edgeSet
    rw [chromaticPolynomial_eq_sub_one_mul_of_forall_adj_eq hxy fun z hz ↦ hy z hz,
      ih hG' inferInstance hG'.connected.nonempty hcard, pow_succ]
    ring

end SimpleGraph
