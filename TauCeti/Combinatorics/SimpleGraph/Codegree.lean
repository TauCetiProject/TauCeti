/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Sums of codegrees

The codegree of two vertices `u` and `v` of a finite graph is the number
`#(G.neighborFinset u ∩ G.neighborFinset v)` of their common neighbours; for `u = v` it is the
degree of `u`. This file proves the two exact double-counting identities for codegrees over all
ordered pairs of vertices, the diagonal included:

* `SimpleGraph.sum_sum_card_inter_neighborFinset`: the codegrees sum to `∑ x, (deg x) ^ 2`, since
  both count the triples `u ~ x ~ v`; more generally
  `SimpleGraph.sum_sq_card_filter_adj_eq_sum_sum_card_inter_neighborFinset` sums the codegrees over
  the pairs of a vertex set `s` as the sum of the squared numbers of neighbours in `s`, whose
  first moment is the degree sum over `s` (`SimpleGraph.sum_card_filter_adj_eq_sum_degree`);
* `SimpleGraph.card_hom_cycleGraph_four_eq_sum_sum_sq_card_inter_neighborFinset`: the squared
  codegrees sum to the number of homomorphisms from the `4`-cycle, since a closed walk
  `a ~ b ~ c ~ d ~ a` is a pair `(a, c)` together with two common neighbours `b` and `d`.

Together with the degree sum these identities relate the codegrees to the edge density and the
`4`-cycle density, which is how the codegree condition enters the equivalence of quasirandom
properties of Chung, Graham and Wilson.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, proof of Theorem 3.1.1.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The codegree of `u` and `v` counts the vertices `x` adjacent to both, written as a sum of
products of adjacency indicators. -/
theorem card_inter_neighborFinset_eq_sum (u v : V) :
    #(G.neighborFinset u ∩ G.neighborFinset v) =
      ∑ x, (if G.Adj u x then 1 else 0) * (if G.Adj v x then 1 else 0) := by
  rw [neighborFinset_eq_filter, neighborFinset_eq_filter, ← filter_and, card_filter]
  simp_rw [ite_zero_mul_ite_zero, mul_one]

omit [DecidableEq V] in
/-- The numbers of neighbours in a vertex set `s`, summed over all vertices, add up to the sum of
the degrees over `s`: both count the pairs `(x, y)` with `y ∈ s` and `x ~ y`. -/
theorem sum_card_filter_adj_eq_sum_degree (s : Finset V) :
    ∑ x, #{y ∈ s | G.Adj x y} = ∑ y ∈ s, G.degree y := by
  simpa only [bipartiteAbove, bipartiteBelow, G.adj_comm, ← neighborFinset_eq_filter,
    card_neighborFinset_eq_degree] using
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := s) G.Adj

/-- The squared numbers of neighbours in a vertex set `s`, summed over all vertices, add up to the
sum of the codegrees over the ordered pairs of vertices of `s`, the diagonal included: both count
the triples `(u, x, v)` with `u, v ∈ s` and `u ~ x ~ v`. -/
theorem sum_sq_card_filter_adj_eq_sum_sum_card_inter_neighborFinset (s : Finset V) :
    ∑ x, #{y ∈ s | G.Adj x y} ^ 2 =
      ∑ u ∈ s, ∑ v ∈ s, #(G.neighborFinset u ∩ G.neighborFinset v) := by
  simp_rw [card_inter_neighborFinset_eq_sum, card_filter, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ sum_congr rfl fun x _ ↦ ?_
  simp only [G.adj_comm x u, G.adj_comm x v]

/-- The codegrees of all ordered pairs of vertices sum to the sum of the squared degrees: both
count the triples `(u, x, v)` with `u ~ x ~ v`. -/
theorem sum_sum_card_inter_neighborFinset :
    ∑ u, ∑ v, #(G.neighborFinset u ∩ G.neighborFinset v) = ∑ x, G.degree x ^ 2 := by
  rw [← G.sum_sq_card_filter_adj_eq_sum_sum_card_inter_neighborFinset univ]
  simp_rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

/-- **Homomorphisms of the `4`-cycle and codegrees.** The number of homomorphisms from the
`4`-cycle to `G`, that is of closed walks `a ~ b ~ c ~ d ~ a`, is the sum of the squared
codegrees over all ordered pairs `(a, c)`. -/
theorem card_hom_cycleGraph_four_eq_sum_sum_sq_card_inter_neighborFinset :
    Nat.card (cycleGraph 4 →g G) = ∑ u, ∑ v, #(G.neighborFinset u ∩ G.neighborFinset v) ^ 2 := by
  have hP (ψ : Fin 4 → V) : (∀ a b, (cycleGraph 4).Adj a b → G.Adj (ψ a) (ψ b)) ↔
      G.Adj (ψ 0) (ψ 1) ∧ G.Adj (ψ 1) (ψ 2) ∧ G.Adj (ψ 2) (ψ 3) ∧ G.Adj (ψ 3) (ψ 0) := by
    refine ⟨fun h ↦ ⟨h 0 1 (by decide), h 1 2 (by decide), h 2 3 (by decide), h 3 0 (by decide)⟩,
      fun ⟨h01, h12, h23, h30⟩ a b hab ↦ ?_⟩
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | assumption | exact Adj.symm ‹_›
  -- a map `Fin 4 → V` is the quadruple of its values
  let e : (Fin 4 → V) ≃ V × V × V × V :=
    { toFun := fun ψ ↦ (ψ 0, ψ 1, ψ 2, ψ 3)
      invFun := fun q ↦ ![q.1, q.2.1, q.2.2.1, q.2.2.2]
      left_inv := fun ψ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [card_hom_eq_card_adjPreservingMaps, Nat.card_eq_fintype_card,
    Fintype.card_congr ((Equiv.subtypeEquivRight hP).trans
      (e.subtypeEquiv (q := fun q ↦ G.Adj q.1 q.2.1 ∧ G.Adj q.2.1 q.2.2.1 ∧
        G.Adj q.2.2.1 q.2.2.2 ∧ G.Adj q.2.2.2 q.1) fun _ ↦ Iff.rfl)),
    Fintype.card_subtype, card_filter]
  simp_rw [Fintype.sum_prod_type, card_inter_neighborFinset_eq_sum, sq, sum_mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun d _ ↦ ?_
  by_cases hab : G.Adj a b <;> by_cases hbc : G.Adj b c <;> by_cases hcd : G.Adj c d <;>
    by_cases hda : G.Adj d a <;> simp [hab, hbc, hcd, hda, G.adj_comm c b, G.adj_comm a d]

end SimpleGraph
