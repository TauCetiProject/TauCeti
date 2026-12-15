/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.Polynomial
public import TauCeti.Combinatorics.SimpleGraph.PathTree.RootDeletion

import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Godsil's identity for the path tree

Let `T` be the path tree of a graph `G` on a finite vertex type at a vertex `u`, and let
`T - u` be `T` with its root deleted. Godsil's identity says that
`μ(G - u) μ(T) = μ(G) μ(T - u)` for the matching polynomial `μ`, that is,
`μ(G - u) / μ(G) = μ(T - u) / μ(T)`. It holds for every graph, connected or not, and it is what
lets statements about the roots of the matching polynomial of a general graph be deduced from
statements about trees, whose matching polynomials are characteristic polynomials of their
adjacency matrices.

## Main results

* `SimpleGraph.matchingPolynomial_induce_mul_pathTree`: Godsil's identity
  `μ(G - u) μ(T) = μ(G) μ(T - u)`.

The proof is by induction on the number of vertices. Deleting the root of `T` leaves the
disjoint union of the branches at the neighbours `w` of `u`, each a copy of the path tree of
`G - u` at `w` (`SimpleGraph.pathTreePrependEmbedding`). Comparing the vertex recursion of
`μ(G)` at `u` with that of `μ(T)` at its root, the identity for `G - u` at `w` matches the term
of `w` on one side with the term of the corresponding one-edge path on the other, once the
branches other than that of `w` are split off by multiplicativity.

## References

* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8, Theorem 2.2.
* D. A. Spielman, *Spectral Graph Theory*, Lecture 26 (2018), Theorem 26.5.1 and its proof.
-/

public section

open Polynomial

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) (u : V)

/-- The branch of the path tree at a neighbour `w` of `u` has the matching polynomial of the
path tree of `G - u` at `w`, and with the one-edge path `uw` removed it has the matching
polynomial of that path tree with its root removed. -/
private theorem matchingPolynomial_branch (w : G.neighborSet u) :
    ((G.pathTree u).induce {p | p.2.val.snd = w.val}).matchingPolynomial =
        ((G.induce ({u}ᶜ : Set V)).pathTree
          ⟨w, G.neighborSet_subset_compl u w.property⟩).matchingPolynomial ∧
      ((G.pathTree u).induce ({p | p.2.val.snd = w.val} \
          {G.pathTreePrependEmbedding u w ((G.induce ({u}ᶜ : Set V)).pathTreeRoot _)})
          ).matchingPolynomial =
        (((G.induce ({u}ᶜ : Set V)).pathTree ⟨w, G.neighborSet_subset_compl u w.property⟩).induce
          {(G.induce ({u}ᶜ : Set V)).pathTreeRoot _}ᶜ).matchingPolynomial := by
  rw [← G.range_pathTreePrependEmbedding u w, ← Set.image_singleton,
    ← Set.image_compl_eq_range_sdiff_image (G.pathTreePrependEmbedding u w).injective]
  exact ⟨(matchingPolynomial_congr (G.pathTreePrependEmbedding u w).isoInduceRange).symm,
    (matchingPolynomial_congr ((G.pathTreePrependEmbedding u w).isoInduceImage _)).symm⟩

/-- Deleting the root of the path tree, with or without the one-edge path `uw`, splits off the
branch of `w` from the same remaining part: the matching polynomials of the path tree of `G - u`
at `w`, and of that path tree with its root deleted, are multiplied by the same polynomial. -/
private theorem exists_matchingPolynomial_induce_pathTree_eq_mul [Finite V]
    (w : G.neighborSet u) :
    ∃ c : ℤ[X],
      ((G.pathTree u).induce {G.pathTreeRoot u}ᶜ).matchingPolynomial =
          ((G.induce ({u}ᶜ : Set V)).pathTree
            ⟨w, G.neighborSet_subset_compl u w.property⟩).matchingPolynomial * c ∧
        ((G.pathTree u).induce {G.pathTreeRoot u,
          G.pathTreePrependEmbedding u w ((G.induce ({u}ᶜ : Set V)).pathTreeRoot _)}ᶜ
          ).matchingPolynomial =
          (((G.induce ({u}ᶜ : Set V)).pathTree
            ⟨w, G.neighborSet_subset_compl u w.property⟩).induce
              {(G.induce ({u}ᶜ : Set V)).pathTreeRoot _}ᶜ).matchingPolynomial * c := by
  classical
  have := Fintype.ofFinite V
  set r := G.pathTreeRoot u
  set p := G.pathTreePrependEmbedding u w ((G.induce ({u}ᶜ : Set V)).pathTreeRoot _)
  -- The branch `S` of `w` and the union `C` of the other branches.
  set S : Set (Σ v, G.Path u v) := {p | p.2.val.snd = w.val}
  set C : Set (Σ v, G.Path u v) := {r}ᶜ \ S
  have hrS : r ∉ S := fun h ↦
    ((G.mem_neighborSet u w).1 w.property).ne ((G.snd_pathTreeRoot u).symm.trans h)
  have hSr : S ⊆ {r}ᶜ := fun q hq h ↦ hrS (Set.mem_singleton_iff.1 h ▸ hq)
  have hpS : p ∈ S := (G.range_pathTreePrependEmbedding u w).subset (Set.mem_range_self _)
  -- No edge joins the branch of `w` to another branch.
  have hcross (t : Set (Σ v, G.Path u v)) (ht : t ⊆ S) :
      ∀ a ∈ t, ∀ b ∈ C, ¬(G.pathTree u).Adj a b := by
    intro a ha b hb hab
    have har : a ≠ r := by
      rintro rfl
      exact hrS (ht ha)
    exact hb.2 ((snd_eq_of_pathTree_adj hab har hb.1).symm.trans (ht ha))
  have hC : ({r, p}ᶜ : Set (Σ v, G.Path u v)) \ (S \ {p}) = C := by
    ext q
    simp only [C, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hq, hqS⟩
      exact ⟨fun h ↦ hq (.inl h), fun h ↦ hqS ⟨h, fun h' ↦ hq (.inr h')⟩⟩
    · rintro ⟨hq, hqS⟩
      exact ⟨fun h ↦ h.elim hq fun h ↦ hqS (h ▸ hpS), fun h ↦ hqS h.1⟩
  have hsub : S \ {p} ⊆ {r, p}ᶜ := by
    rintro q ⟨hqS, hq⟩ (h | h)
    · exact hrS (h ▸ hqS)
    · exact hq h
  obtain ⟨h1, h2⟩ := G.matchingPolynomial_branch u w
  refine ⟨((G.pathTree u).induce C).matchingPolynomial, ?_, ?_⟩
  · rw [← h1, (G.pathTree u).matchingPolynomial_induce_eq_mul_induce_sdiff hSr
      (hcross S subset_rfl)]
  · rw [← h2, (G.pathTree u).matchingPolynomial_induce_eq_mul_induce_sdiff hsub
      (by rw [hC]; exact hcross _ Set.sdiff_subset), hC]

/-- The vertices of `G - u` other than a neighbour `w` of `u` are, in `V`, the vertices other
than `u` and `w`: deleting `w` from `G - u` is deleting both `u` and `w` from `G`. -/
private theorem image_val_compl_singleton (w : G.neighborSet u) :
    Subtype.val '' ({⟨w, G.neighborSet_subset_compl u w.property⟩}ᶜ : Set ({u}ᶜ : Set V)) =
      ({u, w.val}ᶜ : Set V) := by
  ext x
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
    not_or]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, fun h ↦ hy (Subtype.ext h)⟩
  · rintro ⟨hxu, hxw⟩
    exact ⟨⟨x, hxu⟩, fun h ↦ hxw (congrArg Subtype.val h), rfl⟩

/-- **Godsil's identity.** For a graph `G` on a finite vertex type, a vertex `u` and the path
tree `T` of `G` at `u`, `μ(G - u) μ(T) = μ(G) μ(T - u)`, where `T - u` deletes the root of `T`.
No connectedness is needed. -/
theorem matchingPolynomial_induce_mul_pathTree [Finite V] :
    (G.induce ({u}ᶜ : Set V)).matchingPolynomial * (G.pathTree u).matchingPolynomial =
      G.matchingPolynomial *
        ((G.pathTree u).induce {G.pathTreeRoot u}ᶜ).matchingPolynomial := by
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  classical
  have := Fintype.ofFinite V
  have hcard : Nat.card ({u}ᶜ : Set V) < n := by
    rw [← hn, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton]
    have : 0 < Nat.card V := Nat.card_pos_iff.2 ⟨⟨u⟩, inferInstance⟩
    omega
  -- The neighbours of the root of the path tree are the one-edge paths `uw`.
  have hroot (p : (G.pathTree u).neighborSet (G.pathTreeRoot u)) :
      ∃ h : G.Adj u p.val.1, p.val.2.val = Walk.cons h Walk.nil :=
    pathTree_adj_root.1 p.property
  let e : (G.pathTree u).neighborSet (G.pathTreeRoot u) ≃ G.neighborSet u :=
    Equiv.ofBijective (fun p ↦ ⟨p.val.1, (hroot p).1⟩)
      ⟨fun p q h ↦ G.pathTree_neighbor_end_injective u _ (congrArg Subtype.val h), fun w ↦ by
        have h : G.Adj u w := (G.mem_neighborSet u w).1 w.property
        have hpath : (Walk.cons h Walk.nil).IsPath := by simp [h.ne]
        exact ⟨⟨⟨w, ⟨_, hpath⟩⟩, pathTree_adj_root.2 ⟨h, rfl⟩⟩, rfl⟩⟩
  have hterm (p : (G.pathTree u).neighborSet (G.pathTreeRoot u)) :
      (G.induce ({u}ᶜ : Set V)).matchingPolynomial *
        ((G.pathTree u).induce {G.pathTreeRoot u, p.val}ᶜ).matchingPolynomial =
      (G.induce ({u, (e p).val}ᶜ : Set V)).matchingPolynomial *
        ((G.pathTree u).induce {G.pathTreeRoot u}ᶜ).matchingPolynomial := by
    obtain ⟨h, hp⟩ := hroot p
    have hφ : G.pathTreePrependEmbedding u (e p)
        ((G.induce ({u}ᶜ : Set V)).pathTreeRoot _) = p.val :=
      G.pathTreePrependEmbedding_pathTreeRoot u h hp
    obtain ⟨c, hc, hc'⟩ := G.exists_matchingPolynomial_induce_pathTree_eq_mul u (e p)
    rw [hφ] at hc'
    rw [hc, hc', ← G.image_val_compl_singleton u (e p), ← matchingPolynomial_induce_induce]
    -- Godsil's identity for `G - u` at `w`, a graph with fewer vertices.
    linear_combination -c * ih _ hcard (G.induce ({u}ᶜ : Set V)) _ rfl
  rw [matchingPolynomial_eq_X_mul_sub_sum (G.pathTree u) (G.pathTreeRoot u),
    matchingPolynomial_eq_X_mul_sub_sum G u, mul_sub, Finset.mul_sum,
    Finset.sum_congr rfl fun p _ ↦ hterm p, ← Finset.sum_mul,
    Fintype.sum_equiv e _ (fun w ↦ (G.induce ({u, w.val}ᶜ : Set V)).matchingPolynomial)
      fun _ ↦ rfl]
  ring

end SimpleGraph
