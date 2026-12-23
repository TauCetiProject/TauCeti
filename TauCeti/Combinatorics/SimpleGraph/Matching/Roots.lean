/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.Forest
import TauCeti.Combinatorics.SimpleGraph.PathTree.MatchingPolynomial
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Roots of the matching polynomial

The Heilmann–Lieb theorems for finite simple graphs give real-rootedness
(`SimpleGraph.splits_matchingPolynomial`), interlacing under vertex deletion
(`SimpleGraph.interlaces_sortedRoots_matchingPolynomial_induce_compl_singleton`) and a bound
in terms of the maximum degree (`SimpleGraph.norm_le_of_isRoot_matchingPolynomial`).

Write `T` for the path tree at `v` and `r` for its root. Godsil's identity
`μ(G) μ(T - r) = μ(G - v) μ(T)` transfers interlacing from the tree by cancelling a common
factor on the two lists of roots. For splitting and the root bound it suffices to induct on
`G - v` and use the forest theorems on `T`. This avoids a connectedness assumption even when
the path tree misses entire components.

## References

* C. D. Godsil, *Algebraic matching theory* (1995), Theorem 2.2 and the following remark.
* A. W. Marcus, D. A. Spielman and N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs*, arXiv:1304.4132v2, Theorems 3.1 and 3.2. The degree bound requires `d ≥ 2`,
  since a single edge has roots `±1`.
-/

public section

open Polynomial

namespace SimpleGraph

universe u

variable {V : Type u} (G : SimpleGraph V)

private theorem map_matchingPolynomial_mul_pathTree [Finite V] (v : V)
    (R : Type*) [CommRing R] :
    G.matchingPolynomial.map (Int.castRingHom R) *
        ((G.pathTree v).induce {G.pathTreeRoot v}ᶜ).matchingPolynomial.map (Int.castRingHom R) =
      (G.induce ({v}ᶜ : Set V)).matchingPolynomial.map (Int.castRingHom R) *
        (G.pathTree v).matchingPolynomial.map (Int.castRingHom R) := by
  rw [← Polynomial.map_mul, ← Polynomial.map_mul, G.matchingPolynomial_induce_mul_pathTree]

/-- **Heilmann–Lieb real-rootedness.** The matching polynomial of every finite graph splits
over the reals. -/
theorem splits_matchingPolynomial [Finite V] :
    (G.matchingPolynomial.map (Int.castRingHom ℝ)).Splits := by
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  classical
  cases isEmpty_or_nonempty V with
  | inl h => simp
  | inr h =>
    obtain ⟨v⟩ := h
    have := Fintype.ofFinite V
    have hlt : Nat.card ({v}ᶜ : Set V) < n := by
      rw [← hn, Nat.card_coe_set_eq]
      exact Set.ncard_lt_card (by simp)
    have hdel := ih _ hlt (G.induce ({v}ᶜ : Set V)) rfl
    have ht := (G.pathTree_isTree v).isAcyclic.splits_matchingPolynomial
    refine (hdel.mul ht).of_dvd ?_ ⟨_, (G.map_matchingPolynomial_mul_pathTree v ℝ).symm⟩
    exact mul_ne_zero ((monic_matchingPolynomial _).map _).ne_zero
      ((monic_matchingPolynomial _).map _).ne_zero

/-- The matching polynomial has one real root, counted with multiplicity,
per vertex. -/
@[simp]
theorem card_roots_matchingPolynomial [Finite V] :
    (G.matchingPolynomial.map (Int.castRingHom ℝ)).roots.card = Nat.card V := by
  rw [G.splits_matchingPolynomial.natDegree_eq_card_roots.symm,
    G.monic_matchingPolynomial.natDegree_map, natDegree_matchingPolynomial]

/-- **Heilmann–Lieb interlacing.** The real roots after deleting a vertex lie between
successive real roots of the original matching polynomial, counting multiplicities. -/
theorem interlaces_sortedRoots_matchingPolynomial_induce_compl_singleton [Finite V] (v : V) :
    TauCeti.Interlaces
      ((G.induce ({v}ᶜ : Set V)).matchingPolynomial.map (Int.castRingHom ℝ)).sortedRoots.get
      (G.matchingPolynomial.map (Int.castRingHom ℝ)).sortedRoots.get := by
  classical
  have := Fintype.ofFinite V
  have ht := (G.pathTree_isTree v).isAcyclic.interlaces_sortedRoots_matchingPolynomial_induce
    {G.pathTreeRoot v}ᶜ
  have hn {W : Type u} [Finite W] (H : SimpleGraph W) :
      H.matchingPolynomial.map (Int.castRingHom ℝ) ≠ 0 :=
    (H.monic_matchingPolynomial.map _).ne_zero
  -- Multiply the tree pair by μ(G - v), then cancel μ(T - r) from the graph pair.
  have hd := hn (G.induce ({v}ᶜ : Set V))
  have hr := hn ((G.pathTree v).induce {G.pathTreeRoot v}ᶜ)
  have h := (interlaces_sortedRoots_mul_right_iff
    (mul_ne_zero (hn (G.pathTree v)) hd) (mul_ne_zero hr hd)).mpr ht
  rw [mul_comm, mul_comm _ ((G.induce ({v}ᶜ : Set V)).matchingPolynomial.map _),
    ← G.map_matchingPolynomial_mul_pathTree v ℝ] at h
  exact (interlaces_sortedRoots_mul_right_iff
    (mul_ne_zero (hn G) hr) (mul_ne_zero hd hr)).mp h

/-- **Heilmann–Lieb root bound.** For a finite graph of maximum degree at most `d ≥ 2`,
every root of the matching polynomial in a normed field has norm at most `2 √(d - 1)`. -/
theorem norm_le_of_isRoot_matchingPolynomial [Finite V] [G.LocallyFinite]
    {𝕜 : Type*} [NormedField 𝕜] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) {x : 𝕜}
    (hx : (G.matchingPolynomial.map (Int.castRingHom 𝕜)).IsRoot x) :
    ‖x‖ ≤ 2 * √((d : ℝ) - 1) := by
  -- Pass through set cardinality so induction can choose local enumerations of neighbours.
  simp only [← ncard_neighborSet] at hdeg
  clear ‹G.LocallyFinite›
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  classical
  cases isEmpty_or_nonempty V with
  | inl h => simp [IsRoot] at hx
  | inr h =>
    obtain ⟨v⟩ := h
    have := Fintype.ofFinite V
    have hb (w : V) : G.degree w ≤ d := by rw [← ncard_neighborSet]; exact hdeg w
    have hprod := root_mul_right_of_isRoot
      (((G.pathTree v).induce {G.pathTreeRoot v}ᶜ).matchingPolynomial.map (Int.castRingHom 𝕜)) hx
    rw [G.map_matchingPolynomial_mul_pathTree, root_mul] at hprod
    rcases hprod with hdel | ht
    · have hlt : Nat.card ({v}ᶜ : Set V) < n := by
        rw [← hn, Nat.card_coe_set_eq]
        exact Set.ncard_lt_card (by simp)
      refine ih _ hlt (G.induce ({v}ᶜ : Set V)) hdel ?_ rfl
      intro w
      rw [ncard_neighborSet, degree_induce_compl_singleton]
      exact (Nat.sub_le _ _).trans (hb w)
    · exact (G.pathTree_isTree v).isAcyclic.norm_le_of_isRoot_matchingPolynomial hd
        (fun p ↦ (G.degree_pathTree_le v p).trans (hb p.1)) ht

end SimpleGraph
