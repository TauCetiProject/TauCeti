/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.Basic
public import TauCeti.Combinatorics.SimpleGraph.TwoGraph
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# The descendant of a graph at a vertex

Switching a graph `G` with respect to the neighbourhood of a vertex `x` isolates `x`. The
*descendant* `G.descendant x` is the graph that this switch induces on the remaining vertices.
Switching equivalent graphs have the same descendants, so the descendant at `x` is an invariant
of the switching class of `G`, that is, of its two-graph, and of the point `x`. Conversely the
descendant at `x` determines the two-graph: a triple through `x` is odd exactly when its other two
points are adjacent in the descendant, and a triple avoiding `x` is odd in `G` exactly when it is
odd in the descendant.

The main theorem relates regular two-graphs to strongly regular graphs: when `G` is not switching
equivalent to the complete graph, the two-graph of `G` is regular of degree `k` exactly when its
descendant at any vertex is strongly regular on `n - 1` vertices with degree `k` and `k = 2μ`.

## Main definitions

* `SimpleGraph.descendant`: the descendant of `G` at a vertex `x`, a graph on `{y // y ≠ x}`.

## Main results

* `SimpleGraph.descendant_switch`: switching equivalent graphs have the same descendants.
* `SimpleGraph.descendant_eq_top_iff`, `SimpleGraph.descendant_eq_bot_iff`: `G` is switching
  equivalent to the complete (respectively empty) graph exactly when its descendant at some, and
  then at every, vertex is complete (respectively empty).
* `SimpleGraph.triple_mem_oddTripleSet_iff_descendant_adj`,
  `SimpleGraph.triple_mem_oddTripleSet_descendant_iff`: the odd triples of `G` through `x` and
  avoiding `x`, read off the descendant at `x`.
* `SimpleGraph.isRegularTwoGraph_oddTripleSet_iff_isSRGWith`: regular two-graphs and strongly
  regular descendants.
* `SimpleGraph.isRegularTwoGraph_oddTripleSet_of_isSRGWith`: a strongly regular descendant with
  `k = 2μ` gives a regular two-graph, for every graph `G`.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, Theorem 10.3.1.
* C. Godsil, G. Royle, *Algebraic graph theory*, Springer, 2001, Theorem 11.6.1.
-/

public section

open Finset TauCeti

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The **descendant** of `G` at `x`: the graph induced on the vertices other than `x` by the
switch of `G` with respect to the neighbourhood of `x`, a switch in which `x` is isolated. -/
def descendant (x : V) : SimpleGraph {y : V // y ≠ x} :=
  (G.switch (G.neighborSet x)).induce {y | y ≠ x}

variable {G} {x : V}

/-- Two vertices of the descendant at `x` are adjacent when they are distinct and their adjacency
in `G` agrees with the comparison of their adjacencies to `x`. -/
@[simp, grind =]
theorem descendant_adj {y z : {y : V // y ≠ x}} :
    (G.descendant x).Adj y z ↔ y ≠ z ∧ (G.Adj y z ↔ (G.Adj x y ↔ G.Adj x z)) := by
  simp [descendant, switch_adj, Subtype.coe_ne_coe]

/-- Adjacency in the descendant is decidable when equality and adjacency in `G` are. -/
instance instDecidableRelDescendant [DecidableEq V] [DecidableRel G.Adj] (x : V) :
    DecidableRel (G.descendant x).Adj :=
  fun _ _ ↦ decidable_of_iff' _ descendant_adj

/-- Switching with respect to the neighbourhood of `x` isolates `x`. -/
theorem not_switch_neighborSet_adj (x y : V) : ¬(G.switch (G.neighborSet x)).Adj x y := by
  simp [switch_adj]

/-- Switching equivalent graphs have the same descendant at every vertex. -/
@[simp]
theorem descendant_switch (U : Set V) : (G.switch U).descendant x = G.descendant x := by
  ext y z
  have hy : (y : V) ≠ x := y.property
  have hz : (z : V) ≠ x := z.property
  simp only [descendant_adj, switch_adj, ne_eq, Subtype.coe_ne_coe, hy.symm, hz.symm,
    not_false_eq_true, true_and]
  tauto

/-- The descendant of the complete graph is complete. -/
@[simp]
theorem descendant_top : (⊤ : SimpleGraph V).descendant x = ⊤ := by
  ext y z
  simp [y.property.symm, z.property.symm, Subtype.coe_ne_coe]

/-- The descendant of the empty graph is empty. -/
@[simp]
theorem descendant_bot : (⊥ : SimpleGraph V).descendant x = ⊥ := by
  ext
  simp

/-- A graph is switching equivalent to the complete graph exactly when its descendant at `x` is
complete. -/
theorem descendant_eq_top_iff : G.descendant x = ⊤ ↔ ∃ U : Set V, G.switch U = ⊤ := by
  refine ⟨fun h ↦ ⟨insert x (G.neighborSet x), ?_⟩, ?_⟩
  · ext u v
    simp only [switch_adj, top_adj, Set.mem_insert_iff, mem_neighborSet]
    refine ⟨And.left, fun huv ↦ ⟨huv, ?_⟩⟩
    rcases eq_or_ne u x with rfl | hu
    · simp [huv.symm]
    rcases eq_or_ne v x with rfl | hv
    · simp [hu, G.adj_comm]
    have hD : (G.descendant x).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
      rw [h, top_adj, ne_eq, Subtype.mk.injEq]
      exact huv
    simpa [hu, hv] using (descendant_adj.mp hD).2
  · rintro ⟨U, hU⟩
    rw [← descendant_switch U, hU, descendant_top]

/-- A graph is switching equivalent to the empty graph exactly when its descendant at `x` is
empty. -/
theorem descendant_eq_bot_iff : G.descendant x = ⊥ ↔ ∃ U : Set V, G.switch U = ⊥ := by
  refine ⟨fun h ↦ ⟨G.neighborSet x, ?_⟩, ?_⟩
  · ext u v
    refine iff_of_false (fun huv ↦ ?_) (by simp)
    rcases eq_or_ne u x with rfl | hu
    · exact not_switch_neighborSet_adj u v huv
    rcases eq_or_ne v x with rfl | hv
    · exact not_switch_neighborSet_adj v u huv.symm
    have hD : (G.descendant x).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
      rw [descendant_adj]
      simpa [switch_adj, Subtype.coe_ne_coe] using huv
    exact (bot_adj _ _).mp (h ▸ hD)
  · rintro ⟨U, hU⟩
    rw [← descendant_switch U, hU, descendant_bot]

section Triples

variable [DecidableEq V]

/-- A triple through `x` is odd exactly when its other two points are adjacent in the descendant
at `x`. -/
theorem triple_mem_oddTripleSet_iff_descendant_adj {y z : {y : V // y ≠ x}} :
    ({x, ↑y, ↑z} : Finset V) ∈ G.oddTripleSet ↔ (G.descendant x).Adj y z := by
  rw [triple_mem_oddTripleSet_iff, descendant_adj]
  by_cases hyz : y = z
  · subst hyz
    simp [xor_def]
  · simp only [ne_eq, hyz, not_false_eq_true, true_and, xor_def]
    tauto

/-- A triple avoiding `x` is odd in the descendant at `x` exactly when it is odd in `G`. -/
theorem triple_mem_oddTripleSet_descendant_iff {y z w : {y : V // y ≠ x}} :
    {y, z, w} ∈ (G.descendant x).oddTripleSet ↔ ({↑y, ↑z, ↑w} : Finset V) ∈ G.oddTripleSet := by
  simp only [triple_mem_oddTripleSet_iff, ← triple_mem_oddTripleSet_iff_descendant_adj]
  grind

end Triples

section Counting

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The odd triples through `x` and another point `y` are as many as the neighbours of `y` in the
descendant at `x`. -/
theorem ncard_sep_oddTripleSet_mem_and_mem_eq_degree_descendant (y : {y : V // y ≠ x}) :
    {t ∈ G.oddTripleSet | x ∈ t ∧ ↑y ∈ t}.ncard = (G.descendant x).degree y := by
  rw [ncard_sep_oddTripleSet_mem_and_mem y.property.symm, card_filter,
    Fintype.sum_eq_add_sum_subtype_ne _ x, ← card_neighborFinset_eq_degree,
    neighborFinset_eq_filter, card_filter]
  simp only [← triple_mem_oddTripleSet_iff_descendant_adj, triple_mem_oddTripleSet_iff]
  simp [G.adj_comm]

/-- The odd triples through two distinct points `y` and `z` other than `x`: the triple `{x, y, z}`
when `y` and `z` are adjacent in the descendant at `x`, and the odd triples of the descendant
through `y` and `z`. -/
private theorem card_filter_xor_eq_ite_add {y z : {y : V // y ≠ x}} :
    #{w | Xor (G.Adj y z) (Xor (G.Adj y w) (G.Adj z w))} =
      (if (G.descendant x).Adj y z then 1 else 0) +
        #{w | Xor ((G.descendant x).Adj y z)
          (Xor ((G.descendant x).Adj y w) ((G.descendant x).Adj z w))} := by
  have hx : Xor (G.Adj y z) (Xor (G.Adj y x) (G.Adj z x)) ↔ (G.descendant x).Adj y z := by
    rw [← triple_mem_oddTripleSet_iff, ← triple_mem_oddTripleSet_iff_descendant_adj,
      show ({↑y, ↑z, x} : Finset V) = {x, ↑y, ↑z} by ext; simp; tauto]
  have hw (w : {y : V // y ≠ x}) : Xor (G.Adj y z) (Xor (G.Adj y w) (G.Adj z w)) ↔
      Xor ((G.descendant x).Adj y z)
        (Xor ((G.descendant x).Adj y w) ((G.descendant x).Adj z w)) := by
    rw [← triple_mem_oddTripleSet_iff, ← triple_mem_oddTripleSet_descendant_iff,
      triple_mem_oddTripleSet_iff]
  rw [card_filter, Fintype.sum_eq_add_sum_subtype_ne _ x, ← card_filter,
    filter_congr fun w _ ↦ hw w]
  simp only [hx]

/-- Two points `y` and `z` other than `x`, adjacent in the descendant at `x`, lie in
`m + 1 - deg y - deg z + 2λ` odd triples, where `m` is the number of points other than `x` and `λ`
is the number of common neighbours of `y` and `z` in the descendant. -/
private theorem ncard_add_degree_add_degree_of_adj {y z : {y : V // y ≠ x}}
    (h : (G.descendant x).Adj y z) :
    {t ∈ G.oddTripleSet | ↑y ∈ t ∧ ↑z ∈ t}.ncard + (G.descendant x).degree y +
        (G.descendant x).degree z =
      Fintype.card {y : V // y ≠ x} + 1 +
        2 * Fintype.card ((G.descendant x).commonNeighbors y z) := by
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset {y : V // y ≠ x}))
    (fun w ↦ Xor ((G.descendant x).Adj y w) ((G.descendant x).Adj z w))
  have hdeg := card_filter_xor_adj_add_two_mul_card_commonNeighbors (G.descendant x) y z
  rw [ncard_sep_oddTripleSet_mem_and_mem (Subtype.coe_ne_coe.mpr h.ne), card_filter_xor_eq_ite_add]
  simp only [h, ↓reduceIte, xor_true]
  rw [card_univ] at hsplit
  omega

/-- Two distinct points `y` and `z` other than `x`, nonadjacent in the descendant at `x`, lie in
`deg y + deg z - 2μ` odd triples, where `μ` is the number of common neighbours of `y` and `z` in
the descendant. -/
private theorem ncard_add_two_mul_card_commonNeighbors_of_not_adj {y z : {y : V // y ≠ x}}
    (hyz : y ≠ z) (h : ¬(G.descendant x).Adj y z) :
    {t ∈ G.oddTripleSet | ↑y ∈ t ∧ ↑z ∈ t}.ncard +
        2 * Fintype.card ((G.descendant x).commonNeighbors y z) =
      (G.descendant x).degree y + (G.descendant x).degree z := by
  rw [ncard_sep_oddTripleSet_mem_and_mem (Subtype.coe_ne_coe.mpr hyz), card_filter_xor_eq_ite_add]
  simp only [h, ↓reduceIte, zero_add, xor_false, id_eq]
  exact card_filter_xor_adj_add_two_mul_card_commonNeighbors _ y z

/-- The odd triples of `G` form a regular two-graph of degree `k` exactly when every vertex of the
descendant at `x` has degree `k` and every pair of distinct points other than `x` lies in `k` odd
triples. -/
private theorem isRegularTwoGraph_oddTripleSet_iff_descendant {k : ℕ} :
    IsRegularTwoGraph G.oddTripleSet k ↔ (∀ y, (G.descendant x).degree y = k) ∧
      ∀ y z : {y : V // y ≠ x}, y ≠ z → {t ∈ G.oddTripleSet | ↑y ∈ t ∧ ↑z ∈ t}.ncard = k := by
  simp only [isRegularTwoGraph_iff, ← ncard_sep_oddTripleSet_mem_and_mem_eq_degree_descendant]
  refine ⟨fun h ↦ ⟨fun y ↦ h x y y.property.symm,
    fun y z hyz ↦ h y z (Subtype.coe_ne_coe.mpr hyz)⟩, fun ⟨h₁, h₂⟩ u v huv ↦ ?_⟩
  rcases eq_or_ne u x with rfl | hu
  · exact h₁ ⟨v, huv.symm⟩
  rcases eq_or_ne v x with rfl | hv
  · rw [← h₁ ⟨u, huv⟩]
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq]
    tauto
  · exact h₂ ⟨u, hu⟩ ⟨v, hv⟩ (by simpa using huv)

/-- If the descendant of `G` at `x` is strongly regular on `n - 1` vertices with degree `k` and
`k = 2μ`, then the two-graph of `G` is regular of degree `k`. -/
theorem isRegularTwoGraph_oddTripleSet_of_isSRGWith (x : V) {k ℓ μ : ℕ}
    (h : (G.descendant x).IsSRGWith (Fintype.card V - 1) k ℓ μ) (hk : k = 2 * μ) :
    IsRegularTwoGraph G.oddTripleSet k := by
  subst hk
  have hcard : Fintype.card {y : V // y ≠ x} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  rw [isRegularTwoGraph_oddTripleSet_iff_descendant (x := x)]
  refine ⟨h.regular, fun y z hyz ↦ ?_⟩
  by_cases hadj : (G.descendant x).Adj y z
  · have hsum := ncard_add_degree_add_degree_of_adj hadj
    have hlt := hadj.card_commonNeighbors_lt_degree
    have hdeg := (G.descendant x).degree_lt_card_verts y
    rw [h.of_adj y z hadj, h.regular y] at hlt
    rw [h.regular y, h.regular z, h.of_adj y z hadj] at hsum
    rw [h.regular y, hcard] at hdeg
    have hμ : 0 < μ := by omega
    -- The parameter relation `k (k - λ - 1) = (n - 1 - k - 1) μ` with `k = 2μ`.
    have hp := IsSRGWith.param_eq _ h (by omega)
    have hp' : 2 * (2 * μ - ℓ - 1) * μ = (Fintype.card V - 1 - 2 * μ - 1) * μ := by
      rw [← hp]
      ring
    have := Nat.eq_of_mul_eq_mul_right hμ hp'
    omega
  · have := ncard_add_two_mul_card_commonNeighbors_of_not_adj hyz hadj
    rw [h.of_not_adj hyz hadj, h.regular y, h.regular z] at this
    omega

/-- **Regular two-graphs and their descendants.** If `G` is not switching equivalent to the
complete graph, then for every vertex `x` the two-graph of `G` is regular of degree `k` exactly
when the descendant of `G` at `x` is strongly regular on `n - 1` vertices with degree `k` and
`k = 2μ`. -/
theorem isRegularTwoGraph_oddTripleSet_iff_isSRGWith (hK : ¬∃ U : Set V, G.switch U = ⊤)
    (x : V) (k : ℕ) :
    IsRegularTwoGraph G.oddTripleSet k ↔
      ∃ ℓ μ : ℕ, (G.descendant x).IsSRGWith (Fintype.card V - 1) k ℓ μ ∧ k = 2 * μ := by
  have hcard : Fintype.card {y : V // y ≠ x} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  refine ⟨fun hreg ↦ ?_, fun ⟨_, _, h, hk⟩ ↦ isRegularTwoGraph_oddTripleSet_of_isSRGWith x h hk⟩
  obtain ⟨hdeg, hpair⟩ := isRegularTwoGraph_oddTripleSet_iff_descendant (x := x) |>.mp hreg
  have hμ {y z} (hyz : y ≠ z) (h : ¬(G.descendant x).Adj y z) :
      2 * Fintype.card ((G.descendant x).commonNeighbors y z) = k := by
    have := ncard_add_two_mul_card_commonNeighbors_of_not_adj hyz h
    rw [hpair y z hyz, hdeg, hdeg] at this
    omega
  -- Two distinct nonadjacent points exist, since the descendant is not complete.
  obtain ⟨y, z, hyz, h⟩ : ∃ y z, y ≠ z ∧ ¬(G.descendant x).Adj y z := by
    by_contra! hc
    exact hK (descendant_eq_top_iff.mp (eq_top_iff.mpr fun y z hyz ↦ hc y z hyz))
  refine ⟨(3 * k - Fintype.card V) / 2, k / 2, ⟨hcard, hdeg, fun y z h ↦ ?_,
    fun y z hyz h ↦ by have := hμ hyz h; omega⟩, by have := hμ hyz h; omega⟩
  have := ncard_add_degree_add_degree_of_adj h
  rw [hpair y z h.ne, hdeg, hdeg] at this
  omega

end Counting

end SimpleGraph
