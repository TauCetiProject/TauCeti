/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Algebra.Order.BigOperators.Sum.Min

/-!
# Vertex degrees, conjugate degrees and graph actions

A vertex of degree greater than `k` keeps `k` distinct neighbours after any single vertex is set
aside. For `k = 2` this is the step that grows a branch vertex into a star: the vertex set aside is
the neighbour already used, for instance the next vertex along a path, and the two remaining
neighbours are new leaves.

A group action preserving adjacency preserves the degree of every vertex with a finite neighbour
set, without requiring a finite vertex set; a pretransitive one makes all such degrees equal.

A vertex outside a finite set `s` has, among the vertices of `s`, as many neighbours in `G` and in
`Gᶜ` together as `s` has vertices: the degree count behind `SimpleGraph.degree_compl`, relative to
`s`.

The *conjugate degree sequence* is `d*ᵢ = #{x | i ≤ d(x)}`, the conjugate partition of the degree
sequence. Its sum over `i = 1, …, n` is twice the number of edges of a graph on `n` vertices.

## Main definitions

* `SimpleGraph.conjDegree G i`: the number of vertices of degree at least `i`.

## Main results

* `SimpleGraph.sum_conjDegree`: the conjugate degrees sum to twice the number of edges.
* `SimpleGraph.degree_smul`: a graph action preserves degrees.
* `SimpleGraph.degree_eq_of_pretransitive`: a pretransitive graph action makes degrees equal.
* `SimpleGraph.exists_injective_adj_ne_of_lt_degree`: a vertex of degree greater than `k` has an
  injective `Fin k`-indexed family of neighbours, all different from any given vertex.
* `SimpleGraph.exists_adj_adj_ne_of_three_le_degree`: the case `k = 2`, as two distinct
  neighbours.
* `SimpleGraph.card_filter_adj_add_card_filter_compl_adj`: the neighbours in `s` of a vertex
  outside `s`, in `G` and in `Gᶜ`, number `#s` together.
* `SimpleGraph.IsRegularOfDegree.two_mul_card_edgeFinset`: a `d`-regular graph on `n` vertices has
  `2 e = n d` edges, so for `d ≥ 2` it has at least as many edges as vertices
  (`SimpleGraph.IsRegularOfDegree.card_le_card_edgeFinset`).

## References

The definition of `SimpleGraph.conjDegree` and the statement of `SimpleGraph.sum_conjDegree`
follow B. Braams's [lean-ASGT](https://github.com/bjbraams/lean-ASGT),
`ASGT/LaplacianSpectra/Bounds.lean`. The proofs here are new.
-/

public section

namespace SimpleGraph

/-- **`k` distinct neighbours of `v` other than a given vertex `x`, indexed by `Fin k`, from a
degree greater than `k`.** -/
theorem exists_injective_adj_ne_of_lt_degree {V : Type*} {G : SimpleGraph V} {v : V}
    [Fintype (G.neighborSet v)] {k : ℕ} (hv : k < G.degree v) (x : V) :
    ∃ c : Fin k → V, Function.Injective c ∧ (∀ i, G.Adj v (c i)) ∧ ∀ i, c i ≠ x := by
  classical
  have hk : k ≤ ((G.neighborFinset v).erase x).card := by
    have := Finset.pred_card_le_card_erase (s := G.neighborFinset v) (a := x)
    rw [card_neighborFinset_eq_degree] at this
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin k) (β := (G.neighborFinset v).erase x) (by simpa using hk)
  refine ⟨fun i ↦ f i, Subtype.val_injective.comp f.injective, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact (mem_neighborFinset ..).1 (Finset.mem_of_mem_erase (f i).property)
  · exact Finset.ne_of_mem_erase (f i).property

/-- **Two distinct neighbours of `v` other than a given vertex `x`, from a degree of at least
three.** -/
theorem exists_adj_adj_ne_of_three_le_degree {V : Type*}
    {G : SimpleGraph V} {v : V} [Fintype (G.neighborSet v)] (hv : 3 ≤ G.degree v) (x : V) :
    ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ a ≠ x ∧ b ≠ x := by
  obtain ⟨c, hc, hadj, hne⟩ := G.exists_injective_adj_ne_of_lt_degree (k := 2) hv x
  exact ⟨c 0, c 1, hadj 0, hadj 1, hc.ne zero_ne_one, hne 0, hne 1⟩

/-- A group acting by graph automorphisms preserves degrees: `g • i` has the same degree as `i`
whenever both neighbour sets are finite. -/
theorem degree_smul {V : Type*} {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    (hact : ∀ (g : Γ) ⦃i j : V⦄, G.Adj i j → G.Adj (g • i) (g • j)) (g : Γ) (i : V)
    [Fintype (G.neighborSet i)] [Fintype (G.neighborSet (g • i))] :
    G.degree (g • i) = G.degree i := by
  let e : G ≃g G :=
    { MulAction.toPerm g with
      map_rel_iff' := ⟨fun h ↦ by simpa using hact g⁻¹ h, fun h ↦ hact g h⟩ }
  -- `e i` is `g • i` by definition, so the instance for `g • i` serves for `e i`.
  let : Fintype (G.neighborSet (e i)) := ‹Fintype (G.neighborSet (g • i))›
  exact e.degree_eq i

/-- A pretransitive action preserving adjacency gives equal degrees at any two vertices with
finite neighbour sets. -/
theorem degree_eq_of_pretransitive {V : Type*} {G : SimpleGraph V} {Γ : Type*} [Group Γ]
    [MulAction Γ V] [MulAction.IsPretransitive Γ V]
    (hact : ∀ (g : Γ) ⦃i j : V⦄, G.Adj i j → G.Adj (g • i) (g • j))
    (i j : V) [Fintype (G.neighborSet i)] [Fintype (G.neighborSet j)] :
    G.degree i = G.degree j := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Γ i j
  exact (degree_smul hact g i).symm

open Finset in
/-- A vertex `v` outside `s` has `#s` neighbours in `s` in `G` and `Gᶜ` together:
`#{w ∈ s | G.Adj v w} + #{w ∈ s | Gᶜ.Adj v w} = #s`, since `v` is adjacent to each vertex of
`s` in exactly one of `G` and `Gᶜ`. -/
theorem card_filter_adj_add_card_filter_compl_adj {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] {s : Finset V} {v : V} (hv : v ∉ s) :
    #{w ∈ s | G.Adj v w} + #{w ∈ s | Gᶜ.Adj v w} = #s := by
  rw [← card_filter_add_card_filter_not (s := s) (G.Adj v)]
  congr 2
  refine filter_congr fun w hw ↦ ?_
  simp [compl_adj, show v ≠ w from fun hvw ↦ hv (hvw ▸ hw)]

open Finset in
/-- **The handshake lemma for a regular graph**: a `d`-regular graph on `n` vertices has `e` edges
with `2 e = n d`. -/
theorem IsRegularOfDegree.two_mul_card_edgeFinset {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d) :
    2 * #G.edgeFinset = Fintype.card V * d := by
  rw [← sum_degrees_eq_twice_card_edges]
  simp [h.degree_eq]

open Finset in
/-- A `d`-regular graph with `d ≥ 2` has at least as many edges as vertices. -/
theorem IsRegularOfDegree.card_le_card_edgeFinset {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    Fintype.card V ≤ #G.edgeFinset := by
  have h₁ := h.two_mul_card_edgeFinset
  have h₂ : Fintype.card V * 2 ≤ Fintype.card V * d := Nat.mul_le_mul_left _ hd
  omega

/-! ### Conjugate degrees -/

section ConjDegree

open Finset

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- The conjugate degree `d*ᵢ`: the number of vertices of degree at least `i`. -/
def conjDegree (i : ℕ) : ℕ := #{x | i ≤ G.degree x}

theorem conjDegree_def (i : ℕ) : G.conjDegree i = #{x | i ≤ G.degree x} := (rfl)

@[simp]
theorem conjDegree_zero : G.conjDegree 0 = Fintype.card V := by
  simp [conjDegree_def]

/-- The conjugate degree `d*ᵢ` vanishes for `i` at least the number of vertices, since every
degree is less than the number of vertices. -/
theorem conjDegree_eq_zero_of_card_le {i : ℕ} (hi : Fintype.card V ≤ i) : G.conjDegree i = 0 := by
  rw [conjDegree_def, card_eq_zero, filter_eq_empty_iff]
  exact fun x _ ↦ not_le.2 ((G.degree_lt_card_verts x).trans_le hi)

/-- The conjugate degrees are nonincreasing. -/
theorem conjDegree_antitone : Antitone G.conjDegree := fun _ _ hij ↦
  card_le_card (monotone_filter_right _ fun _ _ h ↦ hij.trans h)

/-- A conjugate degree is at most the number of vertices. -/
theorem conjDegree_le_card (i : ℕ) : G.conjDegree i ≤ Fintype.card V :=
  card_le_univ _

/-- **The conjugate degrees sum to twice the number of edges**: `∑_{i = 1}^n d*ᵢ = 2m` for a
graph with `n` vertices and `m` edges. -/
theorem sum_conjDegree :
    ∑ i ∈ range (Fintype.card V), G.conjDegree (i + 1) = 2 * #G.edgeFinset := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  simpa only [conjDegree_def, ← Nat.lt_iff_add_one_le,
    min_eq_right (G.degree_lt_card_verts _).le] using
    (sum_min_eq_sum_range_card_filter_lt univ (fun x ↦ G.degree x) (Fintype.card V)).symm

end ConjDegree

end SimpleGraph
