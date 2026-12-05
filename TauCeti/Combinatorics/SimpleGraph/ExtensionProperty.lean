/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Colex
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The extension property and the Rado graph

A simple graph has the *extension property* when, for any two disjoint finite sets of vertices
`s` and `t`, some vertex outside `t` is adjacent to every vertex of `s` and to no vertex of `t`.
Graphs with this property are the models of the theory of the random graph.

The Rado graph `TauCeti.radoGraph` on `ℕ`, in which `i < j` are adjacent when bit `i` of `j` is
set, has the extension property.

## Main definitions

* `SimpleGraph.IsExtensionWitness`: a vertex serving a single extension request.
* `SimpleGraph.HasExtensionProperty`: the extension property.
* `TauCeti.radoGraph`: the Rado graph on `ℕ`.

## Main results

* `SimpleGraph.HasExtensionProperty.exists_adj_iff`: over any finite family of vertices, a graph
  with the extension property realises any adjacency pattern compatible with the repetitions in
  the family.
* `SimpleGraph.HasExtensionProperty.infinite_setOf_witness`: the witness set for each disjoint
  finite request is infinite.
* `SimpleGraph.HasExtensionProperty.infinite`: in particular, the vertex type is infinite.
* `TauCeti.hasExtensionProperty_radoGraph`: the Rado graph has the extension property.

## References

* Richard Rado, *Universal graphs and universal functions*, Acta Arith. 9 (1964), 331–340.
* Peter J. Cameron, *The random graph*, in *The Mathematics of Paul Erdős II*, Springer, 1997.
-/

public section

universe u

variable {V : Type u}

namespace SimpleGraph

variable {G : SimpleGraph V}

/-- A vertex `z` witnesses the extension request `(s, t)` in `G` if it lies outside `t`, is
adjacent to every vertex of `s` and to no vertex of `t`. The absence of loops also forces `z`
outside `s` (`SimpleGraph.IsExtensionWitness.notMem_left`). -/
def IsExtensionWitness (G : SimpleGraph V) (s t : Finset V) (z : V) : Prop :=
  z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬ G.Adj z w

/-- A witness lies outside the negative set, is adjacent to all of the positive set and to none
of the negative set. -/
theorem isExtensionWitness_iff {s t : Finset V} {z : V} :
    G.IsExtensionWitness s t z ↔ z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬ G.Adj z w :=
  Iff.rfl

/-- Every vertex witnesses the empty request. -/
@[simp]
theorem isExtensionWitness_empty_empty (G : SimpleGraph V) (z : V) :
    G.IsExtensionWitness ∅ ∅ z := by
  simp [isExtensionWitness_iff]

/-- A witness lies outside the positive set, since simple graphs have no loops. -/
theorem IsExtensionWitness.notMem_left {s t : Finset V} {z : V}
    (h : G.IsExtensionWitness s t z) : z ∉ s :=
  fun hz => G.irrefl (h.2.1 z hz)

/-- A witness lies outside the negative set. -/
theorem IsExtensionWitness.notMem_right {s t : Finset V} {z : V}
    (h : G.IsExtensionWitness s t z) : z ∉ t :=
  h.1

/-- A witness of a request witnesses every smaller request. -/
theorem IsExtensionWitness.mono {s t s' t' : Finset V} {z : V}
    (h : G.IsExtensionWitness s t z) (hs : s' ⊆ s) (ht : t' ⊆ t) :
    G.IsExtensionWitness s' t' z :=
  ⟨fun hz => h.1 (ht hz), fun u hu => h.2.1 u (hs hu), fun w hw => h.2.2 w (ht hw)⟩

/-- A simple graph has the extension property when for any two disjoint finite sets of vertices
`s` and `t` there is a vertex outside `t` adjacent to every vertex of `s` and to no vertex of
`t`. Such a vertex also lies outside `s`, since the graph has no loops. -/
def HasExtensionProperty (G : SimpleGraph V) : Prop :=
  ∀ s t : Finset V, Disjoint s t →
    ∃ z, z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬ G.Adj z w

/-- Unfolding the extension property. -/
theorem hasExtensionProperty_def : G.HasExtensionProperty ↔ ∀ s t : Finset V, Disjoint s t →
    ∃ z, z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬ G.Adj z w := Iff.rfl

/-- The extension property asks for a witness of every disjoint request. -/
theorem hasExtensionProperty_iff_exists_isExtensionWitness :
    G.HasExtensionProperty ↔ ∀ s t : Finset V, Disjoint s t → ∃ z, G.IsExtensionWitness s t z :=
  Iff.rfl

namespace HasExtensionProperty

/-- Over any finite family of vertices, a graph with the extension property has a vertex outside
the family whose adjacencies to the members follow any prescribed pattern compatible with the
repetitions in the family. -/
theorem exists_adj_iff (hG : G.HasExtensionProperty) {ι : Type*} [Finite ι] (a : ι → V)
    (p : ι → Prop) (hp : ∀ i j, a i = a j → (p i ↔ p j)) :
    ∃ x, (∀ i, x ≠ a i) ∧ ∀ i, G.Adj x (a i) ↔ p i := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨x, hxt, hs, ht⟩ := hasExtensionProperty_def.mp hG ((Finset.univ.filter p).image a)
    ((Finset.univ.filter fun i => ¬ p i).image a) (by
      simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_filter_univ]
      rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, hji⟩
      exact hj ((hp j i hji).mpr hi))
  have hadj (i : ι) : G.Adj x (a i) ↔ p i := by
    by_cases hi : p i
    · exact iff_of_true (hs _ (Finset.mem_image_of_mem _ ((Finset.mem_filter_univ _).mpr hi))) hi
    · exact iff_of_false (ht _ (Finset.mem_image_of_mem _ ((Finset.mem_filter_univ _).mpr hi))) hi
  refine ⟨x, fun i => ?_, hadj⟩
  by_cases hi : p i
  · exact ((hadj i).mpr hi).ne
  · rintro rfl
    exact hxt (Finset.mem_image_of_mem _ ((Finset.mem_filter_univ _).mpr hi))

/-- In a graph with the extension property, disjoint finite sets `s` and `t` admit infinitely many
vertices outside `t` adjacent to every vertex in `s` and nonadjacent to every vertex in `t`. -/
theorem infinite_setOf_witness (hG : G.HasExtensionProperty) {s t : Finset V}
    (hst : Disjoint s t) :
    {z | z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬ G.Adj z w}.Infinite := by
  classical
  by_contra hInfinite
  let S := {z | z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬ G.Adj z w}
  have hFinite : S.Finite := Set.not_infinite.mp hInfinite
  let SFin := hFinite.toFinset
  have hdisj : Disjoint s SFin := by
    apply Finset.disjoint_left.mpr
    intro v hvs hvS
    have hvWitness : v ∈ S := hFinite.mem_toFinset.mp hvS
    exact (hvWitness.2.1 v hvs).ne rfl
  have hrequest : Disjoint s (t ∪ SFin) :=
    Finset.disjoint_union_right.mpr ⟨hst, hdisj⟩
  obtain ⟨z, hz, hzAdj, hzNonadj⟩ := hasExtensionProperty_def.mp hG s (t ∪ SFin) hrequest
  have hzWitness : z ∈ S :=
    ⟨fun hzt => hz (Finset.mem_union_left _ hzt), hzAdj,
      fun w hw => hzNonadj w (Finset.mem_union_left _ hw)⟩
  exact hz (Finset.mem_union_right _ (hFinite.mem_toFinset.mpr hzWitness))

/-- A graph with the extension property has an infinite vertex type. -/
theorem infinite (hG : G.HasExtensionProperty) : Infinite V :=
  Set.infinite_univ_iff.mp
    ((hG.infinite_setOf_witness (Finset.disjoint_empty_left (∅ : Finset V))).mono
      (Set.subset_univ _))
end HasExtensionProperty

end SimpleGraph

namespace TauCeti

open SimpleGraph

/-- The Rado graph on `ℕ`: two numbers `i < j` are adjacent when bit `i` of `j` is set. -/
def radoGraph : SimpleGraph ℕ := fromRel fun i j => j.testBit i

/-- Distinct numbers `i` and `j` are adjacent in the Rado graph when bit `i` of `j` is set or bit
`j` of `i` is set. -/
@[simp]
theorem radoGraph_adj {i j : ℕ} : radoGraph.Adj i j ↔ i ≠ j ∧ (j.testBit i ∨ i.testBit j) :=
  fromRel_adj _ _ _

/-- The Rado graph has the extension property. -/
theorem hasExtensionProperty_radoGraph : radoGraph.HasExtensionProperty := by
  refine hasExtensionProperty_def.mpr fun s t hst => ?_
  -- The witness is the sum of `2 ^ i` over `s` and one index `N` above `s ∪ t`.
  let N := (s ∪ t).sup id + 1
  have hN {v : ℕ} (hv : v ∈ s ∪ t) : v < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)
  let z := ∑ i ∈ insert N s, 2 ^ i
  have hbit (j : ℕ) : z.testBit j ↔ j ∈ insert N s := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  have hlt {v : ℕ} (hv : v ∈ s ∪ t) : v < z :=
    (hN hv).trans (Finset.lt_geomSum_of_mem le_rfl (Finset.mem_insert_self N s))
  have hadj {v : ℕ} (hv : v ∈ s ∪ t) : radoGraph.Adj z v ↔ v ∈ s := by
    have h₁ : v.testBit z = false := Nat.testBit_lt_two_pow ((hlt hv).trans z.lt_two_pow_self)
    simp [h₁, hbit, (hlt hv).ne', (hN hv).ne]
  refine ⟨z, fun hz => (hlt (Finset.mem_union_right s hz)).false, fun u hu => ?_, fun w hw => ?_⟩
  · exact (hadj (Finset.mem_union_left t hu)).mpr hu
  · exact fun h => Finset.disjoint_right.mp hst hw ((hadj (Finset.mem_union_right s hw)).mp h)

end TauCeti
