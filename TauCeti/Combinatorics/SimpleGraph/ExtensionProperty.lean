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

* `SimpleGraph.HasExtensionProperty`: the extension property.
* `TauCeti.radoGraph`: the Rado graph on `ℕ`.

## Main results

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

/-- A simple graph has the extension property when for any two disjoint finite sets of vertices
`s` and `t` there is a vertex outside `t` adjacent to every vertex of `s` and to no vertex of
`t`. Such a vertex also lies outside `s`, since the graph has no loops. -/
def HasExtensionProperty (G : SimpleGraph V) : Prop :=
  ∀ s t : Finset V, Disjoint s t →
    ∃ z, z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬ G.Adj z w

/-- Unfolding the extension property. -/
theorem hasExtensionProperty_def : G.HasExtensionProperty ↔ ∀ s t : Finset V, Disjoint s t →
    ∃ z, z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬ G.Adj z w := Iff.rfl

namespace HasExtensionProperty

/-- A finite set can be excluded from the choice of witness, even if it meets either
side of the extension request. -/
theorem exists_witness_notMem (hG : G.HasExtensionProperty) {s t : Finset V}
    (hst : Disjoint s t) (F : Finset V) :
    ∃ z, z ∉ F ∧ z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬G.Adj z w := by
  classical
  have hd : Disjoint s (t ∪ (F \ s)) :=
    Finset.disjoint_union_right.mpr ⟨hst,
      Finset.disjoint_left.mpr fun _ ha hb ↦ (Finset.mem_sdiff.mp hb).2 ha⟩
  obtain ⟨z, hz, ha, hb⟩ := hG _ _ hd
  refine ⟨z, fun h ↦ hz (Finset.mem_union_right _ ?_), fun h ↦ hz (Finset.mem_union_left _ h),
    ha, fun w hw ↦ hb w (Finset.mem_union_left _ hw)⟩
  exact Finset.mem_sdiff.mpr ⟨h, fun hs ↦ (ha z hs).ne rfl⟩

/-- In a graph with the extension property, disjoint finite sets `s` and `t` admit infinitely many
vertices outside `t` adjacent to every vertex in `s` and nonadjacent to every vertex in `t`. -/
theorem infinite_setOf_witness (hG : G.HasExtensionProperty) {s t : Finset V}
    (hst : Disjoint s t) :
    {z | z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬ G.Adj z w}.Infinite := by
  classical
  intro hf
  obtain ⟨z, hz, hw⟩ := hG.exists_witness_notMem hst hf.toFinset
  exact hz (hf.mem_toFinset.mpr hw)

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
