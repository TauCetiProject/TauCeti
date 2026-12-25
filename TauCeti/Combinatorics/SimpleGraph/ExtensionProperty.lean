/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Colex
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# The extension property and the Rado graph

A simple graph has the *extension property* when, for any two disjoint finite sets of vertices
`s` and `t`, some vertex outside `t` is adjacent to every vertex of `s` and to no vertex of `t`.
Graphs with this property are the models of the theory of the random graph.

A finite graph never has the extension property, but it can have its bounded form: when every
request with `#s + #t ≤ n` has such a vertex, every graph on at most `n + 1` vertices is an
induced subgraph, obtained by placing its vertices one at a time.

The Rado graph `TauCeti.radoGraph` on `ℕ`, in which `i < j` are adjacent when bit `i` of `j` is
set, has the extension property.

## Main definitions

* `SimpleGraph.HasExtensionProperty`: the extension property.
* `TauCeti.radoGraph`: the Rado graph on `ℕ`.

## Main results

* `SimpleGraph.HasExtensionProperty.infinite_setOf_witness`: the witness set for each disjoint
  finite request is infinite.
* `SimpleGraph.HasExtensionProperty.infinite`: in particular, the vertex type is infinite.
* `SimpleGraph.nonempty_embedding_of_card_le_succ`: if every request with `#s + #t ≤ n` has a
  witness, every graph on at most `n + 1` vertices embeds as an induced subgraph.
* `TauCeti.hasExtensionProperty_radoGraph`: the Rado graph has the extension property.

## References

* Richard Rado, *Universal graphs and universal functions*, Acta Arith. 9 (1964), 331–340.
* Peter J. Cameron, *The random graph*, in *The Mathematics of Paul Erdős II*, Springer, 1997.
* A. Bonato, *The search for n-e.c. graphs*, Contributions to Discrete Mathematics 4 (2009),
  Theorem 2 (4), p. 4.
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

open Finset in
/-- **Small graphs embed in existentially closed graphs.** Suppose that for any two disjoint
finite sets `s`, `t` of vertices of `G` with `#s + #t ≤ n` some vertex outside `t` is adjacent to
every vertex of `s` and to no vertex of `t`. Then every graph on at most `n + 1` vertices is an
induced subgraph of `G`. -/
theorem nonempty_embedding_of_card_le_succ {n : ℕ}
    (hG : ∀ s t : Finset V, Disjoint s t → #s + #t ≤ n →
      ∃ z, z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬ G.Adj z w)
    {W : Type*} [Finite W] (H : SimpleGraph W) (hW : Nat.card W ≤ n + 1) :
    Nonempty (H ↪g G) := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨v₀, -⟩ := hG ∅ ∅ (disjoint_empty_left _) (by simp)
  -- Place the vertices of `H` one at a time: every set `s` of at most `n + 1` vertices of `H` has
  -- a map to `V`, injective on `s`, preserving adjacency and nonadjacency between points of `s`.
  have key (s : Finset W) : #s ≤ n + 1 → ∃ f : W → V, Set.InjOn f s ∧
      ∀ u ∈ s, ∀ v ∈ s, (G.Adj (f u) (f v) ↔ H.Adj u v) := by
    induction s using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨fun _ ↦ v₀, by simp, by simp⟩
    | insert w s hw ih =>
      intro hs
      rw [card_insert_of_notMem hw] at hs
      obtain ⟨f, hf, hfadj⟩ := ih (by omega)
      -- The new vertex `w` must go to a vertex joined to the images of the neighbours of `w` in
      -- `s` and to none of the images of its non-neighbours.
      obtain ⟨z, hzt, hzs, hzt'⟩ := hG ((s.filter (H.Adj w)).image f)
        ((s.filter (¬ H.Adj w ·)).image f) (by
          simp only [Finset.disjoint_left, mem_image, mem_filter]
          rintro _ ⟨u, ⟨hu, huw⟩, rfl⟩ ⟨v, ⟨hv, hvw⟩, hvu⟩
          exact hvw (hf hv hu hvu ▸ huw)) (by
          grw [card_image_le, card_image_le, card_filter_add_card_filter_not]
          omega)
      have hz (u : W) (hu : u ∈ s) : (G.Adj z (f u) ↔ H.Adj w u) ∧ z ≠ f u := by
        by_cases huw : H.Adj w u
        · have h := hzs _ (mem_image_of_mem f (mem_filter.mpr ⟨hu, huw⟩))
          exact ⟨iff_of_true h huw, h.ne⟩
        · have h : f u ∈ (s.filter (¬ H.Adj w ·)).image f :=
            mem_image_of_mem f (mem_filter.mpr ⟨hu, huw⟩)
          exact ⟨iff_of_false (hzt' _ h) huw, fun hzu ↦ hzt (hzu ▸ h)⟩
      have hne {u : W} (hu : u ∈ s) : u ≠ w := ne_of_mem_of_not_mem hu hw
      refine ⟨Function.update f w z, ?_, ?_⟩
      · rw [coe_insert, Set.injOn_insert (by simpa using hw)]
        refine ⟨fun u hu v hv huv ↦ hf hu hv ?_, ?_⟩
        · simpa [Function.update_of_ne (hne hu), Function.update_of_ne (hne hv)] using huv
        · rintro ⟨u, hu, hzu⟩
          simp only [Function.update_self, Function.update_of_ne (hne hu)] at hzu
          exact (hz u hu).2 hzu.symm
      · simp only [mem_insert]
        rintro u (rfl | hu) v (rfl | hv)
        · simp
        · simpa [Function.update_of_ne (hne hv)] using (hz v hv).1
        · simpa [Function.update_of_ne (hne hu), G.adj_comm, H.adj_comm] using (hz u hu).1
        · simpa [Function.update_of_ne (hne hu), Function.update_of_ne (hne hv)] using
            hfadj u hu v hv
  obtain ⟨f, hf, hfadj⟩ := key univ (by rwa [card_univ, ← Nat.card_eq_fintype_card])
  exact ⟨⟨⟨f, fun u v h ↦ hf (by simp) (by simp) h⟩,
    fun {u v} ↦ hfadj u (mem_univ u) v (mem_univ v)⟩⟩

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
