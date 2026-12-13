/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty.Finite

/-!
# Extension witnesses and witness counts

An *extension request* in a simple graph `G` is a pair `(s, t)` of finite vertex sets; a vertex
`x` witnesses it when `x ∉ t`, `x` is adjacent to every vertex of `s` and to no vertex of `t`.
Since `G` is loopless, such a vertex also lies outside `s`. This is the witness condition in
`SimpleGraph.HasExtensionProperty` and `SimpleGraph.HasExtensionPropertyUpTo`, which say that
every disjoint request (of bounded size, for the latter) has a witness.

For a finite candidate set `c`, `SimpleGraph.witnessCount G s t c` counts the witnesses in `c`.
In the binomial random graph, the witness indicators of the vertices of a candidate set disjoint
from `s ∪ t` read disjoint sets of pairs, so this count has a binomial law; that law bounds the
probability that a random graph fails a bounded extension property.

## Main definitions

* `SimpleGraph.IsExtensionWitness G s t x`: the vertex `x` witnesses the request `(s, t)` in `G`.
* `SimpleGraph.witnessCount G s t c`: the number of witnesses of `(s, t)` in the finite set `c`.

## Main results

* `SimpleGraph.hasExtensionPropertyUpTo_iff_exists_isExtensionWitness` and
  `SimpleGraph.hasExtensionProperty_iff_exists_isExtensionWitness`: the (bounded) extension
  property asks for a witness of every disjoint request.
* `SimpleGraph.witnessCount_eq_zero_iff`: the count vanishes exactly when no candidate is a
  witness.
* `SimpleGraph.witnessCount_mono` and `SimpleGraph.witnessCount_union_of_disjoint`: the count is
  monotone in the candidate set and additive over disjoint candidate sets.
-/

public section

open scoped Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {s t c c' : Finset V} {x : V}

/-- The vertex `x` is an *extension witness* for the request `(s, t)` in `G` when it lies outside
`t`, is adjacent to every vertex of `s` and to no vertex of `t`. It then also lies outside `s`
(`SimpleGraph.IsExtensionWitness.notMem_left`), as `G` has no loops. -/
def IsExtensionWitness (G : SimpleGraph V) (s t : Finset V) (x : V) : Prop :=
  x ∉ t ∧ (∀ u ∈ s, G.Adj x u) ∧ ∀ w ∈ t, ¬ G.Adj x w

/-- Unfolding the witness condition. -/
theorem isExtensionWitness_def :
    G.IsExtensionWitness s t x ↔ x ∉ t ∧ (∀ u ∈ s, G.Adj x u) ∧ ∀ w ∈ t, ¬ G.Adj x w :=
  Iff.rfl

namespace IsExtensionWitness

/-- A witness lies outside the negative part of the request. -/
theorem notMem_right (h : G.IsExtensionWitness s t x) : x ∉ t :=
  h.1

/-- A witness lies outside the positive part of the request, as the graph has no loops. -/
theorem notMem_left (h : G.IsExtensionWitness s t x) : x ∉ s :=
  fun hx => G.loopless.irrefl x (h.2.1 x hx)

/-- A witness is adjacent to every vertex of the positive part of the request. -/
theorem adj (h : G.IsExtensionWitness s t x) {u : V} (hu : u ∈ s) : G.Adj x u :=
  h.2.1 u hu

/-- A witness is adjacent to no vertex of the negative part of the request. -/
theorem not_adj (h : G.IsExtensionWitness s t x) {w : V} (hw : w ∈ t) : ¬ G.Adj x w :=
  h.2.2 w hw

/-- A request with a witness is disjoint: no vertex can be both adjacent and nonadjacent to the
witness. -/
theorem disjoint (h : G.IsExtensionWitness s t x) : Disjoint s t :=
  Finset.disjoint_left.2 fun _ hs ht => h.not_adj ht (h.adj hs)

/-- A witness of a request witnesses every smaller request. -/
theorem mono {s' t' : Finset V} (h : G.IsExtensionWitness s t x) (hs : s' ⊆ s) (ht : t' ⊆ t) :
    G.IsExtensionWitness s' t' x :=
  ⟨fun hx => h.notMem_right (ht hx), fun _ hu => h.adj (hs hu), fun _ hw => h.not_adj (ht hw)⟩

end IsExtensionWitness

/-- Every vertex witnesses the empty request. -/
@[simp]
theorem isExtensionWitness_empty_empty : G.IsExtensionWitness ∅ ∅ x := by
  simp [isExtensionWitness_def]

/-- A vertex of `t` witnesses no request with negative part `t`. -/
theorem not_isExtensionWitness_of_mem_right (hx : x ∈ t) : ¬ G.IsExtensionWitness s t x :=
  fun h => h.notMem_right hx

/-- A vertex of `s` witnesses no request with positive part `s`. -/
theorem not_isExtensionWitness_of_mem_left (hx : x ∈ s) : ¬ G.IsExtensionWitness s t x :=
  fun h => h.notMem_left hx

/-- The bounded extension property asks for a witness of every disjoint request of size at most
`d`. -/
theorem hasExtensionPropertyUpTo_iff_exists_isExtensionWitness (d : ℕ) :
    G.HasExtensionPropertyUpTo d ↔
      ∀ s t : Finset V, Disjoint s t → #s + #t ≤ d → ∃ x, G.IsExtensionWitness s t x := by
  simp only [hasExtensionPropertyUpTo_def, isExtensionWitness_def]

/-- The extension property asks for a witness of every disjoint request. -/
theorem hasExtensionProperty_iff_exists_isExtensionWitness :
    G.HasExtensionProperty ↔ ∀ s t : Finset V, Disjoint s t → ∃ x, G.IsExtensionWitness s t x := by
  simp only [hasExtensionProperty_def, isExtensionWitness_def]

open Classical in
/-- The number of witnesses of the request `(s, t)` in `G` among the vertices of `c`. -/
noncomputable def witnessCount (G : SimpleGraph V) (s t c : Finset V) : ℕ :=
  #{x ∈ c | G.IsExtensionWitness s t x}

/-- The witness count is the number of witnesses in the candidate set, for any decidability
instance. -/
theorem witnessCount_eq_card_filter [DecidablePred (G.IsExtensionWitness s t)] :
    G.witnessCount s t c = #{x ∈ c | G.IsExtensionWitness s t x} := by
  rw [witnessCount]
  congr

/-- No candidate set has more witnesses than elements. -/
theorem witnessCount_le_card : G.witnessCount s t c ≤ #c := by
  classical
  rw [witnessCount_eq_card_filter]
  exact Finset.card_filter_le _ _

/-- The empty candidate set has no witnesses. -/
@[simp]
theorem witnessCount_empty : G.witnessCount s t ∅ = 0 := by
  simpa using (witnessCount_le_card (G := G) (s := s) (t := t) (c := ∅))

/-- The witness count vanishes exactly when no candidate is a witness. -/
theorem witnessCount_eq_zero_iff :
    G.witnessCount s t c = 0 ↔ ∀ x ∈ c, ¬ G.IsExtensionWitness s t x := by
  classical
  rw [witnessCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Every candidate of `c` is a witness exactly when the witness count is `#c`. -/
theorem witnessCount_eq_card_iff :
    G.witnessCount s t c = #c ↔ ∀ x ∈ c, G.IsExtensionWitness s t x := by
  classical
  rw [witnessCount_eq_card_filter, Finset.card_filter_eq_iff]

/-- The witness count is monotone in the candidate set. -/
theorem witnessCount_mono (h : c ⊆ c') : G.witnessCount s t c ≤ G.witnessCount s t c' := by
  classical
  simp only [witnessCount_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- The witness count is additive over disjoint candidate sets. -/
theorem witnessCount_union_of_disjoint [DecidableEq V] (h : Disjoint c c') :
    G.witnessCount s t (c ∪ c') = G.witnessCount s t c + G.witnessCount s t c' := by
  classical
  simp only [witnessCount_eq_card_filter]
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

end SimpleGraph
