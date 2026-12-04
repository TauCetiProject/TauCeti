/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty

/-!
# Bounded extension properties of simple graphs

`SimpleGraph.HasExtensionPropertyUpTo` restricts the requests in the full
`SimpleGraph.HasExtensionProperty` to a given total size.
`SimpleGraph.HasExtensionPropertyUpTo.mono` lowers the bound, and
`SimpleGraph.hasExtensionProperty_iff` characterizes full extension by all finite bounds.

`SimpleGraph.IsExtensionWitness` names a single vertex serving a request, so that bounded
extension asks for a witness of every small disjoint request
(`SimpleGraph.hasExtensionPropertyUpTo_iff_exists_isExtensionWitness`). Whether one vertex is a
witness depends only on its adjacencies to the finitely many vertices of the request, which is what
makes the witness events of distinct vertices independent in a binomial random graph.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- A vertex `z` witnesses the extension request `(s, t)` in `G` if it lies outside `t`, is
adjacent to every vertex of `s` and to no vertex of `t`. The absence of loops also forces `z`
outside `s` (`SimpleGraph.IsExtensionWitness.notMem_left`). -/
def IsExtensionWitness (G : SimpleGraph V) (s t : Finset V) (z : V) : Prop :=
  z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬ G.Adj z w

/-- A witness lies outside the negative set, is adjacent to all of the positive set and to none
of the negative set. -/
theorem isExtensionWitness_iff {G : SimpleGraph V} {s t : Finset V} {z : V} :
    G.IsExtensionWitness s t z ↔ z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬ G.Adj z w :=
  Iff.rfl

/-- Every vertex witnesses the empty request. -/
@[simp]
theorem isExtensionWitness_empty_empty (G : SimpleGraph V) (z : V) :
    G.IsExtensionWitness ∅ ∅ z := by
  simp [isExtensionWitness_iff]

/-- A witness lies outside the positive set, since simple graphs have no loops. -/
theorem IsExtensionWitness.notMem_left {G : SimpleGraph V} {s t : Finset V} {z : V}
    (h : G.IsExtensionWitness s t z) : z ∉ s :=
  fun hz => G.irrefl (h.2.1 z hz)

/-- A witness lies outside the negative set. -/
theorem IsExtensionWitness.notMem_right {G : SimpleGraph V} {s t : Finset V} {z : V}
    (h : G.IsExtensionWitness s t z) : z ∉ t :=
  h.1

/-- A witness of a request witnesses every smaller request. -/
theorem IsExtensionWitness.mono {G : SimpleGraph V} {s t s' t' : Finset V} {z : V}
    (h : G.IsExtensionWitness s t z) (hs : s' ⊆ s) (ht : t' ⊆ t) :
    G.IsExtensionWitness s' t' z :=
  ⟨fun hz => h.1 (ht hz), fun u hu => h.2.1 u (hs hu), fun w hw => h.2.2 w (ht hw)⟩

/-- A graph has the extension property up to `d` if each pair of disjoint finite vertex sets
`s` and `t` with total size at most `d` has a witness outside `t` adjacent to every vertex
of `s` and to no vertex of `t`. The absence of loops also forces the witness outside `s`. -/
def HasExtensionPropertyUpTo (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ s t : Finset V, Disjoint s t → s.card + t.card ≤ d →
    ∃ z, z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬ G.Adj z w

/-- Bounded extension is the existence of a witness for every disjoint request of size
at most `d`. -/
theorem hasExtensionPropertyUpTo_def (G : SimpleGraph V) (d : ℕ) :
    G.HasExtensionPropertyUpTo d ↔
      ∀ s t : Finset V, Disjoint s t → s.card + t.card ≤ d →
        ∃ z, z ∉ t ∧ (∀ u ∈ s, G.Adj z u) ∧ ∀ w ∈ t, ¬ G.Adj z w := Iff.rfl

/-- Bounded extension asks for a witness of every disjoint request of size at most `d`. -/
theorem hasExtensionPropertyUpTo_iff_exists_isExtensionWitness (G : SimpleGraph V) (d : ℕ) :
    G.HasExtensionPropertyUpTo d ↔
      ∀ s t : Finset V, Disjoint s t → s.card + t.card ≤ d → ∃ z, G.IsExtensionWitness s t z :=
  Iff.rfl

/-- The bounded extension property becomes stronger as the bound increases. -/
theorem hasExtensionPropertyUpTo_antitone (G : SimpleGraph V) :
    Antitone G.HasExtensionPropertyUpTo := by
  intro d d' hd
  simp only [hasExtensionPropertyUpTo_def]
  intro h s t hst hcard
  exact h s t hst (hcard.trans hd)

/-- Bounded extension at `d'` gives bounded extension at every smaller bound `d`. -/
theorem HasExtensionPropertyUpTo.mono {G : SimpleGraph V} {d d' : ℕ}
    (h : G.HasExtensionPropertyUpTo d') (hd : d ≤ d') : G.HasExtensionPropertyUpTo d :=
  hasExtensionPropertyUpTo_antitone G hd h

/-- A graph with the full extension property has the bounded extension property at any bound. -/
theorem HasExtensionProperty.hasExtensionPropertyUpTo {G : SimpleGraph V}
    (h : G.HasExtensionProperty) (d : ℕ) : G.HasExtensionPropertyUpTo d := by
  simp only [hasExtensionProperty_def] at h
  simp only [hasExtensionPropertyUpTo_def]
  intro s t hst _
  exact h s t hst

/-- A graph has the full extension property if and only if it has the bounded extension
property at every bound `d`. -/
theorem hasExtensionProperty_iff (G : SimpleGraph V) :
    G.HasExtensionProperty ↔ ∀ d, G.HasExtensionPropertyUpTo d := by
  refine ⟨fun h d ↦ h.hasExtensionPropertyUpTo d, ?_⟩
  simp only [hasExtensionProperty_def, hasExtensionPropertyUpTo_def]
  intro h s t hst
  exact h (s.card + t.card) s t hst le_rfl

end SimpleGraph
