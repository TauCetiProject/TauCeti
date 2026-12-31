/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.Combinatorics.Graph.Serre.OfEnds
public import TauCeti.Combinatorics.Graph.Serre.Path.Basic

import Mathlib.Data.List.Rotate

/-!
# Dart-list walks and closed walks in a Serre graph

This file packages the dart lists of paths in a Serre graph `Γ` as the predicates `IsWalk` and
`IsClosedWalk`, providing list-level composition, reversal, and cyclic-rotation lemmas built on
`SerreGraph.Path.darts` and `SerreGraph.exists_path_darts_eq`.

For the Serre graph `SerreGraph.ofEnds src tgt` of a directed multigraph, dart lists are words
`w : List (E × Bool)` whose reversal is Mathlib's `FreeGroup.invRev`; this file also defines the
edge support `SerreGraph.edgeSupport w` and proves its simp lemmas under concatenation, reversal,
and rotation.
-/

public section

namespace TauCeti.SerreGraph

section General

variable (Γ : SerreGraph)

/-- Predicate asserting that `w` is the dart list of a path from `u` to `v` in `Γ`. -/
def IsWalk (u v : Γ.V) (w : List Γ.E) : Prop :=
  ∃ p : Γ.Path u v, Path.darts Γ p = w

/-- A word is a walk from `u` to `v` iff it is the dart list of a path from `u` to `v`. -/
theorem isWalk_iff {u v : Γ.V} {w : List Γ.E} :
    Γ.IsWalk u v w ↔ ∃ p : Γ.Path u v, Path.darts Γ p = w :=
  Iff.rfl

/-- `w` is a walk from `u` to `v` iff consecutive darts are composable: `u` followed by the
targets of `w` equals the sources of `w` followed by `v`. -/
theorem isWalk_iff_cons_map_tgt {u v : Γ.V} {w : List Γ.E} :
    Γ.IsWalk u v w ↔ u :: w.map Γ.tgt = w.map Γ.src ++ [v] :=
  ⟨fun ⟨p, hp⟩ => hp ▸ Path.cons_map_tgt_darts Γ p, exists_path_darts_eq Γ w⟩

@[simp]
theorem isWalk_nil_iff {u v : Γ.V} : Γ.IsWalk u v [] ↔ u = v := by
  simp [isWalk_iff_cons_map_tgt]

@[simp]
theorem isWalk_cons_iff {u v : Γ.V} {d : Γ.E} {l : List Γ.E} :
    Γ.IsWalk u v (d :: l) ↔ Γ.src d = u ∧ Γ.IsWalk (Γ.tgt d) v l := by
  simp only [isWalk_iff_cons_map_tgt, List.map_cons, List.cons_append, List.cons.injEq, eq_comm]

/-- Concatenating a walk from `u` to `v` and a walk from `v` to `w` yields a walk from `u` to
`w`. -/
theorem IsWalk.append {u v w : Γ.V} {l₁ l₂ : List Γ.E}
    (h₁ : Γ.IsWalk u v l₁) (h₂ : Γ.IsWalk v w l₂) : Γ.IsWalk u w (l₁ ++ l₂) := by
  let := Γ.toQuiver
  obtain ⟨p₁, rfl⟩ := h₁
  obtain ⟨p₂, rfl⟩ := h₂
  exact ⟨p₁.comp p₂, Path.darts_comp Γ p₁ p₂⟩

/-- A concatenated word is a walk iff it splits at some intermediate vertex into two walks. -/
theorem isWalk_append_iff {u w : Γ.V} {l₁ l₂ : List Γ.E} :
    Γ.IsWalk u w (l₁ ++ l₂) ↔ ∃ v, Γ.IsWalk u v l₁ ∧ Γ.IsWalk v w l₂ := by
  induction l₁ generalizing u with
  | nil => simp
  | cons d l₁ ih =>
    simp only [List.cons_append, isWalk_cons_iff, ih]
    constructor
    · rintro ⟨hd, v, h₁, h₂⟩
      exact ⟨v, ⟨hd, h₁⟩, h₂⟩
    · rintro ⟨v, ⟨hd, h₁⟩, h₂⟩
      exact ⟨hd, v, h₁, h₂⟩

/-- Reversing a walk from `u` to `v` yields a walk from `v` to `u`. -/
theorem IsWalk.reverse {u v : Γ.V} {l : List Γ.E} (h : Γ.IsWalk u v l) :
    Γ.IsWalk v u (l.map Γ.rev).reverse := by
  let := Γ.toQuiver
  let := Γ.toQuiverHasInvolutiveReverse
  obtain ⟨p, rfl⟩ := h
  refine ⟨p.reverse, ?_⟩
  rw [Path.darts_reverse, List.map_reverse]

@[simp]
theorem isWalk_reverse_iff {u v : Γ.V} {l : List Γ.E} :
    Γ.IsWalk v u (l.map Γ.rev).reverse ↔ Γ.IsWalk u v l :=
  ⟨fun h => by
    have h' := h.reverse Γ
    simpa [List.map_reverse, List.map_map, Function.comp_def, Γ.rev_rev] using h',
   IsWalk.reverse Γ⟩

/-- Predicate asserting that `w` is a closed walk based at some vertex of `Γ`. -/
def IsClosedWalk (w : List Γ.E) : Prop :=
  ∃ v, Γ.IsWalk v v w

/-- A word is a closed walk iff there exists a base vertex at which it is a walk to itself. -/
theorem isClosedWalk_iff {w : List Γ.E} : Γ.IsClosedWalk w ↔ ∃ v, Γ.IsWalk v v w :=
  Iff.rfl

/-- A walk from a vertex `v` to itself is a closed walk. -/
theorem IsClosedWalk.of_isWalk {v : Γ.V} {w : List Γ.E} (h : Γ.IsWalk v v w) :
    Γ.IsClosedWalk w :=
  ⟨v, h⟩

/-- The empty word is a closed walk at any vertex. -/
theorem IsClosedWalk.nil (v : Γ.V) : Γ.IsClosedWalk ([] : List Γ.E) := by
  let := Γ.toQuiver
  exact ⟨v, ⟨.nil, Path.darts_nil Γ v⟩⟩

/-- Reversing a closed walk yields a closed walk. -/
theorem IsClosedWalk.reverse {w : List Γ.E} (h : Γ.IsClosedWalk w) :
    Γ.IsClosedWalk (w.map Γ.rev).reverse :=
  let ⟨v, hv⟩ := h
  ⟨v, hv.reverse Γ⟩

@[simp]
theorem isClosedWalk_reverse_iff {w : List Γ.E} :
    Γ.IsClosedWalk (w.map Γ.rev).reverse ↔ Γ.IsClosedWalk w :=
  ⟨fun h => by
    have h' := h.reverse Γ
    simpa [List.map_reverse, List.map_map, Function.comp_def, Γ.rev_rev] using h',
   IsClosedWalk.reverse Γ⟩

/-- Cyclically swapping the two pieces of a closed walk yields a closed walk. -/
theorem IsClosedWalk.append_comm {w₁ w₂ : List Γ.E} (h : Γ.IsClosedWalk (w₁ ++ w₂)) :
    Γ.IsClosedWalk (w₂ ++ w₁) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, h₁, h₂⟩ := (isWalk_append_iff Γ).mp hu
  exact ⟨v, h₂.append Γ h₁⟩

/-- Cyclically rotating a closed walk yields a closed walk. -/
theorem IsClosedWalk.rotate {w : List Γ.E} (h : Γ.IsClosedWalk w) (k : ℕ) :
    Γ.IsClosedWalk (w.rotate k) := by
  rw [List.rotate_eq_drop_append_take_mod]
  exact IsClosedWalk.append_comm Γ (by rwa [List.take_append_drop])

@[simp]
theorem isClosedWalk_rotate_iff {w : List Γ.E} {k : ℕ} :
    Γ.IsClosedWalk (w.rotate k) ↔ Γ.IsClosedWalk w := by
  refine ⟨fun h => ?_, fun h => h.rotate Γ k⟩
  rw [List.rotate_eq_drop_append_take_mod] at h
  have h' := IsClosedWalk.append_comm Γ h
  rwa [List.take_append_drop] at h'

end General

section OfEnds

variable {V E : Type*}

/-- The finite set of underlying edges appearing in a boundary word. -/
def edgeSupport [DecidableEq E] (w : List (E × Bool)) : Finset E :=
  (w.map Prod.fst).toFinset

@[simp]
theorem mem_edgeSupport_iff [DecidableEq E] {w : List (E × Bool)} {e : E} :
    e ∈ edgeSupport w ↔ ∃ d ∈ w, d.1 = e := by
  simp [edgeSupport]

@[simp]
theorem edgeSupport_nil [DecidableEq E] :
    edgeSupport ([] : List (E × Bool)) = ∅ := by
  simp [edgeSupport]

@[simp]
theorem edgeSupport_cons [DecidableEq E] (d : E × Bool) (w : List (E × Bool)) :
    edgeSupport (d :: w) = insert d.1 (edgeSupport w) := by
  simp [edgeSupport]

@[simp]
theorem edgeSupport_append [DecidableEq E] (w₁ w₂ : List (E × Bool)) :
    edgeSupport (w₁ ++ w₂) = edgeSupport w₁ ∪ edgeSupport w₂ := by
  simp [edgeSupport]

@[simp]
theorem edgeSupport_invRev [DecidableEq E] (w : List (E × Bool)) :
    edgeSupport (FreeGroup.invRev w) = edgeSupport w := by
  ext e
  simp only [mem_edgeSupport_iff, FreeGroup.invRev, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨(d.1, !d.2), ⟨d, hd, rfl⟩, rfl⟩

@[simp]
theorem edgeSupport_rotate [DecidableEq E] (w : List (E × Bool)) (k : ℕ) :
    edgeSupport (w.rotate k) = edgeSupport w := by
  ext e
  simp [mem_edgeSupport_iff, List.mem_rotate]

/-- Reversing a walk in `ofEnds src tgt` via `FreeGroup.invRev` swaps its endpoints. -/
theorem IsWalk.invRev {src tgt : E → V} {u v : V} {l : List (E × Bool)}
    (h : (ofEnds src tgt).IsWalk u v l) :
    (ofEnds src tgt).IsWalk v u (FreeGroup.invRev l) := by
  simpa [FreeGroup.invRev] using h.reverse (ofEnds src tgt)

@[simp]
theorem isWalk_ofEnds_invRev_iff {src tgt : E → V} {u v : V} {l : List (E × Bool)} :
    (ofEnds src tgt).IsWalk v u (FreeGroup.invRev l) ↔ (ofEnds src tgt).IsWalk u v l :=
  ⟨fun h => by simpa [FreeGroup.invRev_invRev] using h.invRev, IsWalk.invRev⟩

/-- Reversing a closed walk in `ofEnds src tgt` via `FreeGroup.invRev` preserves closedness. -/
theorem IsClosedWalk.invRev {src tgt : E → V} {w : List (E × Bool)}
    (h : (ofEnds src tgt).IsClosedWalk w) :
    (ofEnds src tgt).IsClosedWalk (FreeGroup.invRev w) :=
  let ⟨v, hv⟩ := h
  ⟨v, hv.invRev⟩

@[simp]
theorem isClosedWalk_ofEnds_invRev_iff {src tgt : E → V} {w : List (E × Bool)} :
    (ofEnds src tgt).IsClosedWalk (FreeGroup.invRev w) ↔ (ofEnds src tgt).IsClosedWalk w :=
  ⟨fun h => by simpa [FreeGroup.invRev_invRev] using h.invRev, IsClosedWalk.invRev⟩

end OfEnds

end TauCeti.SerreGraph
