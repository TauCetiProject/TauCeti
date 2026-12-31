/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.Combinatorics.Graph.Serre.OfEnds
public import TauCeti.Combinatorics.Graph.Serre.Path.Basic
public import TauCeti.Combinatorics.MultiDigraph.Walk

/-!
# Multidigraph walks and dart-list reversal in a Serre graph

A Serre graph `Γ` forgets its reversal to an underlying multidigraph `Γ.toMultiDigraph`, allowing
`TauCeti.MultiDigraph.IsWalk` and `TauCeti.MultiDigraph.IsClosedWalk` to express dart-list walks
and closed walks without duplicating nil, cons, append, or rotation lemmas. This file proves the
bridge between `Γ.toMultiDigraph.IsWalk` and existence of a Serre path with the specified darts
(`isWalk_toMultiDigraph_iff_exists_path`), together with reversal invariance for walks and closed
walks.

For the Serre graph `SerreGraph.ofEnds src tgt` of a directed multigraph, dart lists are words
`w : List (E × Bool)` whose reversal is Mathlib's `FreeGroup.invRev`; this file also defines the
edge support `SerreGraph.edgeSupport w` and proves its simp lemmas under concatenation, reversal,
and rotation.
-/

public section

namespace TauCeti.SerreGraph

section General

variable (Γ : SerreGraph)

/-- The underlying directed multigraph of a Serre graph, forgetting the edge reversal. -/
@[expose] def toMultiDigraph : MultiDigraph Γ.V Γ.E where
  src := Γ.src
  tgt := Γ.tgt

@[simp]
theorem toMultiDigraph_src (d : Γ.E) : Γ.toMultiDigraph.src d = Γ.src d :=
  (rfl)

@[simp]
theorem toMultiDigraph_tgt (d : Γ.E) : Γ.toMultiDigraph.tgt d = Γ.tgt d :=
  (rfl)

/-- `w` is a walk from `u` to `v` in `Γ.toMultiDigraph` iff consecutive darts are composable: `u`
followed by the targets of `w` equals the sources of `w` followed by `v`. -/
theorem isWalk_toMultiDigraph_iff_cons_map_tgt {u v : Γ.V} {w : List Γ.E} :
    Γ.toMultiDigraph.IsWalk u v w ↔ u :: w.map Γ.tgt = w.map Γ.src ++ [v] := by
  induction w generalizing u with
  | nil => simp [MultiDigraph.isWalk_nil]
  | cons d l ih =>
    simp only [MultiDigraph.isWalk_cons, toMultiDigraph_src, toMultiDigraph_tgt, ih,
      List.map_cons, List.cons_append, List.cons.injEq, eq_comm]

/-- A word is a walk from `u` to `v` in `Γ.toMultiDigraph` iff it is the dart list of a path from
`u` to `v` in `Γ`. -/
theorem isWalk_toMultiDigraph_iff_exists_path {u v : Γ.V} {w : List Γ.E} :
    Γ.toMultiDigraph.IsWalk u v w ↔ ∃ p : Γ.Path u v, Path.darts Γ p = w := by
  rw [isWalk_toMultiDigraph_iff_cons_map_tgt]
  exact ⟨exists_path_darts_eq Γ w, fun ⟨p, hp⟩ => hp ▸ Path.cons_map_tgt_darts Γ p⟩

/-- Reversing a walk from `u` to `v` in `Γ.toMultiDigraph` yields a walk from `v` to `u`. -/
theorem isWalk_toMultiDigraph_reverse {u v : Γ.V} {l : List Γ.E}
    (h : Γ.toMultiDigraph.IsWalk u v l) :
    Γ.toMultiDigraph.IsWalk v u (l.map Γ.rev).reverse := by
  let := Γ.toQuiver
  let := Γ.toQuiverHasInvolutiveReverse
  obtain ⟨p, rfl⟩ := (isWalk_toMultiDigraph_iff_exists_path Γ).mp h
  refine (isWalk_toMultiDigraph_iff_exists_path Γ).mpr ⟨p.reverse, ?_⟩
  rw [Path.darts_reverse, List.map_reverse]

@[simp]
theorem isWalk_toMultiDigraph_reverse_iff {u v : Γ.V} {l : List Γ.E} :
    Γ.toMultiDigraph.IsWalk v u (l.map Γ.rev).reverse ↔ Γ.toMultiDigraph.IsWalk u v l :=
  ⟨fun h => by
    have h' := isWalk_toMultiDigraph_reverse Γ h
    simpa [List.map_reverse, List.map_map, Function.comp_def, Γ.rev_rev] using h',
   isWalk_toMultiDigraph_reverse Γ⟩

/-- Reversing a closed walk in `Γ.toMultiDigraph` yields a closed walk. -/
theorem isClosedWalk_toMultiDigraph_reverse {w : List Γ.E}
    (h : Γ.toMultiDigraph.IsClosedWalk w) :
    Γ.toMultiDigraph.IsClosedWalk (w.map Γ.rev).reverse := by
  obtain ⟨v, hv⟩ := MultiDigraph.isClosedWalk_iff.mp h
  exact MultiDigraph.IsClosedWalk.of_isWalk (isWalk_toMultiDigraph_reverse Γ hv)

@[simp]
theorem isClosedWalk_toMultiDigraph_reverse_iff {w : List Γ.E} :
    Γ.toMultiDigraph.IsClosedWalk (w.map Γ.rev).reverse ↔ Γ.toMultiDigraph.IsClosedWalk w :=
  ⟨fun h => by
    have h' := isClosedWalk_toMultiDigraph_reverse Γ h
    simpa [List.map_reverse, List.map_map, Function.comp_def, Γ.rev_rev] using h',
   isClosedWalk_toMultiDigraph_reverse Γ⟩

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

/-- Reversing a walk in `(ofEnds src tgt).toMultiDigraph` via `FreeGroup.invRev` swaps its
endpoints. -/
@[simp]
theorem isWalk_toMultiDigraph_ofEnds_invRev_iff {src tgt : E → V} {u v : V}
    {l : List (E × Bool)} :
    (ofEnds src tgt).toMultiDigraph.IsWalk v u (FreeGroup.invRev l) ↔
      (ofEnds src tgt).toMultiDigraph.IsWalk u v l := by
  simpa [FreeGroup.invRev, ofEnds_rev] using
    isWalk_toMultiDigraph_reverse_iff (ofEnds src tgt) (u := u) (v := v) (l := l)

/-- Reversing a closed walk in `(ofEnds src tgt).toMultiDigraph` via `FreeGroup.invRev` preserves
closedness. -/
@[simp]
theorem isClosedWalk_toMultiDigraph_ofEnds_invRev_iff {src tgt : E → V} {w : List (E × Bool)} :
    (ofEnds src tgt).toMultiDigraph.IsClosedWalk (FreeGroup.invRev w) ↔
      (ofEnds src tgt).toMultiDigraph.IsClosedWalk w := by
  simpa [FreeGroup.invRev, ofEnds_rev] using
    isClosedWalk_toMultiDigraph_reverse_iff (ofEnds src tgt) (w := w)

end OfEnds

end TauCeti.SerreGraph
