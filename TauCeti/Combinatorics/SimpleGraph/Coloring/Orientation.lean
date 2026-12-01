/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Zigzag.Orientation
import TauCeti.Combinatorics.Quiver.GallaiRoy
import TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths

/-!
# Colourings and orientations: the theorem of Gallai, Roy and Vitaver

A colouring `C` of a simple graph by a linearly ordered type of colours orients each edge from its
end of smaller colour to its end of larger colour. Adjacent vertices have distinct colours, so
this chooses exactly one dart over each edge. Colours increase strictly along every directed path
of positive length, so the orientation is acyclic, and with `n` colours every directed path has
fewer than `n` arcs. Hence a `k`-colourable graph has an acyclic orientation with no directed path
of length `k`.

Conversely, by the theorem of Gallai, Roy and Vitaver, a graph with an orientation in which every
directed path without repeated vertices has fewer than `k` arcs is `k`-colourable. This is the
theorem for quivers, `TauCeti.Quiver.colorable_underlyingGraph_of_forall_length_lt`, applied to
the oriented quiver, whose underlying graph is the graph itself. So every orientation of a
nonempty graph, finite or infinite, that is colourable with finitely many colours has a directed
path without repeated vertices on at least `χ(G)` vertices, while the orientation of a colouring
by `χ(G)` colours has none on more.

The orientation of a colouring is the pullback, along `C : G →g ⊤`, of the orientation of the
complete graph on the colours by their linear order, so its path bounds come from the bounds for
that orientation.

## Main definitions

* `SimpleGraph.Coloring.orientation`: the orientation of `G` from smaller to larger colour.

## Main statements

* `SimpleGraph.Coloring.lt_of_path_of_length_pos_orientation`: colours increase strictly along
  a directed path of positive length.
* `SimpleGraph.Coloring.isAcyclic_orientation`: the orientation is acyclic.
* `SimpleGraph.Coloring.length_lt_card_of_path_orientation`: with finitely many colours, every
  directed path has fewer arcs than there are colours.
* `SimpleGraph.Coloring.orientation_eq_sourceSink`: for a colouring by `Bool`, the orientation
  is `SimpleGraph.Coloring.sourceSink`.
* `SimpleGraph.exists_isAcyclic_orientation_of_colorable`: a `k`-colourable graph has an acyclic
  orientation in which every directed path has fewer than `k` arcs.
* `SimpleGraph.colorable_of_forall_length_lt`: the theorem of Gallai, Roy and Vitaver; a graph
  with an orientation whose directed paths without repeated vertices have fewer than `k` arcs is
  `k`-colourable.
* `SimpleGraph.exists_path_chromaticNumber_le`: every orientation of a nonempty graph that is
  colourable with finitely many colours has a directed path without repeated vertices on at least
  `χ(G)` vertices.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, Theorem 10.1 and the remark
  after it, p. 174.
* R. Diestel, *Graph Theory*, Chapter 5, Exercise 18.
-/

public section

open TauCeti.DoubledQuiver

namespace SimpleGraph

variable {V α : Type*} {G : SimpleGraph V}

namespace Coloring

/-- The orientation of `G` defined by a colouring `C` by a linear order: each edge is directed
from its end of smaller colour to its end of larger colour. -/
def orientation [LinearOrder α] (C : G.Coloring α) : Orientation G :=
  (Orientation.ofLinearOrder (⊤ : SimpleGraph α)).comap C

/-- A dart belongs to the orientation of a colouring exactly when the colour of its first end is
smaller than the colour of its second end. -/
@[simp]
theorem mem_orientation_iff [LinearOrder α] (C : G.Coloring α) (d : G.Dart) :
    d ∈ C.orientation ↔ C d.fst < C d.snd := by
  simp [orientation]

/-- Along a directed path of positive length in the orientation of a colouring, the colour of the
start is smaller than the colour of the end. -/
theorem lt_of_path_of_length_pos_orientation [LinearOrder α] (C : G.Coloring α)
    {a b : OrientedQuiver G C.orientation} (p : Quiver.Path a b) (hp : 0 < p.length) :
    C ((OrientedQuiver.vertexEquiv G C.orientation).symm a) <
      C ((OrientedQuiver.vertexEquiv G C.orientation).symm b) := by
  have h := OrientedQuiver.lt_of_path_of_length_pos_ofLinearOrder (⊤ : SimpleGraph α)
    ((OrientedQuiver.map C fun d hd ↦ by simpa using hd).mapPath p)
    (by rwa [Prefunctor.length_mapPath])
  simpa using h

/-- The orientation of a colouring is acyclic. -/
theorem isAcyclic_orientation [LinearOrder α] (C : G.Coloring α) :
    TauCeti.Quiver.IsAcyclic (OrientedQuiver G C.orientation) :=
  (OrientedQuiver.map C fun d hd ↦ by simpa using hd).isAcyclic_of_codomain
    (OrientedQuiver.isAcyclic_ofLinearOrder ⊤)

/-- In the orientation of a colouring by finitely many colours, every directed path has fewer
arcs than there are colours. -/
theorem length_lt_card_of_path_orientation [LinearOrder α] [Fintype α] (C : G.Coloring α)
    {a b : OrientedQuiver G C.orientation} (p : Quiver.Path a b) :
    p.length < Fintype.card α := by
  have h := (OrientedQuiver.isAcyclic_ofLinearOrder (⊤ : SimpleGraph α)).length_lt_card
    ((OrientedQuiver.map C fun d hd ↦ by simpa using hd).mapPath p)
  rwa [Prefunctor.length_mapPath, Fintype.card_congr (OrientedQuiver.vertexEquiv _ _).symm] at h

/-- For a colouring by `Bool`, the orientation from smaller to larger colour directs each edge
toward its end of colour `true`. -/
theorem orientation_eq_sourceSink (C : G.Coloring Bool) : C.orientation = C.sourceSink := by
  ext d
  have h := C.valid d.adj
  rw [mem_orientation_iff, mem_sourceSink_iff]
  revert h
  cases C d.fst <;> cases C d.snd <;> decide

end Coloring

/-- A `k`-colourable graph has an acyclic orientation in which every directed path has fewer than
`k` arcs. The bound holds for all directed paths, not only for those with distinct vertices; see
`SimpleGraph.Coloring.length_lt_card_of_path_orientation`. -/
theorem exists_isAcyclic_orientation_of_colorable {k : ℕ} (hk : G.Colorable k) :
    ∃ o : Orientation G, TauCeti.Quiver.IsAcyclic (OrientedQuiver G o) ∧
      ∀ (a b : OrientedQuiver G o) (p : Quiver.Path a b), p.vertices.Nodup → p.length < k := by
  obtain ⟨C⟩ := hk
  exact ⟨C.orientation, C.isAcyclic_orientation, fun _ _ p _ ↦ by
    simpa using C.length_lt_card_of_path_orientation p⟩

/-- **The theorem of Gallai, Roy and Vitaver.** If every directed path without repeated vertices in
an orientation of `G` has fewer than `k` arcs, then `G` is `k`-colourable. No finiteness of `V` is
assumed. -/
theorem colorable_of_forall_length_lt {k : ℕ} (o : Orientation G)
    (h : ∀ (a b : OrientedQuiver G o) (p : Quiver.Path a b), p.vertices.Nodup → p.length < k) :
    G.Colorable k :=
  (TauCeti.Quiver.colorable_underlyingGraph_of_forall_length_lt h).of_hom
    (OrientedQuiver.underlyingGraphIso G o).toEmbedding.toHom

/-- Every orientation of a nonempty graph that is colourable with finitely many colours has a
directed path without repeated vertices whose number of vertices is at least the chromatic number.
No finiteness of `V` is assumed; a finite graph is colourable with finitely many colours by
`SimpleGraph.colorable_chromaticNumber_of_fintype`. -/
theorem exists_path_chromaticNumber_le [Nonempty V] {n : ℕ} (hG : G.Colorable n)
    (o : Orientation G) :
    ∃ (a b : OrientedQuiver G o) (p : Quiver.Path a b), p.vertices.Nodup ∧
      G.chromaticNumber ≤ p.vertices.length := by
  -- The chromatic number is `m + 1` for a natural number `m`, and `G` is not `m`-colourable.
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
    (hG.chromaticNumber_le.trans_lt (ENat.natCast_lt_top n)).ne
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := k) (by
    rintro rfl
    simpa [← hk] using hG.chromaticNumber_pos)
  have hm : ¬G.Colorable m :=
    (chromaticNumber_eq_iff_colorable_not_colorable.mp (hk.symm.trans (Nat.cast_succ m))).2
  -- So, by the theorem of Gallai, Roy and Vitaver, some directed path has at least `m` arcs.
  contrapose! hm
  exact colorable_of_forall_length_lt o fun a b p hp ↦ by
    simpa [← hk, p.vertices_length] using hm a b p hp

end SimpleGraph
