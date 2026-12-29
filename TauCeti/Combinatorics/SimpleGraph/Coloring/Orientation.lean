/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.Vertices
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Orientation
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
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
* `SimpleGraph.IsIndepSet.bijOn_orientation_comap_induce_compl`: for an independent set `S`, an
  acyclic orientation of `G[Sᶜ]` extends uniquely to one of `G` in which every vertex of `S` is a
  source.
* `SimpleGraph.colorable_of_forall_length_lt`: the theorem of Gallai, Roy and Vitaver; a graph
  with an orientation whose directed paths without repeated vertices have fewer than `k` arcs is
  `k`-colourable.
* `SimpleGraph.exists_path_chromaticNumber_le`: every orientation of a nonempty graph that is
  colourable with finitely many colours has a directed path without repeated vertices on at least
  `χ(G)` vertices.
* `SimpleGraph.Coloring.isGreatest_nodupPathLengths_orientation` gives a maximum of `k` arcs for
  paths without repetitions under an optimal colouring by `k + 1` linearly ordered colours.
* `TauCeti.DoubledQuiver.Orientation.isGreatest_nodupPathLengths_top` shows that every orientation
  of a complete graph on `k + 1` vertices has a directed path through all its vertices.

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

/-- If `S` is independent, restriction to the vertices outside `S` is a bijection from the acyclic
orientations of `G` in which every vertex of `S` is a source onto the acyclic orientations of
`G[Sᶜ]`. -/
theorem IsIndepSet.bijOn_orientation_comap_induce_compl {S : Set V} (hS : G.IsIndepSet S) :
    Set.BijOn (Orientation.comap (Embedding.induce Sᶜ).toHom)
      {o : Orientation G | TauCeti.Quiver.IsAcyclic (OrientedQuiver G o) ∧
        ∀ d : G.Dart, d.fst ∈ S → d ∈ o}
      {o | TauCeti.Quiver.IsAcyclic (OrientedQuiver (G.induce Sᶜ) o)} := by
  classical
  refine ⟨fun o ho ↦ ?_, fun o₁ h₁ o₂ h₂ h ↦ ?_, fun o ho ↦ ?_⟩
  · exact (OrientedQuiver.map (Embedding.induce Sᶜ).toHom
      fun d hd ↦ by simpa using hd).isAcyclic_of_codomain ho.1
  · ext d
    by_cases hf : d.fst ∈ S
    · exact iff_of_true (h₁.2 d hf) (h₂.2 d hf)
    by_cases hs : d.snd ∈ S
    · exact iff_of_false ((o₁.symm_mem_iff_notMem d).1 (h₁.2 d.symm hs))
        ((o₂.symm_mem_iff_notMem d).1 (h₂.2 d.symm hs))
    simpa using SetLike.ext_iff.1 h ⟨(⟨d.fst, hf⟩, ⟨d.snd, hs⟩), d.adj⟩
  · -- Put the vertices of `S` below all others in a linear order that induces `o`.
    obtain ⟨_, rfl⟩ := (OrientedQuiver.isAcyclic_iff_exists_ofLinearOrder_eq _ o).1 ho
    let C : G.Coloring (WithBot ↥Sᶜ) :=
      Coloring.mk (fun v ↦ if h : v ∈ S then ⊥ else ((⟨v, h⟩ : ↥Sᶜ) : WithBot ↥Sᶜ)) <| by
        intro v w hvw
        by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
        · exact absurd hvw (hS hv hw hvw.ne)
        all_goals simp [hv, hw, hvw.ne]
    have hC (v : V) : C v = if h : v ∈ S then ⊥ else ((⟨v, h⟩ : ↥Sᶜ) : WithBot ↥Sᶜ) := rfl
    refine ⟨C.orientation, ⟨C.isAcyclic_orientation, fun d hd ↦ ?_⟩, ?_⟩
    · have hs : d.snd ∉ S := fun hs ↦ hS hd hs d.fst_ne_snd d.adj
      simp [hC, hd, hs]
    · ext d
      have hf : (d.fst : V) ∉ S := d.fst.property
      have hs : (d.snd : V) ∉ S := d.snd.property
      simp [hC, hf, hs]

/-- **The theorem of Gallai, Roy and Vitaver.** If every directed path without repeated vertices in
an orientation of `G` has fewer than `k` arcs, then `G` is `k`-colourable. No finiteness of `V` is
assumed. -/
theorem colorable_of_forall_length_lt {k : ℕ} (o : Orientation G)
    (h : ∀ (a b : OrientedQuiver G o) (p : Quiver.Path a b), p.vertices.Nodup → p.length < k) :
    G.Colorable k :=
  (TauCeti.Quiver.colorable_underlyingGraph_of_forall_length_lt h).of_hom
    (OrientedQuiver.underlyingGraphIso G o).toHom

/-- Every orientation of a nonempty graph that is colourable with finitely many colours has a
directed path without repeated vertices whose number of vertices is at least the chromatic number.
No finiteness of `V` is assumed; a finite graph is colourable with finitely many colours by
`SimpleGraph.colorable_chromaticNumber_of_fintype`. -/
theorem exists_path_chromaticNumber_le [Nonempty V] {n : ℕ} (hG : G.Colorable n)
    (o : Orientation G) :
    ∃ (a b : OrientedQuiver G o) (p : Quiver.Path a b), p.vertices.Nodup ∧
      G.chromaticNumber ≤ p.vertices.length := by
  have : Nonempty (OrientedQuiver G o) := (OrientedQuiver.vertexEquiv G o).symm.nonempty
  simpa only [chromaticNumber_congr (OrientedQuiver.underlyingGraphIso G o)] using
    TauCeti.Quiver.exists_path_chromaticNumber_underlyingGraph_le
      (hG.of_hom (OrientedQuiver.underlyingGraphIso G o).symm.toHom)

end SimpleGraph

open SimpleGraph TauCeti.Quiver

namespace TauCeti.DoubledQuiver.Orientation

/-- If `G` is not `k`-colourable and no directed path with distinct vertices has more
than `k` arcs, the maximum length of such a path is exactly `k`. -/
theorem isGreatest_nodupPathLengths_of_not_colorable {V : Type*} {G : SimpleGraph V}
    (o : Orientation G) {k : ℕ} (hk : ¬G.Colorable k)
    (bound : ∀ (a b : OrientedQuiver G o) (p : Quiver.Path a b),
      p.vertices.Nodup → p.length ≤ k) :
    IsGreatest (nodupPathLengths (OrientedQuiver G o)) k :=
  TauCeti.Quiver.isGreatest_nodupPathLengths_of_not_colorable
    (fun h ↦ hk (h.of_hom (OrientedQuiver.underlyingGraphIso G o).toHom)) bound

/-- In every orientation of a complete graph on `k + 1` vertices, the longest directed paths
without repetitions have `k` arcs (Bondy–Murty, Corollary 10.1). -/
theorem isGreatest_nodupPathLengths_top {V : Type*} [Fintype V] {k : ℕ}
    (o : Orientation (⊤ : SimpleGraph V)) (hV : Fintype.card V = k + 1) :
    IsGreatest (nodupPathLengths (OrientedQuiver _ o)) k := by
  refine o.isGreatest_nodupPathLengths_of_not_colorable ?_ fun a b p hp ↦ ?_
  · rw [← chromaticNumber_le_iff_colorable, chromaticNumber_top, hV, Nat.cast_le]
    exact Nat.not_succ_le_self k
  simpa [hV] using o.vertices_length_le_card_of_nodup hp

end TauCeti.DoubledQuiver.Orientation

namespace SimpleGraph.Coloring

/-- If a graph is not `k`-colourable, orienting it from lower to higher colour using at most
`k + 1` colours gives longest directed paths without repetitions of length `k` arcs. -/
theorem isGreatest_nodupPathLengths_orientation {V α : Type*} [LinearOrder α] [Fintype α]
    {G : SimpleGraph V} (C : G.Coloring α) {k : ℕ} (hk : ¬G.Colorable k)
    (hα : Fintype.card α ≤ k + 1) :
    IsGreatest (nodupPathLengths (OrientedQuiver G C.orientation)) k := by
  refine C.orientation.isGreatest_nodupPathLengths_of_not_colorable hk fun a b p _ ↦ ?_
  exact Nat.le_of_lt_succ ((C.length_lt_card_of_path_orientation p).trans_le hα)

/-- Orienting an odd cycle of order at least three from lower to higher colour in a linearly
ordered palette of at most three colours gives longest directed paths of two arcs. -/
theorem isGreatest_nodupPathLengths_orientation_cycleGraph_of_odd {n : ℕ} {α : Type*}
    [LinearOrder α] [Fintype α] (C : (cycleGraph n).Coloring α)
    (hn : 2 ≤ n) (ho : Odd n) (hα : Fintype.card α ≤ 3 := by simp) :
    IsGreatest (nodupPathLengths (OrientedQuiver _ C.orientation)) 2 :=
  C.isGreatest_nodupPathLengths_orientation
    (by norm_num [← chromaticNumber_le_iff_colorable, chromaticNumber_cycleGraph_of_odd n hn ho]) hα

end SimpleGraph.Coloring
