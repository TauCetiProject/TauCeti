/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge

/-!
# Edge-colourings of regular graphs of odd order

In a proper edge-colouring the edges at a vertex receive pairwise distinct colours. For a
`d`-regular graph coloured by `Fin d`, every colour therefore occurs exactly once at every vertex,
so each colour class is a perfect matching. A perfect matching covers an even number of vertices,
so a `d`-regular graph with `d ≥ 1` on an odd number of vertices is not edge-colourable by `d`
colours, and its chromatic index exceeds `d` (Bondy–Murty, Exercise 6.2.2, p. 96). In particular a
complete graph on an odd number `n ≥ 3` of vertices has chromatic index greater than `n - 1`
(Bondy–Murty, Exercise 6.2.1, p. 96).

## Main declarations

* `SimpleGraph.EdgeColoring.injective_neighborSet`: the colours at a vertex are distinct.
* `SimpleGraph.EdgeColoring.colorClassSubgraph`: the edges of one colour, as a subgraph.
* `SimpleGraph.EdgeColoring.isPerfectMatching_colorClassSubgraph`: for a `d`-regular graph
  coloured by `Fin d`, every colour class is a perfect matching.
* `SimpleGraph.not_edgeColorable_of_isRegularOfDegree` and
  `SimpleGraph.lt_chromaticIndex_of_isRegularOfDegree`: a `d`-regular graph with `d ≠ 0` on an odd
  number of vertices needs more than `d` colours.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace EdgeColoring

variable {C : Type*}

/-- In a proper edge-colouring, the edges at a vertex `v` receive pairwise distinct colours. -/
theorem injective_neighborSet (c : G.EdgeColoring C) (v : V) :
    Function.Injective fun w : G.neighborSet v ↦ c ⟨s(v, w), w.property⟩ := by
  intro w₁ w₂ h
  by_contra hne
  refine c.valid ?_ h
  rw [lineGraph_adj_iff_exists]
  exact ⟨fun heq ↦ hne (Subtype.ext (Sym2.congr_right.1 (congrArg Subtype.val heq))), v,
    Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

/-- The spanning subgraph of the edges of colour `i` in an edge-colouring `c`. -/
def colorClassSubgraph (c : G.EdgeColoring C) (i : C) : G.Subgraph where
  verts := Set.univ
  Adj u w := ∃ h : G.Adj u w, c ⟨s(u, w), h⟩ = i
  adj_sub := fun ⟨h, _⟩ ↦ h
  edge_vert := fun _ ↦ Set.mem_univ _
  symm := ⟨fun u w ⟨h, hc⟩ ↦ ⟨h.symm, by
    rwa [show (⟨s(w, u), h.symm⟩ : G.edgeSet) = ⟨s(u, w), h⟩ from
      Subtype.ext Sym2.eq_swap]⟩⟩

/-- For a `d`-regular graph edge-coloured by `Fin d`, every colour occurs exactly once at every
vertex, so each colour class is a perfect matching. -/
theorem isPerfectMatching_colorClassSubgraph [G.LocallyFinite] {d : ℕ}
    (hG : G.IsRegularOfDegree d) (c : G.EdgeColoring (Fin d)) (i : Fin d) :
    (colorClassSubgraph c i).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  have hbij : Function.Bijective fun w : G.neighborSet v ↦ c ⟨s(v, w), w.property⟩ :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨injective_neighborSet c v, by simp [hG.degree_eq v]⟩
  obtain ⟨w, hw⟩ := hbij.2 i
  refine ⟨w, ⟨w.property, hw⟩, fun u ⟨hu, hcu⟩ ↦ ?_⟩
  exact congrArg Subtype.val
    (injective_neighborSet c v (a₁ := ⟨u, hu⟩) (a₂ := w) (hcu.trans hw.symm))

end EdgeColoring

/-- A `d`-regular graph with `d ≠ 0` on an odd number of vertices is not edge-colourable by `d`
colours: each colour class would be a perfect matching. -/
theorem not_edgeColorable_of_isRegularOfDegree [Fintype V] [G.LocallyFinite] {d : ℕ}
    (hG : G.IsRegularOfDegree d) (hd : d ≠ 0) (hV : Odd (Fintype.card V)) :
    ¬ G.EdgeColorable d := by
  rintro ⟨c⟩
  exact Nat.not_even_iff_odd.2 hV
    (EdgeColoring.isPerfectMatching_colorClassSubgraph hG c
      ⟨0, Nat.pos_of_ne_zero hd⟩).even_card

/-- A `d`-regular graph with `d ≠ 0` on an odd number of vertices has chromatic index greater
than `d`. -/
theorem lt_chromaticIndex_of_isRegularOfDegree [Fintype V] [G.LocallyFinite] {d : ℕ}
    (hG : G.IsRegularOfDegree d) (hd : d ≠ 0) (hV : Odd (Fintype.card V)) :
    (d : ℕ∞) < G.chromaticIndex :=
  lt_of_not_ge fun h ↦
    not_edgeColorable_of_isRegularOfDegree hG hd hV ((chromaticIndex_le_iff_edgeColorable G).1 h)

/-- A complete graph on an odd number `n ≥ 3` of vertices has chromatic index greater than
`n - 1`. -/
theorem lt_chromaticIndex_top [Fintype V] (hV : Odd (Fintype.card V))
    (h3 : 3 ≤ Fintype.card V) :
    ((Fintype.card V - 1 : ℕ) : ℕ∞) < (⊤ : SimpleGraph V).chromaticIndex := by
  classical
  exact lt_chromaticIndex_of_isRegularOfDegree IsRegularOfDegree.top (by omega) hV

end SimpleGraph
