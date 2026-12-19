/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Basic
import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Vizing

/-!
# Edge-colourings of regular graphs of odd order

In a proper edge-colouring the edges at a vertex receive pairwise distinct colours. For a
`d`-regular graph coloured by `Fin d`, every colour therefore occurs exactly once at every vertex,
so each colour class is a perfect matching. A perfect matching covers an even number of vertices,
so a `d`-regular graph with `d ≥ 1` on an odd number of vertices is not edge-colourable by `d`
colours, and its chromatic index exceeds `d`. By Vizing's theorem it is then exactly `d + 1`
(Bondy–Murty, Exercise 6.2.2, p. 96). In particular a complete graph on an odd number `n ≥ 3` of
vertices has chromatic index `n` (Bondy–Murty, Exercise 6.2.1, p. 96).

## Main declarations

* `SimpleGraph.EdgeColoring.isPerfectMatching_colorClassSubgraph`: for a graph that is regular of
  degree `Fintype.card C`, every colour class of an edge-colouring by `C` is a perfect matching.
* `SimpleGraph.not_edgeColorable_of_isRegularOfDegree` and
  `SimpleGraph.lt_chromaticIndex_of_isRegularOfDegree`: a `d`-regular graph with `d ≠ 0` on an odd
  number of vertices needs more than `d` colours.
* `SimpleGraph.chromaticIndex_eq_of_isRegularOfDegree`: such a graph has chromatic index `d + 1`.
* `SimpleGraph.chromaticIndex_top_of_odd`: a complete graph on an odd number `n ≥ 3` of vertices
  has chromatic index `n`.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace EdgeColoring

variable {C : Type*}

/-- For a graph that is regular of degree `Fintype.card C`, every colour of an edge-colouring by
`C` occurs exactly once at every vertex, so each colour class is a perfect matching. -/
theorem isPerfectMatching_colorClassSubgraph [G.LocallyFinite] [Fintype C]
    (hG : G.IsRegularOfDegree (Fintype.card C)) (c : G.EdgeColoring C) (i : C) :
    (colorClassSubgraph c i).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  have hbij : Function.Bijective fun w : G.neighborSet v ↦ c ⟨s(v, w), w.property⟩ :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨injective_neighborSet c v, by simp [hG.degree_eq v]⟩
  obtain ⟨w, hw⟩ := hbij.2 i
  refine ⟨w, (colorClassSubgraph_adj c i).2 ⟨w.property, hw⟩, fun u hu' ↦ ?_⟩
  obtain ⟨hu, hcu⟩ := (colorClassSubgraph_adj c i).1 hu'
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
    (EdgeColoring.isPerfectMatching_colorClassSubgraph (by rwa [Fintype.card_fin]) c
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

/-- A `d`-regular graph with `d ≠ 0` on an odd number of vertices has chromatic index `d + 1`:
more than `d` colours are needed, and `d + 1` suffice by Vizing's theorem. -/
theorem chromaticIndex_eq_of_isRegularOfDegree [Fintype V] [G.LocallyFinite] {d : ℕ}
    (hG : G.IsRegularOfDegree d) (hd : d ≠ 0) (hV : Odd (Fintype.card V)) :
    G.chromaticIndex = d + 1 := by
  refine le_antisymm ?_ (Order.add_one_le_of_lt (lt_chromaticIndex_of_isRegularOfDegree hG hd hV))
  have h : G.EdgeColorable (d + 1) := edgeColorableWith_of_forall_degree_lt fun v ↦ by
    rw [hG.degree_eq v, Fintype.card_fin]
    exact Nat.lt_succ_self d
  exact_mod_cast (chromaticIndex_le_iff_edgeColorable G).2 h

/-- A complete graph on an odd number `n ≥ 3` of vertices has chromatic index `n`. -/
theorem chromaticIndex_top_of_odd [Fintype V] (hV : Odd (Fintype.card V))
    (h3 : 3 ≤ Fintype.card V) : (⊤ : SimpleGraph V).chromaticIndex = Fintype.card V := by
  classical
  rw [chromaticIndex_eq_of_isRegularOfDegree IsRegularOfDegree.top (by omega) hV]
  exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card V)

end SimpleGraph
