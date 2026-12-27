/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Basic
public import TauCeti.Combinatorics.SimpleGraph.Kneser
import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Vizing

/-!
# The chromatic index of the Petersen graph

The Petersen graph is cubic on ten vertices. The theorem `TauCeti.chromaticIndex_petersenGraph`
gives its chromatic index as four (Bondy–Murty, *Graph Theory with Applications*,
Exercise 6.1.2, p. 93). Thus even order alone does not guarantee that a regular graph admits
an edge-colouring with as many colours as its degree.

The graph consists of two pentagons joined by five spokes. In a proper three-edge-colouring
of a pentagon with a spoke at each vertex, three consecutive spokes have the same colour.
No three consecutive spokes in the order obtained by taking steps of two have the same colour.
These are precisely the two orders in which the pentagons meet the spokes.
-/

public section

namespace TauCeti

open SimpleGraph

-- Is there a monochromatic run of three in this cyclic order?
private def hasMonochromaticTriple (a b c d e : Fin 3) : Bool :=
  (a == b && b == c) || (b == c && c == d) || (c == d && d == e) ||
    (d == e && e == a) || (e == a && a == b)

private abbrev DistinctColors (a b x : Fin 3) := a ≠ b ∧ a ≠ x ∧ b ≠ x

-- Walk around one pentagon. At each vertex the two rim colours force the spoke colour.
private theorem hasMonochromaticTriple_pentagon :
    ∀ {a b x : Fin 3}, DistinctColors a b x →
    ∀ {c y : Fin 3}, DistinctColors b c y →
    ∀ {d z : Fin 3}, DistinctColors c d z →
    ∀ {e u : Fin 3}, DistinctColors d e u →
    ∀ {v : Fin 3}, DistinctColors e a v →
      hasMonochromaticTriple x y z u v = true ∧ hasMonochromaticTriple x z v y u = false := by
  decide

private theorem not_edgeColorable_petersenGraph_three : ¬ petersenGraph.EdgeColorable 3 := by
  rw [edgeColorable_iff_edgeColorableWith]
  rintro ⟨c⟩
  -- Spoke i joins two disjoint pairs obtained by adding 2i to {0, 1} and {2, 4}
  -- modulo five. The outer rim advances by one spoke and the inner rim by two.
  let vertex : Bool → Fin 5 → {s : Finset (Fin 5) | s.card = 2}
    | false => fun i ↦ ⟨{2 * i, 2 * i + 1}, Finset.card_pair (by simp)⟩
    | true => fun i ↦ ⟨{2 * i + 2, 2 * i + 4}, Finset.card_pair (by simp)⟩
  let next (b : Bool) (i : Fin 5) := i + if b then 2 else 1
  have hr : ∀ b i, petersenGraph.Adj (vertex b i) (vertex b (next b i)) := by decide
  have hs : ∀ i, petersenGraph.Adj (vertex false i) (vertex true i) := by decide
  let rim (b : Bool) (i : Fin 5) : petersenGraph.edgeSet :=
    ⟨s(vertex b i, vertex b (next b i)), petersenGraph.mem_edgeSet.mpr (hr b i)⟩
  let spoke (i : Fin 5) : petersenGraph.edgeSet :=
    ⟨s(vertex false i, vertex true i), petersenGraph.mem_edgeSet.mpr (hs i)⟩
  have hinc : ∀ b i,
      let v := vertex b (next b i)
      let e := rim b i
      let f := rim b (next b i)
      let g := spoke (next b i)
      e ≠ f ∧ e ≠ g ∧ f ≠ g ∧ v ∈ e.val ∧ v ∈ f.val ∧ v ∈ g.val := by
    simp only [rim, spoke, ne_eq, Subtype.mk.injEq]
    decide
  have colors (b : Bool) (i : Fin 5) :
      DistinctColors (c (rim b i)) (c (rim b (next b i))) (c (spoke (next b i))) := by
    obtain ⟨hef, heg, hfg, he, hf, hg⟩ := hinc b i
    exact ⟨EdgeColoring.ne_of_mem c hef he hf, EdgeColoring.ne_of_mem c heg he hg,
      EdgeColoring.ne_of_mem c hfg hf hg⟩
  -- The indices below are the starting columns of the incoming rim edges. Computing
  -- next modulo five gives the spoke orders 0,1,2,3,4 and 0,2,4,1,3 respectively.
  have outer := hasMonochromaticTriple_pentagon (colors false 4) (colors false 0)
    (colors false 1) (colors false 2) (colors false 3)
  have inner := hasMonochromaticTriple_pentagon (colors true 3) (colors true 0)
    (colors true 2) (colors true 4) (colors true 1)
  exact Bool.false_ne_true (outer.2.symm.trans inner.1)

/-- The Petersen graph has chromatic index four. -/
@[simp]
theorem chromaticIndex_petersenGraph : petersenGraph.chromaticIndex = 4 := by
  have h : petersenGraph.EdgeColorable (3 + 1) := by
    rw [edgeColorable_iff_edgeColorableWith]
    exact edgeColorableWith_of_forall_degree_lt fun v ↦ by
      simp [petersenGraph_card.2.1.degree_eq v]
  -- Edge-colourability is colourability of the line graph.
  rw [chromaticIndex]
  exact ((chromaticNumber_eq_iff_colorable_not_colorable (n := 3)).2
    ⟨h, not_edgeColorable_petersenGraph_three⟩).trans (by decide)

end TauCeti
