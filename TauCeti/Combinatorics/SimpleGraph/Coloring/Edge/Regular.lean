/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Basic
import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Vizing
import TauCeti.Data.ZMod.Two

/-!
# Edge-colourings of regular graphs and complete graphs

In a proper edge-colouring the edges at a vertex receive pairwise distinct colours. For a
`d`-regular graph coloured by `Fin d`, every colour therefore occurs exactly once at every vertex,
so each colour class is a perfect matching. A perfect matching covers an even number of vertices,
so a `d`-regular graph with `d ≥ 1` on an odd number of vertices is not edge-colourable by `d`
colours, and its chromatic index exceeds `d`. By Vizing's theorem it is then exactly `d + 1`
(Bondy–Murty, Exercise 6.2.2, p. 96). In particular a complete graph on an odd number `n ≥ 3` of
vertices has chromatic index `n` (Bondy–Murty, Exercise 6.2.1, p. 96).

A complete graph of even order attains the lower degree bound. For positive even order `n`,
a round-robin schedule gives an edge-colouring with `n - 1` colours. The empty graph needs
no colours.

## Main declarations

* `SimpleGraph.EdgeColoring.isPerfectMatching_colorClassSubgraph`: for a graph that is regular of
  degree `Fintype.card C`, every colour class of an edge-colouring by `C` is a perfect matching.
* `SimpleGraph.not_edgeColorable_of_isRegularOfDegree` and
  `SimpleGraph.lt_chromaticIndex_of_isRegularOfDegree`: a `d`-regular graph with `d ≠ 0` on an odd
  number of vertices needs more than `d` colours.
* `SimpleGraph.chromaticIndex_eq_of_isRegularOfDegree`: such a graph has chromatic index `d + 1`.
* `SimpleGraph.chromaticIndex_top_of_odd`: a complete graph on an odd number `n ≥ 3` of vertices
  has chromatic index `n`.
* `SimpleGraph.chromaticIndex_top_of_even`: a complete graph on an even number `n` of vertices
  has chromatic index `n - 1` (natural subtraction).
* `SimpleGraph.chromaticIndex_top_fin_four` and `SimpleGraph.chromaticIndex_top_fin_six`:
  the complete graphs on four and six vertices have chromatic indices three and five.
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

/-- A complete graph on an even number `n` of vertices has chromatic index `n - 1`, with
natural subtraction giving zero for the empty graph. -/
theorem chromaticIndex_top_of_even [Fintype V] (hV : Even (Fintype.card V)) :
    (⊤ : SimpleGraph V).chromaticIndex = ↑(Fintype.card V - 1) := by
  have lower : ↑(Fintype.card V - 1) ≤ (⊤ : SimpleGraph V).chromaticIndex := by
    classical
    simpa only [maxDegree_top] using (maxDegree_le_chromaticIndex (G := (⊤ : SimpleGraph V)))
  refine le_antisymm ?_ lower
  rcases isEmpty_or_nonempty V with h | h
  · rw [Subsingleton.elim (⊤ : SimpleGraph V) ⊥, chromaticIndex_bot]
    exact zero_le
  have hpos := Nat.succ_le_of_lt (Fintype.card_pos (α := V))
  let m := Fintype.card V - 1
  have hm : Odd m := Nat.Even.sub_odd hpos hV odd_one
  have : NeZero m := NeZero.of_pos hm.pos
  have htwo := ZMod.isUnit_two_iff.mpr hm
  -- Round-robin schedule. Label one vertex by infinity and the rest by residues modulo m.
  -- Residues x and y play in round x + y. Infinity plays x in round x + x.
  let label : V ≃ Option (ZMod m) := Fintype.equivOfCardEq (by
    rw [Fintype.card_option, ZMod.card]
    exact (Nat.sub_add_cancel hpos).symm)
  let round (x y : Option (ZMod m)) := x.getD (y.getD 0) + y.getD (x.getD 0)
  let color := Sym2.lift ⟨fun x y ↦ round (label x) (label y),
    fun _ _ ↦ by simp only [round, add_comm]⟩
  suffices hc : (⊤ : SimpleGraph V).EdgeColorableWith (ZMod m) by
    simpa only [chromaticIndex, ZMod.card] using hc.some.colorable.chromaticNumber_le
  refine ⟨EdgeColoring.mk (fun e ↦ color e.val) ?_⟩
  rintro ⟨e, he⟩ ⟨f, hf⟩ x hne hx hx' heq
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hx'
  simp only [mem_edgeSet, top_adj, ← label.injective.ne_iff] at he hf
  apply hne
  apply Subtype.ext
  simp only [Sym2.congr_right, ← label.injective.eq_iff]
  simp only [color, Sym2.lift_mk] at heq
  generalize label x = a, label y = b, label z = c at he hf heq ⊢
  -- At infinity cancel the unit 2. At a finite vertex cancel its label from the sum.
  cases a with
  | none =>
    cases b <;> cases c <;> simp_all [round, ← two_mul, htwo.mul_right_inj]
  | some => cases b <;> cases c <;> simp_all [round]

/-- The complete graph on four vertices has chromatic index three. -/
theorem chromaticIndex_top_fin_four : (⊤ : SimpleGraph (Fin 4)).chromaticIndex = 3 := by
  rw [chromaticIndex_top_of_even (by decide)]
  decide

/-- The complete graph on six vertices has chromatic index five. -/
theorem chromaticIndex_top_fin_six : (⊤ : SimpleGraph (Fin 6)).chromaticIndex = 5 := by
  rw [chromaticIndex_top_of_even (by decide)]
  decide

end SimpleGraph
