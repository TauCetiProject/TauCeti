/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LineGraph.CompleteBipartite
public import TauCeti.Combinatorics.SimpleGraph.Perfect.DoubleSplit
public import TauCeti.Combinatorics.SimpleGraph.Perfect.LineGraph

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.ENatToNat
import TauCeti.Combinatorics.SimpleGraph.Coloring.Compl
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Combinatorics.SimpleGraph.Perfect.Complement
import TauCeti.Combinatorics.SimpleGraph.Perfect.MinimalImperfect

/-!
# Basic graphs in the decomposition theorem for Berge graphs

The basic outcome of the decomposition theorem consists of five classes. Bipartite graphs
and line graphs of bipartite graphs each contribute a class and its complements. Double split
graphs form the fifth class, closed under complementation on its own.

`SimpleGraph.IsBasic.isPerfect` rules out the basic outcome for an imperfect graph.
The definition and theorem also apply to infinite graphs, with the same finite witnesses
for line graphs and double split graphs. The classes overlap. Deleting any vertex from
the line graph of `K₃,₃` gives an eight-vertex double split graph.

Every graph on at most four vertices is basic. Since a triangle-free minimal imperfect graph is an
odd cycle, `SimpleGraph.not_isPerfect_iff_nonempty_iso_cycleGraph_five` follows: the pentagon is
the only imperfect graph on five vertices.

## References

* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*,
  Annals of Mathematics 164 (2006), 51–229, pp. 52–54 and 72.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph is *basic* if it or its complement is bipartite or the line graph of a finite
bipartite graph, or if it is a double split graph. -/
def IsBasic (G : SimpleGraph V) : Prop :=
  G.IsBipartite ∨ Gᶜ.IsBipartite ∨ G.IsLineGraphOfBipartite ∨
    Gᶜ.IsLineGraphOfBipartite ∨ G.IsDoubleSplit

theorem isBasic_def :
    G.IsBasic ↔ G.IsBipartite ∨ Gᶜ.IsBipartite ∨ G.IsLineGraphOfBipartite ∨
      Gᶜ.IsLineGraphOfBipartite ∨ G.IsDoubleSplit :=
  Iff.rfl

/-- Being basic is invariant under graph isomorphisms. -/
theorem Iso.isBasic_iff (e : G ≃g H) : G.IsBasic ↔ H.IsBasic := by
  simp only [isBasic_def, IsBipartite, colorable_congr e, colorable_congr e.compl,
    e.isLineGraphOfBipartite_iff, e.compl.isLineGraphOfBipartite_iff, e.isDoubleSplit_iff]

/-- Taking complements preserves the basic classes collectively. -/
@[simp]
theorem isBasic_compl_iff : Gᶜ.IsBasic ↔ G.IsBasic := by
  simp only [isBasic_def, compl_compl, isDoubleSplit_compl_iff, or_left_comm]

/-- The complement of a basic graph is basic. -/
theorem IsBasic.compl (hG : G.IsBasic) : Gᶜ.IsBasic :=
  isBasic_compl_iff.mpr hG

/-- Bipartite graphs are basic. -/
theorem IsBipartite.isBasic (hG : G.IsBipartite) : G.IsBasic :=
  isBasic_def.mpr (.inl hG)

/-- Line graphs of finite bipartite graphs are basic. -/
theorem IsLineGraphOfBipartite.isBasic (hG : G.IsLineGraphOfBipartite) : G.IsBasic :=
  isBasic_def.mpr (.inr (.inr (.inl hG)))

/-- Double split graphs are basic. -/
theorem IsDoubleSplit.isBasic (hG : G.IsDoubleSplit) : G.IsBasic :=
  isBasic_def.mpr (.inr (.inr (.inr (.inr hG))))

/-- Every basic graph is perfect. -/
theorem IsBasic.isPerfect (hG : G.IsBasic) : G.IsPerfect := by
  rcases isBasic_def.mp hG with h | h | h | h | h
  · exact h.isPerfect
  · exact isPerfect_compl_iff.mp h.isPerfect
  · exact h.isPerfect
  · exact isPerfect_compl_iff.mp h.isPerfect
  · exact h.isPerfect

/-- The edgeless graph is basic. -/
@[simp]
theorem isBasic_bot : (⊥ : SimpleGraph V).IsBasic :=
  (IsBipartite.bot V).isBasic

/-- The complete graph is basic. -/
@[simp]
theorem isBasic_top : (⊤ : SimpleGraph V).IsBasic :=
  isBasic_compl_iff.mp (by simp)

/-- Every graph on at most four vertices is basic. -/
theorem isBasic_of_natCard_le_four [Finite V] (h : Nat.card V ≤ 4) : G.IsBasic := by
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at h
  -- By Nordhaus–Gaddum at least one chromatic number is at most two.
  have hsum := chromaticNumber_add_chromaticNumber_compl_le (G := G)
  rw [isBasic_def, ← chromaticNumber_le_two_iff_isBipartite,
    ← chromaticNumber_le_two_iff_isBipartite]
  generalize G.chromaticNumber = a, Gᶜ.chromaticNumber = b at *
  enat_to_nat
  · simp at hsum
  omega

/-- A cycle graph is basic exactly when it is even or has at most three vertices. -/
theorem isBasic_cycleGraph_iff {n : ℕ} : (cycleGraph n).IsBasic ↔ Even n ∨ n ≤ 3 := by
  refine ⟨fun h ↦ isPerfect_cycleGraph_iff.mp h.isPerfect, ?_⟩
  rintro (h | h)
  · exact (IsBipartite.cycleGraph_of_even h).isBasic
  · rw [cycleGraph_eq_top_iff.mpr h]
    exact isBasic_top

/-! ### Graphs on five vertices -/

/-- A graph on five vertices is imperfect exactly when it is a pentagon. -/
theorem not_isPerfect_iff_nonempty_iso_cycleGraph_five (hV : Nat.card V = 5) :
    ¬G.IsPerfect ↔ Nonempty (G ≃g cycleGraph 5) := by
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨fun hG ↦ ?_, fun ⟨e⟩ ↦ e.isPerfect_iff.not.2
    (not_isPerfect_cycleGraph_of_odd le_rfl (by decide))⟩
  -- every proper induced subgraph has at most four vertices, so `G` is minimal imperfect
  have hmin : G.IsMinimalImperfect := ⟨hG, fun s hs ↦ (isBasic_of_natCard_le_four (by
    rw [Nat.card_coe_set_eq]
    have := Set.ncard_lt_card hs
    omega)).isPerfect⟩
  -- then `ω(G) + α(G) < 5` with both at least two, so `G` has no triangle
  have := hmin.two_le_cliqueNum
  have h₂ := hmin.compl.two_le_cliqueNum
  have := hmin.cliqueNum_add_indepNum_lt_natCard
  rw [cliqueNum_compl] at h₂
  have htri : G.CliqueFree 3 := fun t ht ↦ by
    have := ht.isClique.card_le_cliqueNum
    rw [ht.card_eq] at this
    omega
  obtain ⟨n, -, -, ⟨e⟩⟩ := hmin.exists_iso_cycleGraph_of_cliqueFree_three htri
  obtain rfl : n = 5 := by rw [← hV, Nat.card_congr e.toEquiv, Nat.card_fin]
  exact ⟨e⟩

open TauCeti

/-- Deleting any vertex from the line graph of `K₃,₃` gives a double split graph.
This exhibits the overlap of the basic classes, since the graph and its complement are
also induced subgraphs of the self-complementary line graph of `K₃,₃`. -/
theorem isDoubleSplit_induce_compl_singleton_lineGraph_completeBipartiteGraph_fin_three
    (v : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet) :
    ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph.induce {v}ᶜ).IsDoubleSplit := by
  let R := completeGraph (Fin 3) □ completeGraph (Fin 3)
  let e := boxProdCompleteGraphIsoLineGraph (Fin 3) (Fin 3)
  -- Move the missing square to the origin.
  let p : R ≃g R :=
    ⟨Equiv.prodCongr (Equiv.swap 0 (e.symm v).1) (Equiv.swap 0 (e.symm v).2), by
      intro x y
      simp [R]⟩
  have hp : (p.trans e) (0, 0) = v := by simp [p]
  let hi := Iso.induce (p.trans e) ((Set.bijOn_singleton.mpr hp).compl (p.trans e).bijective)
  rw [← hi.isDoubleSplit_iff]
  -- The first row and column give the two matched pairs. The diagonals of the
  -- remaining two-by-two square give the two nonadjacent pairs.
  let bit : Bool → Fin 3 := fun b ↦ if b then 2 else 1
  let f : (Fin 2 × Bool) ⊕ (Fin 2 × Bool) → Fin 3 × Fin 3
    | .inl (i, b) => if i = 0 then (bit b, 0) else (0, bit b)
    | .inr (j, b) => (bit b, bit (b ^^ (j == 1)))
  let ε : Fin 2 → Fin 2 → Bool := fun i j ↦ i == 1 && j == 1
  have hf : Function.Injective f := by
    unfold Function.Injective
    dsimp [f, bit]
    decide
  have hadj : ∀ x y, R.Adj (f x) (f y) ↔ (doubleSplitGraph ε).Adj x y := by
    simp only [R, boxProd_adj, completeGraph_eq_top, top_adj, Sum.forall,
      doubleSplitGraph_adj_inl_inl, doubleSplitGraph_adj_inl_inr,
      doubleSplitGraph_adj_inr_inl, doubleSplitGraph_adj_inr_inr]
    dsimp [f, ε, bit]
    decide
  let g : doubleSplitGraph ε ↪g R := ⟨⟨f, hf⟩, fun {x y} ↦ hadj x y⟩
  have hr : Set.range g = {(0, 0)}ᶜ := by
    simp only [Set.ext_iff, Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    dsimp [g, f, bit]
    decide
  rw [← hr, ← g.isoInduceRange.isDoubleSplit_iff]
  exact isDoubleSplit_doubleSplitGraph ε le_rfl le_rfl

end SimpleGraph
