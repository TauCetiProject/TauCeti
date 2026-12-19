/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.LineGraph.Star
import TauCeti.Data.Sym.Sym2

/-!
# Whitney's line graph isomorphism theorem

This file proves Whitney's line graph isomorphism theorem: any two connected simple graphs (finite
or infinite) with isomorphic line graphs are isomorphic, except for the pair `K₃` and `K_{1,3}`,
whose line graphs are both `K₃`.

It also defines `SimpleGraph.pawGraph` and `SimpleGraph.diamondGraph`, two of the exceptional
graphs (together with `K₂` and `K₄`) in Whitney's line-graph automorphism theorem, for which the
induced map `Aut G → Aut L(G)` is not bijective.

## Main definitions

* `SimpleGraph.pawGraph`: the paw graph on `Fin 4` (triangle `0, 1, 2` with pendant `2 3`).
* `SimpleGraph.diamondGraph`: the diamond graph `K₄ - e` on `Fin 4` without the edge `0 1`.

## Main results

* `SimpleGraph.nonempty_iso_of_lineGraph_iso`: Whitney's line graph isomorphism theorem for all
  connected simple graphs.

## References

* H. Whitney, *Congruent graphs and the connectivity of graphs*, Amer. J. Math. 54 (1932), 150–168.
* U. Knauer, K. Knauer, *Algebraic Graph Theory: Morphisms, Monoids and Matrices*, 2nd ed.,
  De Gruyter, 2019, Theorem 5.2.8.
-/

public section

namespace SimpleGraph

/-- The paw: a triangle `0, 1, 2` with the pendant edge `2 3`. -/
def pawGraph : SimpleGraph (Fin 4) :=
  fromEdgeSet {s(0, 1), s(1, 2), s(0, 2), s(2, 3)}

/-- Adjacency characterization for `pawGraph`. -/
@[simp]
theorem pawGraph_adj (u v : Fin 4) :
    pawGraph.Adj u v ↔ u ≠ v ∧ (u ≠ 3 ∧ v ≠ 3 ∨ u = 2 ∧ v = 3 ∨ u = 3 ∧ v = 2) := by
  fin_cases u <;> fin_cases v <;> simp [pawGraph]

instance : DecidableRel pawGraph.Adj :=
  fun u v => decidable_of_iff' _ (pawGraph_adj u v)

/-- The diamond `K₄ - e`: the complete graph on four vertices without the edge `0 1`. -/
def diamondGraph : SimpleGraph (Fin 4) :=
  (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}

/-- Adjacency characterization for `diamondGraph`. -/
@[simp]
theorem diamondGraph_adj (u v : Fin 4) :
    diamondGraph.Adj u v ↔ u ≠ v ∧ ¬(u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0) := by
  simp [diamondGraph]

instance : DecidableRel diamondGraph.Adj :=
  fun u v => decidable_of_iff' _ (diamondGraph_adj u v)

variable {V : Type*} {G : SimpleGraph V}

section Iso

variable {W : Type*} {H : SimpleGraph W}

/-- An equivalence between two types, each covered by four pairwise distinct named elements. -/
private noncomputable def equivOfFour {X Y : Type*} (x₀ x₁ x₂ x₃ : X) (y₀ y₁ y₂ y₃ : Y)
    (hx : ∀ x, x = x₀ ∨ x = x₁ ∨ x = x₂ ∨ x = x₃) (hy : ∀ y, y = y₀ ∨ y = y₁ ∨ y = y₂ ∨ y = y₃)
    (hx₀₁ : x₀ ≠ x₁) (hx₀₂ : x₀ ≠ x₂) (hx₀₃ : x₀ ≠ x₃) (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃)
    (hx₂₃ : x₂ ≠ x₃)
    (hy₀₁ : y₀ ≠ y₁) (hy₀₂ : y₀ ≠ y₂) (hy₀₃ : y₀ ≠ y₃) (hy₁₂ : y₁ ≠ y₂) (hy₁₃ : y₁ ≠ y₃)
    (hy₂₃ : y₂ ≠ y₃) : X ≃ Y := by
  classical
  let ψ : X → Y := fun x => if x = x₀ then y₀ else if x = x₁ then y₁ else if x = x₂ then y₂ else y₃
  let χ : Y → X := fun y => if y = y₀ then x₀ else if y = y₁ then x₁ else if y = y₂ then x₂ else x₃
  have hψ₀ : ψ x₀ = y₀ := by simp [ψ]
  have hψ₁ : ψ x₁ = y₁ := by simp [ψ, hx₀₁.symm]
  have hψ₂ : ψ x₂ = y₂ := by simp [ψ, hx₀₂.symm, hx₁₂.symm]
  have hψ₃ : ψ x₃ = y₃ := by simp [ψ, hx₀₃.symm, hx₁₃.symm, hx₂₃.symm]
  have hχ₀ : χ y₀ = x₀ := by simp [χ]
  have hχ₁ : χ y₁ = x₁ := by simp [χ, hy₀₁.symm]
  have hχ₂ : χ y₂ = x₂ := by simp [χ, hy₀₂.symm, hy₁₂.symm]
  have hχ₃ : χ y₃ = x₃ := by simp [χ, hy₀₃.symm, hy₁₃.symm, hy₂₃.symm]
  refine ⟨ψ, χ, fun x => ?_, fun y => ?_⟩
  · rcases hx x with rfl | rfl | rfl | rfl <;> simp [hψ₀, hψ₁, hψ₂, hψ₃, hχ₀, hχ₁, hχ₂, hχ₃]
  · rcases hy y with rfl | rfl | rfl | rfl <;> simp [hψ₀, hψ₁, hψ₂, hψ₃, hχ₀, hχ₁, hχ₂, hχ₃]

private theorem equivOfFour_apply_zero {X Y : Type*} (x₀ x₁ x₂ x₃ : X) (y₀ y₁ y₂ y₃ : Y)
    (hx : ∀ x, x = x₀ ∨ x = x₁ ∨ x = x₂ ∨ x = x₃) (hy : ∀ y, y = y₀ ∨ y = y₁ ∨ y = y₂ ∨ y = y₃)
    (hx₀₁ : x₀ ≠ x₁) (hx₀₂ : x₀ ≠ x₂) (hx₀₃ : x₀ ≠ x₃) (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃)
    (hx₂₃ : x₂ ≠ x₃) (hy₀₁ : y₀ ≠ y₁) (hy₀₂ : y₀ ≠ y₂) (hy₀₃ : y₀ ≠ y₃) (hy₁₂ : y₁ ≠ y₂)
    (hy₁₃ : y₁ ≠ y₃) (hy₂₃ : y₂ ≠ y₃) :
    equivOfFour x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ hx hy hx₀₁ hx₀₂ hx₀₃ hx₁₂ hx₁₃ hx₂₃
      hy₀₁ hy₀₂ hy₀₃ hy₁₂ hy₁₃ hy₂₃ x₀ = y₀ := by
  classical simp [equivOfFour]

private theorem equivOfFour_apply_one {X Y : Type*} (x₀ x₁ x₂ x₃ : X) (y₀ y₁ y₂ y₃ : Y)
    (hx : ∀ x, x = x₀ ∨ x = x₁ ∨ x = x₂ ∨ x = x₃) (hy : ∀ y, y = y₀ ∨ y = y₁ ∨ y = y₂ ∨ y = y₃)
    (hx₀₁ : x₀ ≠ x₁) (hx₀₂ : x₀ ≠ x₂) (hx₀₃ : x₀ ≠ x₃) (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃)
    (hx₂₃ : x₂ ≠ x₃) (hy₀₁ : y₀ ≠ y₁) (hy₀₂ : y₀ ≠ y₂) (hy₀₃ : y₀ ≠ y₃) (hy₁₂ : y₁ ≠ y₂)
    (hy₁₃ : y₁ ≠ y₃) (hy₂₃ : y₂ ≠ y₃) :
    equivOfFour x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ hx hy hx₀₁ hx₀₂ hx₀₃ hx₁₂ hx₁₃ hx₂₃
      hy₀₁ hy₀₂ hy₀₃ hy₁₂ hy₁₃ hy₂₃ x₁ = y₁ := by
  classical simp [equivOfFour, hx₀₁.symm]

private theorem equivOfFour_apply_two {X Y : Type*} (x₀ x₁ x₂ x₃ : X) (y₀ y₁ y₂ y₃ : Y)
    (hx : ∀ x, x = x₀ ∨ x = x₁ ∨ x = x₂ ∨ x = x₃) (hy : ∀ y, y = y₀ ∨ y = y₁ ∨ y = y₂ ∨ y = y₃)
    (hx₀₁ : x₀ ≠ x₁) (hx₀₂ : x₀ ≠ x₂) (hx₀₃ : x₀ ≠ x₃) (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃)
    (hx₂₃ : x₂ ≠ x₃) (hy₀₁ : y₀ ≠ y₁) (hy₀₂ : y₀ ≠ y₂) (hy₀₃ : y₀ ≠ y₃) (hy₁₂ : y₁ ≠ y₂)
    (hy₁₃ : y₁ ≠ y₃) (hy₂₃ : y₂ ≠ y₃) :
    equivOfFour x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ hx hy hx₀₁ hx₀₂ hx₀₃ hx₁₂ hx₁₃ hx₂₃
      hy₀₁ hy₀₂ hy₀₃ hy₁₂ hy₁₃ hy₂₃ x₂ = y₂ := by
  classical simp [equivOfFour, hx₀₂.symm, hx₁₂.symm]

private theorem equivOfFour_apply_three {X Y : Type*} (x₀ x₁ x₂ x₃ : X) (y₀ y₁ y₂ y₃ : Y)
    (hx : ∀ x, x = x₀ ∨ x = x₁ ∨ x = x₂ ∨ x = x₃) (hy : ∀ y, y = y₀ ∨ y = y₁ ∨ y = y₂ ∨ y = y₃)
    (hx₀₁ : x₀ ≠ x₁) (hx₀₂ : x₀ ≠ x₂) (hx₀₃ : x₀ ≠ x₃) (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃)
    (hx₂₃ : x₂ ≠ x₃) (hy₀₁ : y₀ ≠ y₁) (hy₀₂ : y₀ ≠ y₂) (hy₀₃ : y₀ ≠ y₃) (hy₁₂ : y₁ ≠ y₂)
    (hy₁₃ : y₁ ≠ y₃) (hy₂₃ : y₂ ≠ y₃) :
    equivOfFour x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ hx hy hx₀₁ hx₀₂ hx₀₃ hx₁₂ hx₁₃ hx₂₃
      hy₀₁ hy₀₂ hy₀₃ hy₁₂ hy₁₃ hy₂₃ x₃ = y₃ := by
  classical simp [equivOfFour, hx₀₃.symm, hx₁₃.symm, hx₂₃.symm]

/-- Adjacency in a graph whose only edges are three spokes `s(v, A₀)`, `s(v, A₁)`, `s(v, A₂)`. -/
private theorem adj_iff_of_three_star {v A₀ A₁ A₂ : V} {e₀ e₁ e₂ : G.edgeSet}
    (hA₀ : (e₀ : Sym2 V) = s(v, A₀)) (hA₁ : (e₁ : Sym2 V) = s(v, A₁))
    (hA₂ : (e₂ : Sym2 V) = s(v, A₂)) (hcover : ∀ e : G.edgeSet, e = e₀ ∨ e = e₁ ∨ e = e₂)
    (x y : V) :
    G.Adj x y ↔ (x = v ∧ (y = A₀ ∨ y = A₁ ∨ y = A₂)) ∨ (y = v ∧ (x = A₀ ∨ x = A₁ ∨ x = A₂)) := by
  constructor
  · intro hxy
    rcases hcover ⟨s(x, y), hxy⟩ with h | h | h
    · rcases Sym2.eq_iff.1 ((congrArg Subtype.val h).trans hA₀) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
    · rcases Sym2.eq_iff.1 ((congrArg Subtype.val h).trans hA₁) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
      · exact Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩
    · rcases Sym2.eq_iff.1 ((congrArg Subtype.val h).trans hA₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩
      · exact Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩
  · rintro (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩)
    · rw [← mem_edgeSet, ← hA₀]; exact e₀.property
    · rw [← mem_edgeSet, ← hA₁]; exact e₁.property
    · rw [← mem_edgeSet, ← hA₂]; exact e₂.property
    · rw [adj_comm, ← mem_edgeSet, ← hA₀]; exact e₀.property
    · rw [adj_comm, ← mem_edgeSet, ← hA₁]; exact e₁.property
    · rw [adj_comm, ← mem_edgeSet, ← hA₂]; exact e₂.property

/-- In a connected graph with an edge, if every edge has all its endpoints in `S`, then every
vertex lies in `S`. -/
private theorem mem_of_forall_edge_endpoints_mem (hG : G.Connected) (hE : G.edgeSet.Nonempty)
    {S : Set V} (hS : ∀ e : G.edgeSet, ∀ x ∈ (e : Sym2 V), x ∈ S) (x : V) : x ∈ S := by
  obtain ⟨e, he⟩ := hG.preconnected.incidenceSetEdges_nonempty hE x
  exact hS e x (mem_incidenceSetEdges.1 he)

/-- Given three distinct edges `e₀, e₁, e₂` incident to `v`, their other endpoints `A₀, A₁, A₂` are
pairwise distinct and distinct from `v`, with `eᵢ = s(v, Aᵢ)`. -/
private theorem exists_endpoints_of_three_star {v : V} {e₀ e₁ e₂ : G.edgeSet}
    (he₀ : e₀ ∈ G.incidenceSetEdges v) (he₁ : e₁ ∈ G.incidenceSetEdges v)
    (he₂ : e₂ ∈ G.incidenceSetEdges v) (h₀₁ : e₀ ≠ e₁) (h₀₂ : e₀ ≠ e₂) (h₁₂ : e₁ ≠ e₂) :
    ∃ A₀ A₁ A₂ : V,
      A₀ = Sym2.Mem.other (mem_incidenceSetEdges.1 he₀) ∧
      A₁ = Sym2.Mem.other (mem_incidenceSetEdges.1 he₁) ∧
      A₂ = Sym2.Mem.other (mem_incidenceSetEdges.1 he₂) ∧
      (e₀ : Sym2 V) = s(v, A₀) ∧ (e₁ : Sym2 V) = s(v, A₁) ∧ (e₂ : Sym2 V) = s(v, A₂) ∧
      v ≠ A₀ ∧ v ≠ A₁ ∧ v ≠ A₂ ∧ A₀ ≠ A₁ ∧ A₀ ≠ A₂ ∧ A₁ ≠ A₂ :=
  ⟨Sym2.Mem.other (mem_incidenceSetEdges.1 he₀),
   Sym2.Mem.other (mem_incidenceSetEdges.1 he₁),
   Sym2.Mem.other (mem_incidenceSetEdges.1 he₂),
   rfl, rfl, rfl,
   (Sym2.other_spec (mem_incidenceSetEdges.1 he₀)).symm,
   (Sym2.other_spec (mem_incidenceSetEdges.1 he₁)).symm,
   (Sym2.other_spec (mem_incidenceSetEdges.1 he₂)).symm,
   (G.edge_other_ne e₀.property (mem_incidenceSetEdges.1 he₀)).symm,
   (G.edge_other_ne e₁.property (mem_incidenceSetEdges.1 he₁)).symm,
   (G.edge_other_ne e₂.property (mem_incidenceSetEdges.1 he₂)).symm,
   mt (fun h => Subtype.ext ((Sym2.other_eq_other_iff
     (mem_incidenceSetEdges.1 he₀) (mem_incidenceSetEdges.1 he₁)).1 h)) h₀₁,
   mt (fun h => Subtype.ext ((Sym2.other_eq_other_iff
     (mem_incidenceSetEdges.1 he₀) (mem_incidenceSetEdges.1 he₂)).1 h)) h₀₂,
   mt (fun h => Subtype.ext ((Sym2.other_eq_other_iff
     (mem_incidenceSetEdges.1 he₁) (mem_incidenceSetEdges.1 he₂)).1 h)) h₁₂⟩

/-- A connected graph whose edges are exactly three edges of `incidenceSetEdges G v` is
`K_{1,3}`. -/
private theorem nonempty_iso_completeBipartite_of_three_star (hG : G.Connected) {v : V}
    {e₀ e₁ e₂ : G.edgeSet} (he₀ : e₀ ∈ G.incidenceSetEdges v) (he₁ : e₁ ∈ G.incidenceSetEdges v)
    (he₂ : e₂ ∈ G.incidenceSetEdges v) (h₀₁ : e₀ ≠ e₁) (h₀₂ : e₀ ≠ e₂) (h₁₂ : e₁ ≠ e₂)
    (hcover : ∀ e : G.edgeSet, e = e₀ ∨ e = e₁ ∨ e = e₂) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin 3)) := by
  obtain ⟨A₀, A₁, A₂, -, -, -, hA₀, hA₁, hA₂, hvA₀, hvA₁, hvA₂, hA₀₁, hA₀₂, hA₁₂⟩ :=
    exists_endpoints_of_three_star he₀ he₁ he₂ h₀₁ h₀₂ h₁₂
  have hverts : ∀ x : V, x = v ∨ x = A₀ ∨ x = A₁ ∨ x = A₂ :=
    mem_of_forall_edge_endpoints_mem hG ⟨e₀, e₀.property⟩
      (S := {x | x = v ∨ x = A₀ ∨ x = A₁ ∨ x = A₂}) fun e x hx => by
        rcases hcover e with rfl | rfl | rfl
        · rw [hA₀, Sym2.mem_iff] at hx; exact hx.elim Or.inl (Or.inr ∘ Or.inl)
        · rw [hA₁, Sym2.mem_iff] at hx; exact hx.elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inl)
        · rw [hA₂, Sym2.mem_iff] at hx; exact hx.elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inr)
  have hK : ∀ z : Fin 1 ⊕ Fin 3,
      z = Sum.inl 0 ∨ z = Sum.inr 0 ∨ z = Sum.inr 1 ∨ z = Sum.inr 2 := fun z => by
    rcases z with k | k <;> fin_cases k <;> simp
  let ψ := equivOfFour v A₀ A₁ A₂ (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) hverts hK
    hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h0 : ψ v = Sum.inl 0 := equivOfFour_apply_zero ..
  have h1 : ψ A₀ = Sum.inr 0 := equivOfFour_apply_one ..
  have h2 : ψ A₁ = Sum.inr 1 := equivOfFour_apply_two ..
  have h3 : ψ A₂ = Sum.inr 2 := equivOfFour_apply_three ..
  refine ⟨⟨ψ, fun {x y} => ?_⟩⟩
  rw [adj_iff_of_three_star hA₀ hA₁ hA₂ hcover]
  rcases hverts x with rfl | rfl | rfl | rfl <;> rcases hverts y with rfl | rfl | rfl | rfl <;>
    simp [h0, h1, h2, h3, hvA₀, hvA₁, hvA₂, hvA₀.symm, hvA₁.symm, hvA₂.symm,
      hA₀₁, hA₀₂, hA₁₂, hA₀₁.symm, hA₀₂.symm, hA₁₂.symm]

/-- A connected graph whose edges are exactly the three sides of a triangle is `K₃`. -/
private theorem nonempty_iso_top_of_triangle (hH : H.Connected) {a b c : W} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {f₀ f₁ f₂ : H.edgeSet} (h₀ : (f₀ : Sym2 W) = s(a, b))
    (h₁ : (f₁ : Sym2 W) = s(a, c)) (h₂ : (f₂ : Sym2 W) = s(b, c))
    (hcover : ∀ f : H.edgeSet, f = f₀ ∨ f = f₁ ∨ f = f₂) :
    Nonempty (H ≃g (⊤ : SimpleGraph (Fin 3))) := by
  classical
  have hverts : ∀ x : W, x = a ∨ x = b ∨ x = c :=
    mem_of_forall_edge_endpoints_mem hH ⟨f₀, f₀.property⟩
      (S := {x | x = a ∨ x = b ∨ x = c}) fun f x hx => by
        rcases hcover f with rfl | rfl | rfl
        · rw [h₀, Sym2.mem_iff] at hx; exact hx.elim Or.inl (Or.inr ∘ Or.inl)
        · rw [h₁, Sym2.mem_iff] at hx; exact hx.elim Or.inl (Or.inr ∘ Or.inr)
        · rw [h₂, Sym2.mem_iff] at hx; exact hx.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)
  have hadj : ∀ x y : W, H.Adj x y ↔ x ≠ y := fun x y => by
    refine ⟨fun h => h.ne, fun hne => ?_⟩
    rw [← mem_edgeSet]
    rcases hverts x with rfl | rfl | rfl <;> rcases hverts y with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [← h₀]; exact f₀.property
    · rw [← h₁]; exact f₁.property
    · rw [Sym2.eq_swap, ← h₀]; exact f₀.property
    · exact absurd rfl hne
    · rw [← h₂]; exact f₂.property
    · rw [Sym2.eq_swap, ← h₁]; exact f₁.property
    · rw [Sym2.eq_swap, ← h₂]; exact f₂.property
    · exact absurd rfl hne
  let ψ : W → Fin 3 := fun x => if x = a then 0 else if x = b then 1 else 2
  let χ : Fin 3 → W := fun i => if i = 0 then a else if i = 1 then b else c
  have hψa : ψ a = 0 := by simp [ψ]
  have hψb : ψ b = 1 := by simp [ψ, hab.symm]
  have hψc : ψ c = 2 := by simp [ψ, hac.symm, hbc.symm]
  have hχψ : ∀ x, χ (ψ x) = x := fun x => by
    rcases hverts x with rfl | rfl | rfl <;> simp [χ, hψa, hψb, hψc]
  have hψχ : ∀ i : Fin 3, ψ (χ i) = i := fun i => by
    fin_cases i <;> simp [χ, hψa, hψb, hψc]
  let e : W ≃ Fin 3 := ⟨ψ, χ, hχψ, hψχ⟩
  refine ⟨⟨e, fun {x y} => by simp [top_adj, hadj]⟩⟩

/-- An edge adjacent to the sides `s(a, b)` and `s(a, c)` of the triangle `a, b, c`, but not to
the side `s(b, c)` and different from the sides, is a pendant edge at `a`. -/
private theorem exists_pendant_of_adj_two {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {f₀ f₁ f₂ g : H.edgeSet} (h₀ : (f₀ : Sym2 W) = s(a, b)) (h₁ : (f₁ : Sym2 W) = s(a, c))
    (h₂ : (f₂ : Sym2 W) = s(b, c)) (hg₀ : H.lineGraph.Adj g f₀) (hg₁ : H.lineGraph.Adj g f₁)
    (hg₂ : ¬ H.lineGraph.Adj g f₂) (hne₂ : g ≠ f₂) :
    ∃ t : W, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ (g : Sym2 W) = s(a, t) := by
  obtain ⟨-, x, hxg, hxf₀⟩ := lineGraph_adj_iff_exists.1 hg₀
  obtain ⟨-, y, hyg, hyf₁⟩ := lineGraph_adj_iff_exists.1 hg₁
  rw [h₀, Sym2.mem_iff] at hxf₀
  rw [h₁, Sym2.mem_iff] at hyf₁
  have ha : a ∈ (g : Sym2 W) := by
    by_contra ha
    have hb : b ∈ (g : Sym2 W) := hxf₀.elim (fun h => absurd (h ▸ hxg) ha) (fun h => h ▸ hxg)
    have hc : c ∈ (g : Sym2 W) := hyf₁.elim (fun h => absurd (h ▸ hyg) ha) (fun h => h ▸ hyg)
    exact hne₂ (Subtype.ext (((Sym2.mem_and_mem_iff hbc).1 ⟨hb, hc⟩).trans h₂.symm))
  obtain ⟨-, hf₀₂, hf₁₂⟩ := ne_of_triangle_image Iso.refl hab hac hbc h₀ h₁ h₂
  refine ⟨Sym2.Mem.other ha, H.edge_other_ne g.property ha, fun ht => ?_, fun ht => ?_,
    (Sym2.other_spec ha).symm⟩
  · have hg : g = f₀ := Subtype.ext ((Sym2.other_spec ha).symm.trans (by rw [ht, h₀]))
    exact hg₂ (hg ▸ lineGraph_adj_iff_exists.2
      ⟨hf₀₂, b, by rw [h₀]; exact Sym2.mem_mk_right _ _, by rw [h₂]; exact Sym2.mem_mk_left _ _⟩)
  · have hg : g = f₁ := Subtype.ext ((Sym2.other_spec ha).symm.trans (by rw [ht, h₁]))
    exact hg₂ (hg ▸ lineGraph_adj_iff_exists.2
      ⟨hf₁₂, c, by rw [h₁]; exact Sym2.mem_mk_right _ _, by rw [h₂]; exact Sym2.mem_mk_right _ _⟩)

/-- If `f` is adjacent to `e₀` and `e₁` but not to `e₂`, and `f ≠ e₂`, then the image of `f` is a
pendant edge at the common endpoint `a` of the images of `e₀` and `e₁`. -/
private theorem exists_image_pendant (φ : G.lineGraph ≃g H.lineGraph) {e₀ e₁ e₂ f : G.edgeSet}
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c))
    (hf₀ : G.lineGraph.Adj f e₀) (hf₁ : G.lineGraph.Adj f e₁) (hf₂ : ¬ G.lineGraph.Adj f e₂)
    (hne₂ : f ≠ e₂) :
    ∃ t : W, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ ((φ f : H.edgeSet) : Sym2 W) = s(a, t) :=
  exists_pendant_of_adj_two hab hac hbc hφ₀ hφ₁ hφ₂ (φ.map_rel_iff.2 hf₀)
    (φ.map_rel_iff.2 hf₁) (fun h => hf₂ (φ.map_rel_iff.1 h)) (fun h => hne₂ (φ.injective h))

/-- Two edges sharing an endpoint `p` and having distinct other endpoints `q ≠ r` are adjacent in
the line graph. -/
private theorem lineGraph_adj_of_chord_pair {p q r : V} {f g : G.edgeSet}
    (hf : (f : Sym2 V) = s(p, q)) (hg : (g : Sym2 V) = s(p, r)) (hqr : q ≠ r) :
    G.lineGraph.Adj f g := by
  refine lineGraph_adj_iff_exists.2 ⟨?_, p, by rw [hf]; exact Sym2.mem_mk_left _ _,
    by rw [hg]; exact Sym2.mem_mk_left _ _⟩
  intro h
  have h' : s(p, q) = s(p, r) := by rw [← hf, ← hg, h]
  rw [Sym2.eq_iff] at h'
  rcases h' with ⟨-, h'⟩ | ⟨h', h''⟩
  · exact hqr h'
  · exact hqr (h''.trans h')

/-- A chord `s(P, Q)` with endpoints distinct from `v` is adjacent in the line graph to the
spoke `s(v, R)` exactly when `R` is one of its endpoints. -/
private theorem chord_adj_spoke_of_ne {v : V} {f g : G.edgeSet} (P Q R : V)
    (hf : (f : Sym2 V) = s(P, Q)) (hg : (g : Sym2 V) = s(v, R)) (hPv : P ≠ v) (hQv : Q ≠ v) :
    G.lineGraph.Adj f g ↔ P = R ∨ Q = R := by
  constructor
  · intro h
    obtain ⟨-, x, hxf, hxg⟩ := lineGraph_adj_iff_exists.1 h
    rw [hg, Sym2.mem_iff] at hxg
    rw [hf, Sym2.mem_iff] at hxf
    rcases hxg with rfl | rfl
    · exact hxf.elim (fun h => absurd h.symm hPv) (fun h => absurd h.symm hQv)
    · exact hxf.imp Eq.symm Eq.symm
  · intro hPR
    refine lineGraph_adj_iff_exists.2 ⟨?_, R, ?_, by rw [hg]; exact Sym2.mem_mk_right _ _⟩
    · intro h
      have hv : v ∈ s(P, Q) := by rw [← hf, h, hg]; exact Sym2.mem_mk_left _ _
      exact (Sym2.mem_iff.1 hv).elim (fun h => hPv h.symm) (fun h => hQv h.symm)
    · rcases hPR with rfl | rfl
      · rw [hf]; exact Sym2.mem_mk_left _ _
      · rw [hf]; exact Sym2.mem_mk_right _ _

/-- A single chord `s(P, Q)` between two spokes `s(v, P)` and `s(v, Q)` maps to a pendant at the
common triangle vertex `a` of their images. -/
private theorem exists_pendant_of_chord (φ : G.lineGraph ≃g H.lineGraph)
    {v P Q R : V} {eP eQ eR f : G.edgeSet} {a b c : W}
    (hP : (eP : Sym2 V) = s(v, P)) (hQ : (eQ : Sym2 V) = s(v, Q)) (hR : (eR : Sym2 V) = s(v, R))
    (hvP : v ≠ P) (hvQ : v ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hφP : ((φ eP : H.edgeSet) : Sym2 W) = s(a, b))
    (hφQ : ((φ eQ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφR : ((φ eR : H.edgeSet) : Sym2 W) = s(b, c))
    (hf : (f : Sym2 V) = s(P, Q)) :
    ∃ t : W, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ ((φ f : H.edgeSet) : Sym2 W) = s(a, t) := by
  have aP : G.lineGraph.Adj f eP :=
    (chord_adj_spoke_of_ne P Q P hf hP hvP.symm hvQ.symm).2 (Or.inl rfl)
  have aQ : G.lineGraph.Adj f eQ :=
    (chord_adj_spoke_of_ne P Q Q hf hQ hvP.symm hvQ.symm).2 (Or.inr rfl)
  have aR : ¬ G.lineGraph.Adj f eR := by
    rw [chord_adj_spoke_of_ne P Q R hf hR hvP.symm hvQ.symm]
    push Not
    exact ⟨hPR, hQR⟩
  have hne : f ≠ eR := fun h => by
    have hv : v ∈ s(P, Q) := by rw [← hf, h, hR]; exact Sym2.mem_mk_left _ _
    exact (Sym2.mem_iff.1 hv).elim hvP hvQ
  exact exists_image_pendant φ hab hac hbc hφP hφQ hφR aP aQ aR hne

/-- The edges of `G` in the chord configuration are the three spokes at `v` together with whichever
of the three chords between their outer endpoints are present (as recorded by `P01, P02, P12`). -/
private theorem mem_edgeSet_iff_of_chord_config {v : V} {e₀ e₁ e₂ : G.edgeSet} {A₀ A₁ A₂ : V}
    (hA₀ : (e₀ : Sym2 V) = s(v, A₀)) (hA₁ : (e₁ : Sym2 V) = s(v, A₁))
    (hA₂ : (e₂ : Sym2 V) = s(v, A₂)) (P01 P02 P12 : Prop)
    (hP01 : P01 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁))
    (hP02 : P02 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂))
    (hP12 : P12 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂))
    (hclass : ∀ e : G.edgeSet, (e : Sym2 V) = s(v, A₀) ∨ (e : Sym2 V) = s(v, A₁) ∨
      (e : Sym2 V) = s(v, A₂) ∨ (P01 ∧ (e : Sym2 V) = s(A₀, A₁)) ∨
      (P02 ∧ (e : Sym2 V) = s(A₀, A₂)) ∨ (P12 ∧ (e : Sym2 V) = s(A₁, A₂))) (p q : V) :
    s(p, q) ∈ G.edgeSet ↔
      (s(p, q) = s(v, A₀) ∨ s(p, q) = s(v, A₁) ∨ s(p, q) = s(v, A₂) ∨
        (P01 ∧ s(p, q) = s(A₀, A₁)) ∨ (P02 ∧ s(p, q) = s(A₀, A₂)) ∨
        (P12 ∧ s(p, q) = s(A₁, A₂))) := by
  constructor
  · intro h; exact hclass ⟨s(p, q), h⟩
  · rintro (h | h | h | ⟨hP, h⟩ | ⟨hP, h⟩ | ⟨hP, h⟩)
    · rw [h, ← hA₀]; exact e₀.property
    · rw [h, ← hA₁]; exact e₁.property
    · rw [h, ← hA₂]; exact e₂.property
    · obtain ⟨f, hf⟩ := hP01 hP; rw [h, ← hf]; exact f.property
    · obtain ⟨f, hf⟩ := hP02 hP; rw [h, ← hf]; exact f.property
    · obtain ⟨f, hf⟩ := hP12 hP; rw [h, ← hf]; exact f.property

/-- In the chord configuration, the edges of `H` are the three sides of the triangle `a, b, c`
together with the pendants at `a, b, c` to `t` corresponding to the chords present. -/
private theorem mem_edgeSet_iff_of_chord_config_image (φ : G.lineGraph ≃g H.lineGraph)
    {e₀ e₁ e₂ : G.edgeSet} {v : V} {A₀ A₁ A₂ : V} {a b c t : W}
    (hA₀ : (e₀ : Sym2 V) = s(v, A₀)) (hA₁ : (e₁ : Sym2 V) = s(v, A₁))
    (hA₂ : (e₂ : Sym2 V) = s(v, A₂))
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c))
    (P01 P02 P12 : Prop)
    (hP01 : P01 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁))
    (hP02 : P02 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂))
    (hP12 : P12 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂))
    (himg01 : P01 → ∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁) →
      ((φ f : H.edgeSet) : Sym2 W) = s(a, t))
    (himg02 : P02 → ∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂) →
      ((φ f : H.edgeSet) : Sym2 W) = s(b, t))
    (himg12 : P12 → ∀ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂) →
      ((φ f : H.edgeSet) : Sym2 W) = s(c, t))
    (hclass : ∀ e : G.edgeSet, (e : Sym2 V) = s(v, A₀) ∨ (e : Sym2 V) = s(v, A₁) ∨
      (e : Sym2 V) = s(v, A₂) ∨ (P01 ∧ (e : Sym2 V) = s(A₀, A₁)) ∨
      (P02 ∧ (e : Sym2 V) = s(A₀, A₂)) ∨ (P12 ∧ (e : Sym2 V) = s(A₁, A₂))) (p q : W) :
    s(p, q) ∈ H.edgeSet ↔
      (s(p, q) = s(a, b) ∨ s(p, q) = s(a, c) ∨ s(p, q) = s(b, c) ∨
        (P01 ∧ s(p, q) = s(a, t)) ∨ (P02 ∧ s(p, q) = s(b, t)) ∨
        (P12 ∧ s(p, q) = s(c, t))) := by
  constructor
  · intro h
    let e := φ.symm ⟨s(p, q), h⟩
    have hq : s(p, q) = ((φ e : H.edgeSet) : Sym2 W) :=
      (congrArg Subtype.val (φ.apply_symm_apply ⟨s(p, q), h⟩)).symm
    rcases hclass e with hc | hc | hc | ⟨hP, hc⟩ | ⟨hP, hc⟩ | ⟨hP, hc⟩
    · exact Or.inl (hq.trans
        ((congrArg (Subtype.val ∘ φ) (Subtype.ext (hc.trans hA₀.symm))).trans hφ₀))
    · exact Or.inr (Or.inl (hq.trans
        ((congrArg (Subtype.val ∘ φ) (Subtype.ext (hc.trans hA₁.symm))).trans hφ₁)))
    · exact Or.inr (Or.inr (Or.inl (hq.trans
        ((congrArg (Subtype.val ∘ φ) (Subtype.ext (hc.trans hA₂.symm))).trans hφ₂))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hP, hq.trans (himg01 hP e hc)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hP, hq.trans (himg02 hP e hc)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hP, hq.trans (himg12 hP e hc)⟩))))
  · rintro (h | h | h | ⟨hP, h⟩ | ⟨hP, h⟩ | ⟨hP, h⟩)
    · rw [h, ← hφ₀]; exact (φ e₀).property
    · rw [h, ← hφ₁]; exact (φ e₁).property
    · rw [h, ← hφ₂]; exact (φ e₂).property
    · obtain ⟨f, hf⟩ := hP01 hP; rw [h, ← himg01 hP f hf]; exact (φ f).property
    · obtain ⟨f, hf⟩ := hP02 hP; rw [h, ← himg02 hP f hf]; exact (φ f).property
    · obtain ⟨f, hf⟩ := hP12 hP; rw [h, ← himg12 hP f hf]; exact (φ f).property

/-- In the chord configuration, every vertex of `H` is `a`, `b`, `c`, or `t`, provided at least one
chord is present. -/
private theorem forall_eq_of_chord_config_image (hH : H.Connected) (φ : G.lineGraph ≃g H.lineGraph)
    {e₀ e₁ e₂ : G.edgeSet} {v : V} {A₀ A₁ A₂ : V} {a b c t : W}
    (hA₀ : (e₀ : Sym2 V) = s(v, A₀)) (hA₁ : (e₁ : Sym2 V) = s(v, A₁))
    (hA₂ : (e₂ : Sym2 V) = s(v, A₂))
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c))
    (P01 P02 P12 : Prop)
    (hP01 : P01 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁))
    (hP02 : P02 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂))
    (hP12 : P12 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂))
    (himg01 : P01 → ∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁) →
      ((φ f : H.edgeSet) : Sym2 W) = s(a, t))
    (himg02 : P02 → ∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂) →
      ((φ f : H.edgeSet) : Sym2 W) = s(b, t))
    (himg12 : P12 → ∀ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂) →
      ((φ f : H.edgeSet) : Sym2 W) = s(c, t))
    (hclass : ∀ e : G.edgeSet, (e : Sym2 V) = s(v, A₀) ∨ (e : Sym2 V) = s(v, A₁) ∨
      (e : Sym2 V) = s(v, A₂) ∨ (P01 ∧ (e : Sym2 V) = s(A₀, A₁)) ∨
      (P02 ∧ (e : Sym2 V) = s(A₀, A₂)) ∨ (P12 ∧ (e : Sym2 V) = s(A₁, A₂)))
    (hP : P01 ∨ P02 ∨ P12) (x : W) : x = a ∨ x = b ∨ x = c ∨ x = t := by
  have hE : H.edgeSet.Nonempty := by
    rcases hP with hP | hP | hP
    · obtain ⟨f, -⟩ := hP01 hP; exact ⟨φ f, (φ f).property⟩
    · obtain ⟨f, -⟩ := hP02 hP; exact ⟨φ f, (φ f).property⟩
    · obtain ⟨f, -⟩ := hP12 hP; exact ⟨φ f, (φ f).property⟩
  exact mem_of_forall_edge_endpoints_mem hH hE
    (S := {x | x = a ∨ x = b ∨ x = c ∨ x = t}) (fun g' x hx => by
      obtain ⟨e, rfl⟩ : ∃ e : G.edgeSet, φ e = g' := ⟨φ.symm g', φ.apply_symm_apply g'⟩
      have key : ∀ {z : Sym2 W} {p q : W}, z = s(p, q) → x ∈ z → x = p ∨ x = q := fun hz hxz =>
        Sym2.mem_iff.1 (hz ▸ hxz)
      rcases hclass e with hc | hc | hc | ⟨hP', hc⟩ | ⟨hP', hc⟩ | ⟨hP', hc⟩
      · have he : e = e₀ := Subtype.ext (hc.trans hA₀.symm)
        exact (key hφ₀ (he ▸ hx)).elim Or.inl (Or.inr ∘ Or.inl)
      · have he : e = e₁ := Subtype.ext (hc.trans hA₁.symm)
        exact (key hφ₁ (he ▸ hx)).elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inl)
      · have he : e = e₂ := Subtype.ext (hc.trans hA₂.symm)
        exact (key hφ₂ (he ▸ hx)).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl)
      · exact (key (himg01 hP' e hc) hx).elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inr)
      · exact (key (himg02 hP' e hc) hx).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)
      · exact (key (himg12 hP' e hc) hx).elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))
    x

/-- Pendants at distinct triangle vertices that are adjacent in the line graph share their outer
endpoint. -/
private theorem pendant_eq_of_adj {t u p q : W} (hpq : p ≠ q) (htp : t ≠ p) (htq : t ≠ q)
    (hup : u ≠ p) (f g : H.edgeSet) (hf : (f : Sym2 W) = s(p, t)) (hg : (g : Sym2 W) = s(q, u))
    (hadj : H.lineGraph.Adj f g) : t = u := by
  obtain ⟨-, x, hxf, hxg⟩ := lineGraph_adj_iff_exists.1 hadj
  rw [hf, Sym2.mem_iff] at hxf
  rw [hg, Sym2.mem_iff] at hxg
  rcases hxf with rfl | rfl <;> rcases hxg with h | h
  · exact absurd h hpq
  · exact absurd h.symm hup
  · exact absurd h htq
  · exact h

/-- In the chord configuration, if at least one chord between `A₀, A₁, A₂` is present, there is
a unique vertex `t` outside `{a, b, c}` to which all chord images attach as pendants. -/
private theorem exists_pendant_image_of_chord (φ : G.lineGraph ≃g H.lineGraph)
    {v : V} {e₀ e₁ e₂ : G.edgeSet} {A₀ A₁ A₂ : V} {a b c : W}
    (hA₀ : (e₀ : Sym2 V) = s(v, A₀)) (hA₁ : (e₁ : Sym2 V) = s(v, A₁))
    (hA₂ : (e₂ : Sym2 V) = s(v, A₂))
    (hvA₀ : v ≠ A₀) (hvA₁ : v ≠ A₁) (hvA₂ : v ≠ A₂)
    (hA₀₁ : A₀ ≠ A₁) (hA₀₂ : A₀ ≠ A₂) (hA₁₂ : A₁ ≠ A₂)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c))
    (hd : ∃ d : G.edgeSet, (d : Sym2 V) = s(A₀, A₁) ∨ (d : Sym2 V) = s(A₀, A₂) ∨
      (d : Sym2 V) = s(A₁, A₂)) :
    ∃ t : W, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧
      (∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁) → ((φ f : H.edgeSet) : Sym2 W) = s(a, t)) ∧
      (∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂) → ((φ f : H.edgeSet) : Sym2 W) = s(b, t)) ∧
      (∀ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂) → ((φ f : H.edgeSet) : Sym2 W) = s(c, t)) := by
  have img01 : ∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁) →
      ∃ t : W, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ ((φ f : H.edgeSet) : Sym2 W) = s(a, t) :=
    fun _ hf => exists_pendant_of_chord φ hA₀ hA₁ hA₂ hvA₀ hvA₁ hA₀₂ hA₁₂ hab hac hbc hφ₀ hφ₁ hφ₂ hf
  have img02 : ∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂) →
      ∃ t : W, t ≠ b ∧ t ≠ a ∧ t ≠ c ∧ ((φ f : H.edgeSet) : Sym2 W) = s(b, t) :=
    fun _ hf => exists_pendant_of_chord φ hA₀ hA₂ hA₁ hvA₀ hvA₂ hA₀₁ hA₁₂.symm hab.symm hbc hac
      (hφ₀.trans Sym2.eq_swap) hφ₂ hφ₁ hf
  have img12 : ∀ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂) →
      ∃ t : W, t ≠ c ∧ t ≠ a ∧ t ≠ b ∧ ((φ f : H.edgeSet) : Sym2 W) = s(c, t) :=
    fun _ hf => exists_pendant_of_chord φ hA₁ hA₂ hA₀ hvA₁ hvA₂ hA₀₁.symm hA₀₂.symm
      hac.symm hbc.symm
      hab (hφ₁.trans Sym2.eq_swap) (hφ₂.trans Sym2.eq_swap) hφ₀ hf
  obtain ⟨d, hd | hd | hd⟩ := hd
  · obtain ⟨t, hta, htb, htc, ht⟩ := img01 d hd
    refine ⟨t, hta, htb, htc, fun f hf => by rw [Subtype.ext (hf.trans hd.symm)]; exact ht,
      fun f hf => ?_, fun f hf => ?_⟩
    · obtain ⟨u, -, hua, -, hu⟩ := img02 f hf
      have hadj := φ.map_rel_iff.2 (lineGraph_adj_of_chord_pair hd hf hA₁₂)
      rwa [← pendant_eq_of_adj hab hta htb hua (φ d) (φ f) ht hu hadj] at hu
    · obtain ⟨u, -, hua, -, hu⟩ := img12 f hf
      have hadj := φ.map_rel_iff.2 (lineGraph_adj_of_chord_pair (hd.trans Sym2.eq_swap) hf hA₀₂)
      rwa [← pendant_eq_of_adj hac hta htc hua (φ d) (φ f) ht hu hadj] at hu
  · obtain ⟨t, htb, hta, htc, ht⟩ := img02 d hd
    refine ⟨t, hta, htb, htc, fun f hf => ?_,
      fun f hf => by rw [Subtype.ext (hf.trans hd.symm)]; exact ht, fun f hf => ?_⟩
    · obtain ⟨u, hua, hub, -, hu⟩ := img01 f hf
      have hadj := φ.map_rel_iff.2 (lineGraph_adj_of_chord_pair hf hd hA₁₂)
      rwa [pendant_eq_of_adj hab hua hub hta (φ f) (φ d) hu ht hadj] at hu
    · obtain ⟨u, huc, -, hub, hu⟩ := img12 f hf
      have hadj := (φ.map_rel_iff.2
        (lineGraph_adj_of_chord_pair (hd.trans Sym2.eq_swap) (hf.trans Sym2.eq_swap) hA₀₁)).symm
      rwa [pendant_eq_of_adj hbc.symm huc hub htc (φ f) (φ d) hu ht hadj] at hu
  · obtain ⟨t, htc, hta, htb, ht⟩ := img12 d hd
    refine ⟨t, hta, htb, htc, fun f hf => ?_, fun f hf => ?_,
      fun f hf => by rw [Subtype.ext (hf.trans hd.symm)]; exact ht⟩
    · obtain ⟨u, hua, -, huc, hu⟩ := img01 f hf
      have hadj := φ.map_rel_iff.2 (lineGraph_adj_of_chord_pair (hf.trans Sym2.eq_swap) hd hA₀₂)
      rwa [pendant_eq_of_adj hac hua huc hta (φ f) (φ d) hu ht hadj] at hu
    · obtain ⟨u, hub, -, huc, hu⟩ := img02 f hf
      have hadj := φ.map_rel_iff.2
        (lineGraph_adj_of_chord_pair (hf.trans Sym2.eq_swap) (hd.trans Sym2.eq_swap) hA₀₁)
      rwa [pendant_eq_of_adj hbc hub huc htb (φ f) (φ d) hu ht hadj] at hu

/-- Given edge characterizations for the 4-vertex chord configuration in `G` and `H`, build the
isomorphism `G ≃g H` for whichever chord `P01`, `P02`, or `P12` is present. -/
private theorem nonempty_iso_of_chord_case_aux {v A₀ A₁ A₂ : V} {a b c t : W}
    (hvA₀ : v ≠ A₀) (hvA₁ : v ≠ A₁) (hvA₂ : v ≠ A₂)
    (hA₀₁ : A₀ ≠ A₁) (hA₀₂ : A₀ ≠ A₂) (hA₁₂ : A₁ ≠ A₂)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hta : t ≠ a) (htb : t ≠ b) (htc : t ≠ c)
    (hverts : ∀ x : V, x = v ∨ x = A₀ ∨ x = A₁ ∨ x = A₂)
    (hvertsH : ∀ x : W, x = a ∨ x = b ∨ x = c ∨ x = t) (P01 P02 P12 : Prop)
    (hGedge : ∀ p q : V, s(p, q) ∈ G.edgeSet ↔
      (s(p, q) = s(v, A₀) ∨ s(p, q) = s(v, A₁) ∨ s(p, q) = s(v, A₂) ∨
        (P01 ∧ s(p, q) = s(A₀, A₁)) ∨ (P02 ∧ s(p, q) = s(A₀, A₂)) ∨ (P12 ∧ s(p, q) = s(A₁, A₂))))
    (hHedge : ∀ p q : W, s(p, q) ∈ H.edgeSet ↔
      (s(p, q) = s(a, b) ∨ s(p, q) = s(a, c) ∨ s(p, q) = s(b, c) ∨
        (P01 ∧ s(p, q) = s(a, t)) ∨ (P02 ∧ s(p, q) = s(b, t)) ∨ (P12 ∧ s(p, q) = s(c, t))))
    (hP_or : P01 ∨ P02 ∨ P12) : Nonempty (G ≃g H) := by
  have hsym : ∀ (ψ : V ≃ W) (p q r u : V), s(ψ p, ψ q) = s(ψ r, ψ u) ↔ s(p, q) = s(r, u) := by
    intro ψ p q r u
    simp only [← Sym2.map_mk]
    exact (Sym2.map.injective ψ.injective).eq_iff
  rcases hP_or with hP01 | hP02 | hP12
  · let ψ := equivOfFour v A₀ A₁ A₂ a b c t hverts hvertsH
      hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂ hab hac hta.symm hbc htb.symm htc.symm
    have h0 : ψ v = a := equivOfFour_apply_zero ..
    have h1 : ψ A₀ = b := equivOfFour_apply_one ..
    have h2 : ψ A₁ = c := equivOfFour_apply_two ..
    have h3 : ψ A₂ = t := equivOfFour_apply_three ..
    refine ⟨⟨ψ, fun {x y} => ?_⟩⟩
    rw [← mem_edgeSet, hHedge, ← mem_edgeSet, hGedge, ← h0, ← h1, ← h2, ← h3]
    simp only [hsym ψ, hP01, true_and]
    constructor <;> rintro (h | h | h | h | h | h) <;> simp [h]
  · have hvertsH' : ∀ x : W, x = b ∨ x = a ∨ x = t ∨ x = c := fun x => by
      rcases hvertsH x with rfl | rfl | rfl | rfl <;> simp
    let ψ := equivOfFour v A₀ A₁ A₂ b a t c hverts hvertsH'
      hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂ hab.symm htb.symm hbc hta.symm hac htc
    have h0 : ψ v = b := equivOfFour_apply_zero ..
    have h1 : ψ A₀ = a := equivOfFour_apply_one ..
    have h2 : ψ A₁ = t := equivOfFour_apply_two ..
    have h3 : ψ A₂ = c := equivOfFour_apply_three ..
    have hsab : s(a, b) = s(ψ v, ψ A₀) := by rw [h0, h1, Sym2.eq_swap]
    have hsct : s(c, t) = s(ψ A₁, ψ A₂) := by rw [h2, h3, Sym2.eq_swap]
    refine ⟨⟨ψ, fun {x y} => ?_⟩⟩
    rw [← mem_edgeSet, hHedge, ← mem_edgeSet, hGedge, hsab, hsct, ← h0, ← h1, ← h2, ← h3]
    simp only [hsym ψ, hP02, true_and]
    constructor <;> rintro (h | h | h | h | h | h) <;> simp [h]
  · have hvertsH' : ∀ x : W, x = c ∨ x = t ∨ x = a ∨ x = b := fun x => by
      rcases hvertsH x with rfl | rfl | rfl | rfl <;> simp
    let ψ := equivOfFour v A₀ A₁ A₂ c t a b hverts hvertsH'
      hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂ htc.symm hac.symm hbc.symm hta htb hab
    have h0 : ψ v = c := equivOfFour_apply_zero ..
    have h1 : ψ A₀ = t := equivOfFour_apply_one ..
    have h2 : ψ A₁ = a := equivOfFour_apply_two ..
    have h3 : ψ A₂ = b := equivOfFour_apply_three ..
    have hsac : s(a, c) = s(ψ v, ψ A₁) := by rw [h0, h2, Sym2.eq_swap]
    have hsbc : s(b, c) = s(ψ v, ψ A₂) := by rw [h0, h3, Sym2.eq_swap]
    have hsat : s(a, t) = s(ψ A₀, ψ A₁) := by rw [h1, h2, Sym2.eq_swap]
    have hsbt : s(b, t) = s(ψ A₀, ψ A₂) := by rw [h1, h3, Sym2.eq_swap]
    refine ⟨⟨ψ, fun {x y} => ?_⟩⟩
    rw [← mem_edgeSet, hHedge, ← mem_edgeSet, hGedge, hsac, hsbc, hsat, hsbt,
      ← h0, ← h1, ← h2, ← h3]
    simp only [hsym ψ, hP12, true_and]
    constructor <;> rintro (h | h | h | h | h | h) <;> simp [h]

/-- In the chord configuration, if at least one chord between `A₀, A₁, A₂` is present, then `G`
and `H` are isomorphic. -/
private theorem nonempty_iso_of_chord_case (hHc : H.Connected) (φ : G.lineGraph ≃g H.lineGraph)
    {v : V} {e₀ e₁ e₂ : G.edgeSet} {A₀ A₁ A₂ : V} {a b c t : W}
    (hA₀ : (e₀ : Sym2 V) = s(v, A₀)) (hA₁ : (e₁ : Sym2 V) = s(v, A₁))
    (hA₂ : (e₂ : Sym2 V) = s(v, A₂))
    (hvA₀ : v ≠ A₀) (hvA₁ : v ≠ A₁) (hvA₂ : v ≠ A₂)
    (hA₀₁ : A₀ ≠ A₁) (hA₀₂ : A₀ ≠ A₂) (hA₁₂ : A₁ ≠ A₂)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hta : t ≠ a) (htb : t ≠ b) (htc : t ≠ c)
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c))
    (hlocal : ∀ f : G.edgeSet, f = e₀ ∨ f = e₁ ∨ f = e₂ ∨ (f : Sym2 V) = s(A₀, A₁) ∨
      (f : Sym2 V) = s(A₀, A₂) ∨ (f : Sym2 V) = s(A₁, A₂))
    (hverts : ∀ x : V, x = v ∨ x = A₀ ∨ x = A₁ ∨ x = A₂)
    (himg01 : ∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁) → ((φ f : H.edgeSet) : Sym2 W) = s(a, t))
    (himg02 : ∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂) → ((φ f : H.edgeSet) : Sym2 W) = s(b, t))
    (himg12 : ∀ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂) → ((φ f : H.edgeSet) : Sym2 W) = s(c, t))
    (hd : ∃ d : G.edgeSet, d ≠ e₀ ∧ d ≠ e₁ ∧ d ≠ e₂) : Nonempty (G ≃g H) := by
  let P01 : Prop := ∃ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁)
  let P02 : Prop := ∃ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂)
  let P12 : Prop := ∃ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂)
  have hclass : ∀ e : G.edgeSet, (e : Sym2 V) = s(v, A₀) ∨ (e : Sym2 V) = s(v, A₁) ∨
      (e : Sym2 V) = s(v, A₂) ∨ (P01 ∧ (e : Sym2 V) = s(A₀, A₁)) ∨
      (P02 ∧ (e : Sym2 V) = s(A₀, A₂)) ∨ (P12 ∧ (e : Sym2 V) = s(A₁, A₂)) := fun e => by
    rcases hlocal e with h | h | h | h | h | h
    · exact Or.inl ((congrArg Subtype.val h).trans hA₀)
    · exact Or.inr (Or.inl ((congrArg Subtype.val h).trans hA₁))
    · exact Or.inr (Or.inr (Or.inl ((congrArg Subtype.val h).trans hA₂)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, h⟩, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, h⟩, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨e, h⟩, h⟩))))
  obtain ⟨d, hd₀, hd₁, hd₂⟩ := hd
  have hP_or : P01 ∨ P02 ∨ P12 := by
    rcases hlocal d with h | h | h | h | h | h
    · exact absurd h hd₀
    · exact absurd h hd₁
    · exact absurd h hd₂
    · exact Or.inl ⟨d, h⟩
    · exact Or.inr (Or.inl ⟨d, h⟩)
    · exact Or.inr (Or.inr ⟨d, h⟩)
  exact nonempty_iso_of_chord_case_aux hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂ hab hac hbc hta htb htc
    hverts (forall_eq_of_chord_config_image hHc φ hA₀ hA₁ hA₂ hφ₀ hφ₁ hφ₂ P01 P02 P12
      id id id (fun _ => himg01) (fun _ => himg02) (fun _ => himg12) hclass hP_or)
    P01 P02 P12 (mem_edgeSet_iff_of_chord_config hA₀ hA₁ hA₂ P01 P02 P12 id id id hclass)
    (mem_edgeSet_iff_of_chord_config_image φ hA₀ hA₁ hA₂ hφ₀ hφ₁ hφ₂ P01 P02 P12
      id id id (fun _ => himg01) (fun _ => himg02) (fun _ => himg12) hclass) hP_or

/-- If a line-graph isomorphism maps the three edges of `incidenceSetEdges G v` onto the sides of
a triangle `a b c` of `H`, and `G` has an edge outside `incidenceSetEdges G v`, then `G` and
`H` are isomorphic. -/
private theorem nonempty_iso_of_three_star_and_chord (hG : G.Connected) (hH : H.Connected)
    (φ : G.lineGraph ≃g H.lineGraph) {v : V} {e₀ e₁ e₂ : G.edgeSet}
    (he₀ : e₀ ∈ G.incidenceSetEdges v) (he₁ : e₁ ∈ G.incidenceSetEdges v)
    (he₂ : e₂ ∈ G.incidenceSetEdges v)
    (hcover : ∀ e ∈ G.incidenceSetEdges v, e = e₀ ∨ e = e₁ ∨ e = e₂)
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c))
    (hd : ∃ d : G.edgeSet, d ≠ e₀ ∧ d ≠ e₁ ∧ d ≠ e₂) : Nonempty (G ≃g H) := by
  obtain ⟨d, hd₀, hd₁, hd₂⟩ := hd
  obtain ⟨d₀₁, d₀₂, d₁₂⟩ := ne_of_triangle_image φ hab hac hbc hφ₀ hφ₁ hφ₂
  obtain ⟨A₀, A₁, A₂, hA₀eq, hA₁eq, hA₂eq, hA₀, hA₁, hA₂, hvA₀, hvA₁, hvA₂,
    hA₀₁, hA₀₂, hA₁₂⟩ := exists_endpoints_of_three_star he₀ he₁ he₂ d₀₁ d₀₂ d₁₂
  have hlocal := eq_spoke_or_chord_of_triangle_image hG φ he₀ he₁ he₂ hcover hab hac hbc hφ₀ hφ₁ hφ₂
  simp only [← hA₀eq, ← hA₁eq, ← hA₂eq] at hlocal
  have hverts : ∀ x : V, x = v ∨ x = A₀ ∨ x = A₁ ∨ x = A₂ :=
    mem_of_forall_edge_endpoints_mem hG ⟨e₀, e₀.property⟩
      (S := {x | x = v ∨ x = A₀ ∨ x = A₁ ∨ x = A₂}) fun e x hx => by
        rcases hlocal e with rfl | rfl | rfl | h | h | h
        · rw [hA₀, Sym2.mem_iff] at hx; exact hx.elim Or.inl (Or.inr ∘ Or.inl)
        · rw [hA₁, Sym2.mem_iff] at hx; exact hx.elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inl)
        · rw [hA₂, Sym2.mem_iff] at hx; exact hx.elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inr)
        · rw [h, Sym2.mem_iff] at hx; exact hx.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl)
        · rw [h, Sym2.mem_iff] at hx; exact hx.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)
        · rw [h, Sym2.mem_iff] at hx
          exact hx.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)
  have hdcl : (d : Sym2 V) = s(A₀, A₁) ∨ (d : Sym2 V) = s(A₀, A₂) ∨ (d : Sym2 V) = s(A₁, A₂) := by
    rcases hlocal d with h | h | h | h | h | h
    · exact absurd h hd₀
    · exact absurd h hd₁
    · exact absurd h hd₂
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨t, hta, htb, htc, himg01, himg02, himg12⟩ := exists_pendant_image_of_chord φ
    hA₀ hA₁ hA₂ hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂ hab hac hbc hφ₀ hφ₁ hφ₂ ⟨d, hdcl⟩
  exact nonempty_iso_of_chord_case hH φ hA₀ hA₁ hA₂ hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂
    hab hac hbc hta htb htc hφ₀ hφ₁ hφ₂ hlocal hverts himg01 himg02 himg12 ⟨d, hd₀, hd₁, hd₂⟩

/-- If a line-graph isomorphism fails to map `incidenceSetEdges G v` into an incidence-edge set,
then either `G ≃g K_{1,3}` and `H ≃g K₃`, or `G ≃g H`. -/
private theorem iso_or_triangle_of_not_star (hG : G.Connected) (hH : H.Connected)
    (φ : G.lineGraph ≃g H.lineGraph) {v : V}
    (hv : ∀ w : W, ∃ e ∈ G.incidenceSetEdges v, φ e ∉ H.incidenceSetEdges w) :
    (Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin 3)) ∧
      Nonempty (H ≃g (⊤ : SimpleGraph (Fin 3)))) ∨ Nonempty (G ≃g H) := by
  classical
  have := hH.nonempty
  obtain ⟨e₀, e₁, e₂, he₀, he₁, he₂, hcover, a, b, c, hab, hac, hbc, hφ₀, hφ₁, hφ₂⟩ :=
    exists_triangle_of_not_star φ hv
  by_cases hall : ∀ e : G.edgeSet, e = e₀ ∨ e = e₁ ∨ e = e₂
  · left
    obtain ⟨d₀₁, d₀₂, d₁₂⟩ := ne_of_triangle_image φ hab hac hbc hφ₀ hφ₁ hφ₂
    refine ⟨nonempty_iso_completeBipartite_of_three_star hG he₀ he₁ he₂ d₀₁ d₀₂ d₁₂ hall,
      nonempty_iso_top_of_triangle hH hab hac hbc hφ₀ hφ₁ hφ₂ (fun f => ?_)⟩
    obtain ⟨e, rfl⟩ : ∃ e : G.edgeSet, φ e = f := ⟨φ.symm f, φ.apply_symm_apply f⟩
    exact (hall e).imp (congrArg φ) (fun h => h.imp (congrArg φ) (congrArg φ))
  · right
    push Not at hall
    exact nonempty_iso_of_three_star_and_chord hG hH φ he₀ he₁ he₂ hcover hab hac hbc hφ₀ hφ₁ hφ₂
      hall

/-- If `φ` and `φ.symm` are `StarPreserving` and `v` has degree at least 2, then the image of
`incidenceSetEdges G v` equals `incidenceSetEdges H w` for some `w`. -/
private theorem exists_image_incidenceSetEdges_eq_of_nontrivial
    (φ : G.lineGraph ≃g H.lineGraph) (hφ : StarPreserving φ) (hφs : StarPreserving φ.symm)
    {v : V} (hv : (G.incidenceSetEdges v).Nontrivial) :
    ∃ w : W, (⇑φ) '' (G.incidenceSetEdges v) = H.incidenceSetEdges w := by
  obtain ⟨w, hw⟩ := (starPreserving_iff φ).1 hφ v
  obtain ⟨u, hu⟩ := (starPreserving_iff φ.symm).1 hφs w
  have hsub : G.incidenceSetEdges v ⊆ G.incidenceSetEdges u := fun e he => by
    have hmem : φ.symm (φ e) ∈ G.incidenceSetEdges u := hu (φ e) (hw e he)
    rwa [RelIso.symm_apply_apply] at hmem
  obtain rfl := eq_of_incidenceSetEdges_subset_of_nontrivial hv hsub
  refine ⟨w, Set.ext fun f => ⟨?_, fun hf => ⟨φ.symm f, hu f hf, φ.apply_symm_apply f⟩⟩⟩
  rintro ⟨e, he, rfl⟩
  exact hw e he

/-- Degree-1 branch of `existsUnique_image_incidenceSetEdges_eq`: when `v` has a single incident
edge `e`, its neighbour `u` has degree at least 2 (since `G` has two distinct edges), and the
other endpoint of `φ e` gives the matching incidence-edge set in `H`. -/
private theorem exists_image_incidenceSetEdges_eq_of_not_nontrivial (hG : G.Connected)
    (φ : G.lineGraph ≃g H.lineGraph) (hφ : StarPreserving φ) (hφs : StarPreserving φ.symm)
    (hE : ∃ e f : G.edgeSet, e ≠ f) {v : V} (hv : ¬(G.incidenceSetEdges v).Nontrivial) :
    ∃ w : W, (⇑φ) '' (G.incidenceSetEdges v) = H.incidenceSetEdges w := by
  classical
  obtain ⟨e₀, f₀, hef₀⟩ := hE
  obtain ⟨e, he⟩ := hG.preconnected.incidenceSetEdges_nonempty ⟨e₀, e₀.property⟩ v
  have hsingle : ∀ f ∈ G.incidenceSetEdges v, f = e :=
    fun f hf => (Set.not_nontrivial_iff.1 hv) hf he
  let u := Sym2.Mem.other (mem_incidenceSetEdges.1 he)
  have hu : (e : Sym2 V) = s(v, u) := (Sym2.other_spec (mem_incidenceSetEdges.1 he)).symm
  have heu : e ∈ G.incidenceSetEdges u := by
    rw [mem_incidenceSetEdges, hu]; exact Sym2.mem_mk_right v u
  have hstar_u : (G.incidenceSetEdges u).Nontrivial := by
    by_contra hnu
    have hsingle_u : ∀ f ∈ G.incidenceSetEdges u, f = e :=
      fun f hf => (Set.not_nontrivial_iff.1 hnu) hf heu
    obtain ⟨d, hd⟩ : ∃ d : G.edgeSet, d ≠ e :=
      if ha : e₀ = e then ⟨f₀, fun h => hef₀ (ha.trans h.symm)⟩ else ⟨e₀, ha⟩
    have hall : ∀ f : G.edgeSet, f = e := forall_of_closed_of_connected hG (v := v) hsingle
      (fun a b ha hadj => by
        subst ha
        obtain ⟨-, x, hxb, hxe⟩ := lineGraph_adj_iff_exists.1 hadj
        rw [hu, Sym2.mem_iff] at hxe
        exact hxe.elim (fun h => hsingle b (h ▸ mem_incidenceSetEdges.2 hxb))
          (fun h => hsingle_u b (h ▸ mem_incidenceSetEdges.2 hxb)))
    exact hd (hall d)
  obtain ⟨wu, hwu⟩ := exists_image_incidenceSetEdges_eq_of_nontrivial φ hφ hφs hstar_u
  have he_wu : φ e ∈ H.incidenceSetEdges wu := hwu ▸ ⟨e, heu, rfl⟩
  let w₁ := Sym2.Mem.other (mem_incidenceSetEdges.1 he_wu)
  have hw₁eq : ((φ e : H.edgeSet) : Sym2 W) = s(wu, w₁) :=
    (Sym2.other_spec (mem_incidenceSetEdges.1 he_wu)).symm
  have hw₁ne : w₁ ≠ wu := H.edge_other_ne (φ e).property (mem_incidenceSetEdges.1 he_wu)
  have hφe_w₁ : φ e ∈ H.incidenceSetEdges w₁ := by
    rw [mem_incidenceSetEdges, hw₁eq]; exact Sym2.mem_mk_right wu w₁
  refine ⟨w₁, Set.ext fun f => ⟨fun ⟨g, hg, hgf⟩ => hgf ▸ hsingle g hg ▸ hφe_w₁, fun hf => ?_⟩⟩
  obtain ⟨u₁, hu₁⟩ := (starPreserving_iff φ.symm).1 hφs w₁
  have he_u₁ : e ∈ G.incidenceSetEdges u₁ := by
    have hmem := hu₁ (φ e) hφe_w₁; rwa [RelIso.symm_apply_apply] at hmem
  rcases Sym2.mem_iff.1 (hu ▸ mem_incidenceSetEdges.1 he_u₁) with rfl | rfl
  · exact ⟨e, he, by rw [← hsingle _ (hu₁ f hf)]; exact φ.apply_symm_apply f⟩
  · by_cases hfn : (H.incidenceSetEdges w₁).Nontrivial
    · exfalso
      have hsubH : H.incidenceSetEdges w₁ ⊆ H.incidenceSetEdges wu := fun g hg =>
        hwu ▸ ⟨φ.symm g, hu₁ g hg, φ.apply_symm_apply g⟩
      exact hw₁ne (eq_of_incidenceSetEdges_subset_of_nontrivial hfn hsubH)
    · exact ⟨e, he, ((Set.not_nontrivial_iff.1 hfn) hf hφe_w₁).symm⟩

/-- If `φ` and `φ.symm` are `StarPreserving` and `G` has two distinct edges, then every vertex of
`G` has a unique corresponding vertex of `H`: the centre of the image of its incidence-edge set. -/
private theorem existsUnique_image_incidenceSetEdges_eq (hG : G.Connected) (hH : H.Connected)
    (φ : G.lineGraph ≃g H.lineGraph) (hφ : StarPreserving φ) (hφs : StarPreserving φ.symm)
    (hE : ∃ e f : G.edgeSet, e ≠ f) (v : V) :
    ∃! w : W, (⇑φ) '' (G.incidenceSetEdges v) = H.incidenceSetEdges w := by
  obtain ⟨e₀, f₀, hef₀⟩ := hE
  have hEH : ∃ e f : H.edgeSet, e ≠ f := ⟨φ e₀, φ f₀, fun h => hef₀ (φ.injective h)⟩
  have hex : ∃ w : W, (⇑φ) '' (G.incidenceSetEdges v) = H.incidenceSetEdges w := by
    by_cases hv : (G.incidenceSetEdges v).Nontrivial
    · exact exists_image_incidenceSetEdges_eq_of_nontrivial φ hφ hφs hv
    · exact exists_image_incidenceSetEdges_eq_of_not_nontrivial hG φ hφ hφs ⟨e₀, f₀, hef₀⟩ hv
  obtain ⟨w, hw⟩ := hex
  exact ⟨w, hw, fun w' hw' => eq_of_incidenceSetEdges_eq hH hEH (hw'.symm.trans hw)⟩

/-- Helper for `nonempty_iso_of_starPreserving`: if
`φ '' incidenceSetEdges G x = incidenceSetEdges H (ψ x)`
and `ψ x ∈ eH`, then `x ∈ φ.symm eH`. -/
private theorem mem_symm_of_image_incidenceSetEdges_eq (φ : G.lineGraph ≃g H.lineGraph)
    {x : V} {w : W} (hψ : (⇑φ) '' (G.incidenceSetEdges x) = H.incidenceSetEdges w)
    {eH : H.edgeSet} (hw : w ∈ (eH : Sym2 W)) : x ∈ ((φ.symm eH : G.edgeSet) : Sym2 V) := by
  have h1 : eH ∈ (⇑φ) '' G.incidenceSetEdges x := hψ.symm ▸ mem_incidenceSetEdges.2 hw
  obtain ⟨e, he, rfl⟩ := h1
  rw [RelIso.symm_apply_apply]
  exact mem_incidenceSetEdges.1 he

/-- If a line-graph isomorphism and its inverse both preserve stars, and `G` has two distinct
edges, then `G ≃g H`, by sending each vertex to the centre of the image of its star. -/
private theorem nonempty_iso_of_starPreserving (hG : G.Connected) (hH : H.Connected)
    (φ : G.lineGraph ≃g H.lineGraph) (hφ : StarPreserving φ) (hφs : StarPreserving φ.symm)
    (hE : ∃ e f : G.edgeSet, e ≠ f) : Nonempty (G ≃g H) := by
  obtain ⟨e₀, f₀, hef₀⟩ := hE
  have hEH : ∃ e f : H.edgeSet, e ≠ f := ⟨φ e₀, φ f₀, fun h => hef₀ (φ.injective h)⟩
  choose ψ hψ using fun v =>
    (existsUnique_image_incidenceSetEdges_eq hG hH φ hφ hφs ⟨e₀, f₀, hef₀⟩ v).exists
  choose χ hχ using fun w =>
    (existsUnique_image_incidenceSetEdges_eq hH hG φ.symm hφs hφ hEH w).exists
  have hχψ : ∀ v : V, χ (ψ v) = v := fun v => eq_of_incidenceSetEdges_eq hG ⟨e₀, f₀, hef₀⟩ <| by
    rw [← hχ (ψ v), ← hψ v, Set.image_image]
    simp [RelIso.symm_apply_apply]
  have hψχ : ∀ w : W, ψ (χ w) = w := fun w => eq_of_incidenceSetEdges_eq hH hEH <| by
    rw [← hψ (χ w), ← hχ w, Set.image_image]
    simp [RelIso.apply_symm_apply]
  let e : V ≃ W := ⟨ψ, χ, hχψ, hψχ⟩
  refine ⟨⟨e, fun {x y} => ⟨fun hxy => ?_, fun hxy => ?_⟩⟩⟩
  · have hne : x ≠ y := fun h => hxy.ne (congrArg e h)
    let eH : H.edgeSet := ⟨s(e x, e y), (mem_edgeSet H).2 hxy⟩
    have hx := mem_symm_of_image_incidenceSetEdges_eq φ (hψ x) (eH := eH) (Sym2.mem_mk_left _ _)
    have hy := mem_symm_of_image_incidenceSetEdges_eq φ (hψ y) (eH := eH) (Sym2.mem_mk_right _ _)
    rw [← mem_edgeSet, ← (Sym2.mem_and_mem_iff hne).1 ⟨hx, hy⟩]
    exact (φ.symm eH).property
  · have hne' : e x ≠ e y := fun h => hxy.ne (e.injective h)
    let eG : G.edgeSet := ⟨s(x, y), (mem_edgeSet G).2 hxy⟩
    have hx : e x ∈ ((φ eG : H.edgeSet) : Sym2 W) :=
      mem_incidenceSetEdges.1 (hψ x ▸ ⟨eG, mem_incidenceSetEdges.2 (Sym2.mem_mk_left _ _), rfl⟩)
    have hy : e y ∈ ((φ eG : H.edgeSet) : Sym2 W) :=
      mem_incidenceSetEdges.1 (hψ y ▸ ⟨eG, mem_incidenceSetEdges.2 (Sym2.mem_mk_right _ _), rfl⟩)
    rw [← mem_edgeSet, ← (Sym2.mem_and_mem_iff hne').1 ⟨hx, hy⟩]
    exact (φ eG).property

/-- In a connected graph with a unique edge `s(a, b)`, every vertex is `a` or `b` and adjacency
holds iff the pair is `{a, b}`. -/
private theorem verts_and_adj_of_single_edge (hG : G.Connected) (e0 : G.edgeSet)
    (hcover : ∀ e : G.edgeSet, e = e0) {a b : V} (he0 : (e0 : Sym2 V) = s(a, b)) :
    (∀ x : V, x = a ∨ x = b) ∧
    (∀ x y : V, G.Adj x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  refine ⟨mem_of_forall_edge_endpoints_mem hG ⟨e0, e0.property⟩
      (S := {x | x = a ∨ x = b}) fun e x hx => by
        rw [hcover e, he0, Sym2.mem_iff] at hx; exact hx,
    fun x y => ⟨fun hxy => ?_, ?_⟩⟩
  · have h : s(x, y) = s(a, b) :=
      (congrArg Subtype.val (hcover ⟨s(x, y), (mem_edgeSet G).2 hxy⟩)).trans he0
    exact Sym2.eq_iff.1 h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [← mem_edgeSet, ← he0]; exact e0.property
    · rw [adj_comm, ← mem_edgeSet, ← he0]; exact e0.property

/-- Connected graphs each having exactly one edge are isomorphic. -/
private theorem nonempty_iso_of_forall_edgeSet_eq (hG : G.Connected) (hH : H.Connected)
    (φ : G.lineGraph ≃g H.lineGraph) (e0 : G.edgeSet)
    (hcover : ∀ e : G.edgeSet, e = e0) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨a, b, he0, hab⟩ : ∃ a b : V, (e0 : Sym2 V) = s(a, b) ∧ a ≠ b := by
    obtain ⟨v, hv⟩ := e0
    induction v using Sym2.inductionOn with
    | mk a b => exact ⟨a, b, rfl, ((mem_edgeSet G).1 hv).ne⟩
  obtain ⟨p, q, hf0, hpq⟩ : ∃ p q : W, ((φ e0 : H.edgeSet) : Sym2 W) = s(p, q) ∧ p ≠ q := by
    obtain ⟨v, hv⟩ := φ e0
    induction v using Sym2.inductionOn with
    | mk p q => exact ⟨p, q, rfl, ((mem_edgeSet H).1 hv).ne⟩
  have hcoverH : ∀ e : H.edgeSet, e = φ e0 := fun e => by
    have h := hcover (φ.symm e)
    simpa using congrArg φ h
  obtain ⟨hvertsG, hadjG⟩ := verts_and_adj_of_single_edge hG e0 hcover he0
  obtain ⟨hvertsH, hadjH⟩ := verts_and_adj_of_single_edge hH (φ e0) hcoverH hf0
  let ψ : V → W := fun x => if x = a then p else q
  let χ : W → V := fun x => if x = p then a else b
  have hψa : ψ a = p := by simp [ψ]
  have hψb : ψ b = q := by simp [ψ, hab.symm]
  have hχp : χ p = a := by simp [χ]
  have hχq : χ q = b := by simp [χ, hpq.symm]
  let e : V ≃ W := ⟨ψ, χ, fun x => by rcases hvertsG x with rfl | rfl <;> simp [hψa, hψb, hχp, hχq],
    fun x => by rcases hvertsH x with rfl | rfl <;> simp [hψa, hψb, hχp, hχq]⟩
  refine ⟨⟨e, fun {x y} => ?_⟩⟩
  rw [hadjH, hadjG]
  rcases hvertsG x with rfl | rfl <;> rcases hvertsG y with rfl | rfl <;>
    simp [e, hψa, hψb, hab, hab.symm, hpq, hpq.symm]

/-- **Whitney's isomorphism theorem.** Connected simple graphs (finite or infinite) with isomorphic
line graphs are isomorphic, except for the pair `K₃` and `K_{1,3}`.

See H. Whitney, *Congruent graphs and the connectivity of graphs*, Amer. J. Math. 54 (1932),
150–168; U. Knauer, K. Knauer, *Algebraic Graph Theory: Morphisms, Monoids and Matrices*, 2nd ed.,
De Gruyter, 2019, Theorem 5.2.8. -/
theorem nonempty_iso_of_lineGraph_iso (hG : G.Connected) (hH : H.Connected)
    (φ : G.lineGraph ≃g H.lineGraph)
    (hexc : ¬ (Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3))) ∧
        Nonempty (H ≃g completeBipartiteGraph (Fin 1) (Fin 3))) ∧
      ¬ (Nonempty (H ≃g (⊤ : SimpleGraph (Fin 3))) ∧
        Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin 3)))) :
    Nonempty (G ≃g H) := by
  classical
  by_cases hempty : G.edgeSet = ∅
  · have hHempty : H.edgeSet = ∅ := Set.eq_empty_iff_forall_notMem.2 fun f hf =>
      Set.eq_empty_iff_forall_notMem.1 hempty _ (φ.symm ⟨f, hf⟩).property
    exact nonempty_iso_of_edgeSet_eq_empty hG hH hempty hHempty
  · have hGne : G.edgeSet.Nonempty := Set.ne_empty_iff_nonempty.1 hempty
    by_cases hdist : ∃ e f : G.edgeSet, e ≠ f
    · by_cases hstar : StarPreserving φ
      · by_cases hstars : StarPreserving φ.symm
        · exact nonempty_iso_of_starPreserving hG hH φ hstar hstars hdist
        · simp only [starPreserving_iff, not_forall, not_exists, exists_prop] at hstars
          obtain ⟨w, hw⟩ := hstars
          rcases iso_or_triangle_of_not_star hH hG φ.symm hw with h | h
          · exact absurd ⟨h.2, h.1⟩ hexc.1
          · obtain ⟨e⟩ := h; exact ⟨e.symm⟩
      · simp only [starPreserving_iff, not_forall, not_exists, exists_prop] at hstar
        obtain ⟨v, hv⟩ := hstar
        rcases iso_or_triangle_of_not_star hG hH φ hv with h | h
        · exact absurd ⟨h.2, h.1⟩ hexc.2
        · exact h
    · obtain ⟨e0, he0⟩ := hGne
      exact nonempty_iso_of_forall_edgeSet_eq hG hH φ ⟨e0, he0⟩
        (fun e => by_contra fun hne => hdist ⟨e, ⟨e0, he0⟩, hne⟩)

end Iso

end SimpleGraph
