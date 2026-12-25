/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.LineGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.SimpleGraph.LineGraph.Star

/-!
# Whitney's line graph isomorphism theorem

This file proves Whitney's line graph isomorphism theorem: any two connected simple graphs (finite
or infinite) with isomorphic line graphs are isomorphic, except for the pair `K₃` and `K_{1,3}`,
whose line graphs are both `K₃`.

## Main results

* `SimpleGraph.Preconnected.nonempty_iso_top_of_triangle`: a preconnected graph whose edges are
  the three sides of a triangle is isomorphic to `K₃`.
* `SimpleGraph.exists_endpoints_of_three_star`: three distinct edges incident to `v` have
  pairwise distinct other endpoints distinct from `v`.
* `SimpleGraph.Iso.eq_spoke_or_chord_of_triangle_image`: when `φ` maps a 3-star at `v` onto a
  triangle, every edge of `G` is a spoke at `v` or a chord between the outer endpoints.
* `SimpleGraph.Iso.exists_endpoints_of_triangle_image`: when `φ` maps a 3-star at `v` onto a
  triangle, the outer endpoints together with `v` enumerate the vertex set of `G` via
  `![v, A₀, A₁, A₂]` and every edge is a spoke at `v` or a chord between them.
* `SimpleGraph.Iso.ofStarPreserving`: the graph isomorphism `G ≃g H` induced by a star-preserving
  line-graph isomorphism whose inverse is also star-preserving.
* `SimpleGraph.Iso.incidenceSetEdges_ofStarPreserving` and
  `SimpleGraph.Iso.sym2Map_ofStarPreserving`: `Iso.ofStarPreserving` sends each vertex to the
  centre of its `φ`-image star and induces `φ` on edges.
* `SimpleGraph.Iso.lineGraph_ofStarPreserving`: the line-graph isomorphism induced by
  `Iso.ofStarPreserving` is `φ`.
* `SimpleGraph.nonempty_iso_of_lineGraph_iso`: Whitney's line graph isomorphism theorem for all
  connected simple graphs.

## References

* H. Whitney, *Congruent graphs and the connectivity of graphs*, Amer. J. Math. 54 (1932), 150–168.
* U. Knauer, K. Knauer, *Algebraic Graph Theory: Morphisms, Monoids and Matrices*, 2nd ed.,
  De Gruyter, 2019, Theorem 5.2.8.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

section Iso

variable {W : Type*} {H : SimpleGraph W}

/-- `![x₀, x₁, x₂]` is bijective when its entries are pairwise distinct and cover the type. -/
private theorem bijective_vecCons_three {α : Type*} {x₀ x₁ x₂ : α} (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂)
    (h₁₂ : x₁ ≠ x₂) (hcover : ∀ x, x = x₀ ∨ x = x₁ ∨ x = x₂) :
    Function.Bijective ![x₀, x₁, x₂] :=
  ⟨fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm],
   fun x => by
     rcases hcover x with rfl | rfl | rfl
     exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩

/-- `![x₀, x₁, x₂, x₃]` is bijective when its entries are pairwise distinct and cover the type. -/
private theorem bijective_vecCons_four {α : Type*} {x₀ x₁ x₂ x₃ : α} (h₀₁ : x₀ ≠ x₁)
    (h₀₂ : x₀ ≠ x₂) (h₀₃ : x₀ ≠ x₃) (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hcover : ∀ x, x = x₀ ∨ x = x₁ ∨ x = x₂ ∨ x = x₃) :
    Function.Bijective ![x₀, x₁, x₂, x₃] :=
  ⟨fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm],
   fun x => by
     rcases hcover x with rfl | rfl | rfl | rfl
     exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]⟩

/-- A preconnected graph whose edge set is nonempty and a subsingleton is isomorphic to `K₂`. -/
private theorem nonempty_iso_top_fin_two_of_edgeSet_subsingleton {U : Type*} {K : SimpleGraph U}
    (hK : K.Preconnected) (hne : K.edgeSet.Nonempty) (hsub : K.edgeSet.Subsingleton) :
    Nonempty (K ≃g (⊤ : SimpleGraph (Fin 2))) := by
  obtain ⟨f₀, hf₀⟩ := hne
  obtain ⟨p, q, rfl⟩ : ∃ p q : U, f₀ = s(p, q) := Sym2.inductionOn f₀ fun p q => ⟨p, q, rfl⟩
  exact hK.nonempty_iso_top_fin_two_of_adj ((mem_edgeSet K).1 hf₀)
    (fun x hx => Sym2.congr_right.1 (hsub ((mem_edgeSet K).2 hx) hf₀))
    (fun x hx => Sym2.congr_right.1 ((hsub ((mem_edgeSet K).2 hx) hf₀).trans Sym2.eq_swap))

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

/-- A preconnected graph whose edges are exactly the three sides of a triangle is isomorphic to
`K₃`. -/
theorem Preconnected.nonempty_iso_top_of_triangle {W : Type*} {H : SimpleGraph W}
    (hH : H.Preconnected) {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {f₀ f₁ f₂ : H.edgeSet} (h₀ : (f₀ : Sym2 W) = s(a, b)) (h₁ : (f₁ : Sym2 W) = s(a, c))
    (h₂ : (f₂ : Sym2 W) = s(b, c))
    (hcover : ∀ f : H.edgeSet, f = f₀ ∨ f = f₁ ∨ f = f₂) :
    Nonempty (H ≃g (⊤ : SimpleGraph (Fin 3))) := by
  have hverts : ∀ x : W, x = a ∨ x = b ∨ x = c :=
    hH.mem_of_forall_edge_endpoints_mem ⟨f₀, f₀.property⟩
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
  have hf := bijective_vecCons_three hab hac hbc hverts
  exact ⟨(RelIso.ofBijective (r := (⊤ : SimpleGraph (Fin 3)).Adj) (s := H.Adj) ![a, b, c] hf
    fun i j => by simp [top_adj, hadj, hf.1.eq_iff]).symm⟩

/-- Given three distinct edges `e₀, e₁, e₂` incident to `v`, their other endpoints `A₀, A₁, A₂` are
pairwise distinct and distinct from `v`, with `eᵢ = s(v, Aᵢ)`. -/
theorem exists_endpoints_of_three_star {v : V} {e₀ e₁ e₂ : G.edgeSet}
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
   other_ne_other_of_ne (mem_incidenceSetEdges.1 he₀) (mem_incidenceSetEdges.1 he₁) h₀₁,
   other_ne_other_of_ne (mem_incidenceSetEdges.1 he₀) (mem_incidenceSetEdges.1 he₂) h₀₂,
   other_ne_other_of_ne (mem_incidenceSetEdges.1 he₁) (mem_incidenceSetEdges.1 he₂) h₁₂⟩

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
    hG.preconnected.mem_of_forall_edge_endpoints_mem ⟨e₀, e₀.property⟩
      (S := {x | x = v ∨ x = A₀ ∨ x = A₁ ∨ x = A₂}) fun e x hx => by
        rcases hcover e with rfl | rfl | rfl
        · rw [hA₀, Sym2.mem_iff] at hx; exact hx.elim Or.inl (Or.inr ∘ Or.inl)
        · rw [hA₁, Sym2.mem_iff] at hx; exact hx.elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inl)
        · rw [hA₂, Sym2.mem_iff] at hx; exact hx.elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inr)
  have hf := bijective_vecCons_four hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂ hverts
  have hg : Function.Bijective (![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2] :
      Fin 4 → Fin 1 ⊕ Fin 3) :=
    ⟨by decide, fun z => by
      rcases z with k | k <;> fin_cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩⟩
  refine ⟨(RelIso.ofBijective _ hf fun _ _ => Iff.rfl : G.comap ![v, A₀, A₁, A₂] ≃g G).symm.trans
    (RelIso.ofBijective _ hg fun i j => ?_)⟩
  rw [comap_adj, adj_iff_of_three_star hA₀ hA₁ hA₂ hcover]
  fin_cases i <;> fin_cases j <;>
    simp [hvA₀, hvA₁, hvA₂, hvA₀.symm, hvA₁.symm, hvA₂.symm,
      hA₀₁, hA₀₂, hA₁₂, hA₀₁.symm, hA₀₂.symm, hA₁₂.symm]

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
  obtain ⟨-, hf₀₂, hf₁₂⟩ := ne_of_eq_triangle_sides hab hac hbc h₀ h₁ h₂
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
    G.lineGraph.Adj f g :=
  lineGraph_adj_iff_exists.2
    ⟨fun h => hqr (Sym2.congr_right.1 (hf.symm.trans ((congrArg Subtype.val h).trans hg))),
      p, by rw [hf]; exact Sym2.mem_mk_left _ _, by rw [hg]; exact Sym2.mem_mk_left _ _⟩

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
  exact hH.preconnected.mem_of_forall_edge_endpoints_mem hE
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
a vertex `t` outside `{a, b, c}` to which all chord images attach as pendants. -/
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

/-- Build `G ≃g H` in the 4-vertex chord configuration when the first chord `P01` is present. -/
private theorem nonempty_iso_of_chord_case_of_first {v A₀ A₁ A₂ : V} {a b c t : W}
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
    (hP01 : P01) : Nonempty (G ≃g H) := by
  let f : Fin 4 → V := ![v, A₀, A₁, A₂]
  let g : Fin 4 → W := ![a, b, c, t]
  have hf : Function.Bijective f := bijective_vecCons_four hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂ hverts
  have hg : Function.Bijective g :=
    bijective_vecCons_four hab hac hta.symm hbc htb.symm htc.symm hvertsH
  have hfsym : ∀ i j k l : Fin 4, s(f i, f j) = s(f k, f l) ↔ s(i, j) = s(k, l) := fun i j k l => by
    simp only [← Sym2.map_mk]
    exact (Sym2.map.injective hf.1).eq_iff
  have hgsym : ∀ i j k l : Fin 4, s(g i, g j) = s(g k, g l) ↔ s(i, j) = s(k, l) := fun i j k l => by
    simp only [← Sym2.map_mk]
    exact (Sym2.map.injective hg.1).eq_iff
  have hf0 : v = f 0 := rfl
  have hf1 : A₀ = f 1 := rfl
  have hf2 : A₁ = f 2 := rfl
  have hf3 : A₂ = f 3 := rfl
  have hg0 : a = g 0 := rfl
  have hg1 : b = g 1 := rfl
  have hg2 : c = g 2 := rfl
  have hg3 : t = g 3 := rfl
  refine ⟨(RelIso.ofBijective f hf fun _ _ => Iff.rfl : G.comap f ≃g G).symm.trans
    (RelIso.ofBijective g hg fun i j => ?_)⟩
  rw [comap_adj, ← mem_edgeSet, hHedge, ← mem_edgeSet, hGedge, hg0, hg1, hg2, hg3, hf0, hf1, hf2,
    hf3]
  simp only [hgsym, hfsym, hP01, true_and]
  tauto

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
  rcases hP_or with hP01 | hP02 | hP12
  · exact nonempty_iso_of_chord_case_of_first hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂
      hab hac hbc hta htb htc hverts hvertsH P01 P02 P12 hGedge hHedge hP01
  · exact nonempty_iso_of_chord_case_of_first hvA₀ hvA₂ hvA₁ hA₀₂ hA₀₁ hA₁₂.symm
      hab.symm hbc hac htb hta htc
      (fun x => by rcases hverts x with rfl | rfl | rfl | rfl <;> simp)
      (fun x => by rcases hvertsH x with rfl | rfl | rfl | rfl <;> simp)
      P02 P01 P12
      (fun p q => (hGedge p q).trans (by rw [Sym2.eq_swap (a := A₂) (b := A₁)]; tauto))
      (fun p q => (hHedge p q).trans (by rw [Sym2.eq_swap (a := b) (b := a)]; tauto))
      hP02
  · exact nonempty_iso_of_chord_case_of_first hvA₂ hvA₁ hvA₀ hA₁₂.symm hA₀₂.symm hA₀₁.symm
      hbc.symm hac.symm hab.symm htc htb hta
      (fun x => by rcases hverts x with rfl | rfl | rfl | rfl <;> simp)
      (fun x => by rcases hvertsH x with rfl | rfl | rfl | rfl <;> simp)
      P12 P02 P01
      (fun p q => (hGedge p q).trans (by
        rw [Sym2.eq_swap (a := A₂) (b := A₁), Sym2.eq_swap (a := A₂) (b := A₀),
          Sym2.eq_swap (a := A₁) (b := A₀)]; tauto))
      (fun p q => (hHedge p q).trans (by
        rw [Sym2.eq_swap (a := c) (b := b), Sym2.eq_swap (a := c) (b := a),
          Sym2.eq_swap (a := b) (b := a)]; tauto))
      hP12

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

/-- An edge of `H` adjacent to the side `s(a, b)` of the triangle `a, b, c` and different from the
sides is adjacent to `s(a, c)` or to `s(b, c)`. -/
private theorem adj_or_adj_of_adj_triangle_side {a b c : W} {f₀ f₁ f₂ g : H.edgeSet}
    (h₀ : (f₀ : Sym2 W) = s(a, b)) (h₁ : (f₁ : Sym2 W) = s(a, c))
    (h₂ : (f₂ : Sym2 W) = s(b, c)) (hg₀ : H.lineGraph.Adj g f₀) (hg₁ : g ≠ f₁) (hg₂ : g ≠ f₂) :
    H.lineGraph.Adj g f₁ ∨ H.lineGraph.Adj g f₂ := by
  obtain ⟨-, x, hxg, hxf⟩ := lineGraph_adj_iff_exists.1 hg₀
  rw [h₀, Sym2.mem_iff] at hxf
  rcases hxf with rfl | rfl
  · exact Or.inl (lineGraph_adj_iff_exists.2 ⟨hg₁, x, hxg, by rw [h₁]; exact Sym2.mem_mk_left _ _⟩)
  · exact Or.inr (lineGraph_adj_iff_exists.2 ⟨hg₂, x, hxg, by rw [h₂]; exact Sym2.mem_mk_left _ _⟩)

/-- When a 3-star at `v` maps onto a triangle `a, b, c`, an edge outside `incidenceSetEdges G v`
that is adjacent to one edge of the star is adjacent to another one. -/
private theorem adj_other_of_adj_star (φ : G.lineGraph ≃g H.lineGraph) {v : V}
    {e₀ e₁ e₂ : G.edgeSet} (he₀ : e₀ ∈ G.incidenceSetEdges v) (he₁ : e₁ ∈ G.incidenceSetEdges v)
    (he₂ : e₂ ∈ G.incidenceSetEdges v)
    (hcover : ∀ e ∈ G.incidenceSetEdges v, e = e₀ ∨ e = e₁ ∨ e = e₂)
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c))
    {f e : G.edgeSet} (hf : f ∉ G.incidenceSetEdges v) (he : e ∈ G.incidenceSetEdges v)
    (hfe : G.lineGraph.Adj f e) :
    ∃ e' ∈ G.incidenceSetEdges v, e' ≠ e ∧ G.lineGraph.Adj f e' := by
  have hnot : ∀ e' ∈ G.incidenceSetEdges v, φ f ≠ φ e' := fun e' he' h => hf (φ.injective h ▸ he')
  have himg : H.lineGraph.Adj (φ f) (φ e) := φ.map_rel_iff.2 hfe
  have back : ∀ e' : G.edgeSet, H.lineGraph.Adj (φ f) (φ e') → G.lineGraph.Adj f e' :=
    fun _ h => φ.map_rel_iff.1 h
  obtain ⟨d₀₁, d₀₂, d₁₂⟩ := φ.ne_of_triangle_image hab hac hbc hφ₀ hφ₁ hφ₂
  rcases hcover e he with rfl | rfl | rfl
  · rcases adj_or_adj_of_adj_triangle_side hφ₀ hφ₁ hφ₂ himg (hnot e₁ he₁) (hnot e₂ he₂) with h | h
    · exact ⟨e₁, he₁, d₀₁.symm, back _ h⟩
    · exact ⟨e₂, he₂, d₀₂.symm, back _ h⟩
  · rcases adj_or_adj_of_adj_triangle_side (a := a) (b := c) (c := b) hφ₁ hφ₀
      (hφ₂.trans Sym2.eq_swap) himg (hnot e₀ he₀) (hnot e₂ he₂) with h | h
    · exact ⟨e₀, he₀, d₀₁, back _ h⟩
    · exact ⟨e₂, he₂, d₁₂.symm, back _ h⟩
  · rcases adj_or_adj_of_adj_triangle_side (a := b) (b := c) (c := a) hφ₂
      (hφ₀.trans Sym2.eq_swap) (hφ₁.trans Sym2.eq_swap) himg (hnot e₀ he₀) (hnot e₁ he₁) with h | h
    · exact ⟨e₀, he₀, d₀₂, back _ h⟩
    · exact ⟨e₁, he₁, d₁₂, back _ h⟩

/-- An edge outside `incidenceSetEdges G v` adjacent to two distinct edges `e`, `e'` of the star
joins the endpoints of `e` and `e'` other than `v`. -/
private theorem eq_mk_other_of_adj_two {v : V} {f e e' : G.edgeSet} (hf : f ∉ G.incidenceSetEdges v)
    (he : e ∈ G.incidenceSetEdges v) (he' : e' ∈ G.incidenceSetEdges v)
    (hfe : G.lineGraph.Adj f e) (hfe' : G.lineGraph.Adj f e') (hne : e ≠ e') :
    (f : Sym2 V) = s(Sym2.Mem.other (mem_incidenceSetEdges.1 he),
      Sym2.Mem.other (mem_incidenceSetEdges.1 he')) := by
  have hvf : v ∉ (f : Sym2 V) := mt mem_incidenceSetEdges.2 hf
  have k := other_mem_of_notMem_of_lineGraph_adj hvf hfe (mem_incidenceSetEdges.1 he)
  have k' := other_mem_of_notMem_of_lineGraph_adj hvf hfe' (mem_incidenceSetEdges.1 he')
  have hne' : Sym2.Mem.other (mem_incidenceSetEdges.1 he) ≠
      Sym2.Mem.other (mem_incidenceSetEdges.1 he') :=
    other_ne_other_of_ne (mem_incidenceSetEdges.1 he) (mem_incidenceSetEdges.1 he') hne
  exact (Sym2.mem_and_mem_iff hne').1 ⟨k, k'⟩

/-- Every edge outside `incidenceSetEdges G v` that is adjacent to an edge of the star is a chord
joining two of the three outer endpoints. -/
private theorem chord_of_adj_star (φ : G.lineGraph ≃g H.lineGraph) {v : V} {e₀ e₁ e₂ : G.edgeSet}
    (he₀ : e₀ ∈ G.incidenceSetEdges v) (he₁ : e₁ ∈ G.incidenceSetEdges v)
    (he₂ : e₂ ∈ G.incidenceSetEdges v)
    (hcover : ∀ e ∈ G.incidenceSetEdges v, e = e₀ ∨ e = e₁ ∨ e = e₂)
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c))
    {f : G.edgeSet} (hf : f ∉ G.incidenceSetEdges v) {e : G.edgeSet}
    (he : e ∈ G.incidenceSetEdges v) (hfe : G.lineGraph.Adj f e) :
    (f : Sym2 V) = s(Sym2.Mem.other (mem_incidenceSetEdges.1 he₀),
        Sym2.Mem.other (mem_incidenceSetEdges.1 he₁)) ∨
    (f : Sym2 V) = s(Sym2.Mem.other (mem_incidenceSetEdges.1 he₀),
        Sym2.Mem.other (mem_incidenceSetEdges.1 he₂)) ∨
    (f : Sym2 V) = s(Sym2.Mem.other (mem_incidenceSetEdges.1 he₁),
        Sym2.Mem.other (mem_incidenceSetEdges.1 he₂)) := by
  obtain ⟨e', he', hne, hfe'⟩ :=
    adj_other_of_adj_star φ he₀ he₁ he₂ hcover hab hac hbc hφ₀ hφ₁ hφ₂ hf he hfe
  have hchord := eq_mk_other_of_adj_two hf he he' hfe hfe' hne.symm
  rcases hcover e he with rfl | rfl | rfl <;> rcases hcover e' he' with rfl | rfl | rfl
  · exact absurd rfl hne.symm
  · exact Or.inl hchord
  · exact Or.inr (Or.inl hchord)
  · exact Or.inl (hchord.trans Sym2.eq_swap)
  · exact absurd rfl hne.symm
  · exact Or.inr (Or.inr hchord)
  · exact Or.inr (Or.inl (hchord.trans Sym2.eq_swap))
  · exact Or.inr (Or.inr (hchord.trans Sym2.eq_swap))
  · exact absurd rfl hne.symm

/-- If `G` is preconnected, `e₀, e₁, e₂` are all edges at `v`, and `φ` maps them onto the sides
`s(a, b)`, `s(a, c)`, `s(b, c)` of a triangle of `H`, then every edge of `G` is a spoke at `v` or
a chord joining two of the outer endpoints. -/
theorem Iso.eq_spoke_or_chord_of_triangle_image (φ : G.lineGraph ≃g H.lineGraph)
    (hG : G.Preconnected)
    {v : V} {e₀ e₁ e₂ : G.edgeSet}
    (he₀ : e₀ ∈ G.incidenceSetEdges v) (he₁ : e₁ ∈ G.incidenceSetEdges v)
    (he₂ : e₂ ∈ G.incidenceSetEdges v)
    (hcover : ∀ e ∈ G.incidenceSetEdges v, e = e₀ ∨ e = e₁ ∨ e = e₂)
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c)) (f : G.edgeSet) :
    f = e₀ ∨ f = e₁ ∨ f = e₂ ∨
    (f : Sym2 V) = s(Sym2.Mem.other (mem_incidenceSetEdges.1 he₀),
        Sym2.Mem.other (mem_incidenceSetEdges.1 he₁)) ∨
    (f : Sym2 V) = s(Sym2.Mem.other (mem_incidenceSetEdges.1 he₀),
        Sym2.Mem.other (mem_incidenceSetEdges.1 he₂)) ∨
    (f : Sym2 V) = s(Sym2.Mem.other (mem_incidenceSetEdges.1 he₁),
        Sym2.Mem.other (mem_incidenceSetEdges.1 he₂)) := by
  let A₀ := Sym2.Mem.other (mem_incidenceSetEdges.1 he₀)
  let A₁ := Sym2.Mem.other (mem_incidenceSetEdges.1 he₁)
  let A₂ := Sym2.Mem.other (mem_incidenceSetEdges.1 he₂)
  let P : G.edgeSet → Prop := fun f => f = e₀ ∨ f = e₁ ∨ f = e₂ ∨
    (f : Sym2 V) = s(A₀, A₁) ∨ (f : Sym2 V) = s(A₀, A₂) ∨ (f : Sym2 V) = s(A₁, A₂)
  have hstar : ∀ e ∈ G.incidenceSetEdges v, P e := fun e he =>
    (hcover e he).elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))
  have hchord : ∀ f : G.edgeSet, f ∉ G.incidenceSetEdges v → ∀ e ∈ G.incidenceSetEdges v,
      G.lineGraph.Adj f e → P f := fun f hf e he hfe =>
    (chord_of_adj_star φ he₀ he₁ he₂ hcover hab hac hbc hφ₀ hφ₁ hφ₂ hf he hfe).elim
      (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)
      (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)
        (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr))
  have hmeet : ∀ {f e eₐ e_b : G.edgeSet} (_ : f ∉ G.incidenceSetEdges v)
      (hfa : eₐ ∈ G.incidenceSetEdges v) (hfb : e_b ∈ G.incidenceSetEdges v),
      (e : Sym2 V) = s(Sym2.Mem.other (mem_incidenceSetEdges.1 hfa),
        Sym2.Mem.other (mem_incidenceSetEdges.1 hfb)) →
      G.lineGraph.Adj f e → P f := by
    intro f e eₐ e_b hfs hfa hfb he hfe
    obtain ⟨-, y, hyf, hye⟩ := lineGraph_adj_iff_exists.1 hfe
    rw [he, Sym2.mem_iff] at hye
    rcases hye with rfl | rfl
    · exact hchord f hfs eₐ hfa (lineGraph_adj_iff_exists.2
        ⟨fun h => hfs (h ▸ hfa), _, hyf,
          Sym2.other_mem (mem_incidenceSetEdges.1 hfa)⟩)
    · exact hchord f hfs e_b hfb (lineGraph_adj_iff_exists.2
        ⟨fun h => hfs (h ▸ hfb), _, hyf,
          Sym2.other_mem (mem_incidenceSetEdges.1 hfb)⟩)
  have hclosed : ∀ e f : G.edgeSet, P e → G.lineGraph.Adj f e → P f := by
    intro e f he hfe
    by_cases hfs : f ∈ G.incidenceSetEdges v
    · exact hstar f hfs
    rcases he with he | he | he | he | he | he
    · exact hchord f hfs e₀ he₀ (he ▸ hfe)
    · exact hchord f hfs e₁ he₁ (he ▸ hfe)
    · exact hchord f hfs e₂ he₂ (he ▸ hfe)
    · exact hmeet hfs he₀ he₁ he hfe
    · exact hmeet hfs he₀ he₂ he hfe
    · exact hmeet hfs he₁ he₂ he hfe
  exact hG.forall_of_closed hstar hclosed f

/-- If `G` is preconnected, `e₀, e₁, e₂` are all edges at `v`, and `φ` maps them onto the sides
`s(a, b)`, `s(a, c)`, `s(b, c)` of a triangle of `H`, then the outer endpoints `A₀, A₁, A₂` of
`e₀, e₁, e₂` are pairwise distinct and distinct from `v`, every edge of `G` is a spoke at `v` or
a chord between `A₀, A₁, A₂`, every vertex of `G` is `v`, `A₀`, `A₁` or `A₂`, and
`![v, A₀, A₁, A₂]` is a bijection `Fin 4 → V`. -/
theorem Iso.exists_endpoints_of_triangle_image (φ : G.lineGraph ≃g H.lineGraph)
    (hG : G.Preconnected) {v : V} {e₀ e₁ e₂ : G.edgeSet}
    (he₀ : e₀ ∈ G.incidenceSetEdges v) (he₁ : e₁ ∈ G.incidenceSetEdges v)
    (he₂ : e₂ ∈ G.incidenceSetEdges v)
    (hcover : ∀ e ∈ G.incidenceSetEdges v, e = e₀ ∨ e = e₁ ∨ e = e₂)
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c)) :
    ∃ A₀ A₁ A₂ : V,
      (e₀ : Sym2 V) = s(v, A₀) ∧ (e₁ : Sym2 V) = s(v, A₁) ∧ (e₂ : Sym2 V) = s(v, A₂) ∧
      v ≠ A₀ ∧ v ≠ A₁ ∧ v ≠ A₂ ∧ A₀ ≠ A₁ ∧ A₀ ≠ A₂ ∧ A₁ ≠ A₂ ∧
      (∀ e : G.edgeSet, e = e₀ ∨ e = e₁ ∨ e = e₂ ∨ (e : Sym2 V) = s(A₀, A₁) ∨
        (e : Sym2 V) = s(A₀, A₂) ∨ (e : Sym2 V) = s(A₁, A₂)) ∧
      (∀ x : V, x = v ∨ x = A₀ ∨ x = A₁ ∨ x = A₂) ∧
      Function.Bijective ![v, A₀, A₁, A₂] := by
  obtain ⟨d₀₁, d₀₂, d₁₂⟩ := φ.ne_of_triangle_image hab hac hbc hφ₀ hφ₁ hφ₂
  obtain ⟨A₀, A₁, A₂, hA₀eq, hA₁eq, hA₂eq, hA₀, hA₁, hA₂, hvA₀, hvA₁, hvA₂,
    hA₀₁, hA₀₂, hA₁₂⟩ := exists_endpoints_of_three_star he₀ he₁ he₂ d₀₁ d₀₂ d₁₂
  have hlocal := φ.eq_spoke_or_chord_of_triangle_image hG he₀ he₁ he₂ hcover
    hab hac hbc hφ₀ hφ₁ hφ₂
  simp only [← hA₀eq, ← hA₁eq, ← hA₂eq] at hlocal
  have hverts : ∀ x : V, x = v ∨ x = A₀ ∨ x = A₁ ∨ x = A₂ :=
    hG.mem_of_forall_edge_endpoints_mem ⟨e₀, e₀.property⟩
      (S := {x | x = v ∨ x = A₀ ∨ x = A₁ ∨ x = A₂}) fun e x hx => by
        rcases hlocal e with rfl | rfl | rfl | h | h | h
        · rw [hA₀, Sym2.mem_iff] at hx; grind
        · rw [hA₁, Sym2.mem_iff] at hx; grind
        · rw [hA₂, Sym2.mem_iff] at hx; grind
        · rw [h, Sym2.mem_iff] at hx; grind
        · rw [h, Sym2.mem_iff] at hx; grind
        · rw [h, Sym2.mem_iff] at hx; grind
  exact ⟨A₀, A₁, A₂, hA₀, hA₁, hA₂, hvA₀, hvA₁, hvA₂, hA₀₁, hA₀₂, hA₁₂, hlocal, hverts,
    bijective_vecCons_four hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂ hverts⟩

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
  obtain ⟨A₀, A₁, A₂, hA₀, hA₁, hA₂, hvA₀, hvA₁, hvA₂, hA₀₁, hA₀₂, hA₁₂, hlocal, hverts, -⟩ :=
    φ.exists_endpoints_of_triangle_image hG.preconnected he₀ he₁ he₂ hcover hab hac hbc hφ₀ hφ₁ hφ₂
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
    φ.exists_triangle_of_not_star hv
  by_cases hall : ∀ e : G.edgeSet, e = e₀ ∨ e = e₁ ∨ e = e₂
  · left
    obtain ⟨d₀₁, d₀₂, d₁₂⟩ := φ.ne_of_triangle_image hab hac hbc hφ₀ hφ₁ hφ₂
    refine ⟨nonempty_iso_completeBipartite_of_three_star hG he₀ he₁ he₂ d₀₁ d₀₂ d₁₂ hall,
      hH.preconnected.nonempty_iso_top_of_triangle hab hac hbc hφ₀ hφ₁ hφ₂ (fun f => ?_)⟩
    obtain ⟨e, rfl⟩ : ∃ e : G.edgeSet, φ e = f := ⟨φ.symm f, φ.apply_symm_apply f⟩
    exact (hall e).imp (congrArg φ) (fun h => h.imp (congrArg φ) (congrArg φ))
  · right
    push Not at hall
    exact nonempty_iso_of_three_star_and_chord hG hH φ he₀ he₁ he₂ hcover hab hac hbc hφ₀ hφ₁ hφ₂
      hall

/-- If `φ` and `φ.symm` are `Iso.StarPreserving` and `v` has degree at least 2, then the image of
`incidenceSetEdges G v` equals `incidenceSetEdges H w` for some `w`. -/
private theorem exists_image_incidenceSetEdges_eq_of_nontrivial
    (φ : G.lineGraph ≃g H.lineGraph) (hφ : φ.StarPreserving) (hφs : φ.symm.StarPreserving)
    {v : V} (hv : (G.incidenceSetEdges v).Nontrivial) :
    ∃ w : W, (⇑φ) '' (G.incidenceSetEdges v) = H.incidenceSetEdges w := by
  obtain ⟨w, hw⟩ := φ.starPreserving_iff.1 hφ v
  obtain ⟨u, hu⟩ := φ.symm.starPreserving_iff.1 hφs w
  have hsub : G.incidenceSetEdges v ⊆ G.incidenceSetEdges u := fun e he => by
    have hmem : φ.symm (φ e) ∈ G.incidenceSetEdges u := hu (φ e) (hw e he)
    rwa [RelIso.symm_apply_apply] at hmem
  obtain rfl := eq_of_nontrivial_of_incidenceSetEdges_subset hv hsub
  refine ⟨w, Set.ext fun f => ⟨?_, fun hf => ⟨φ.symm f, hu f hf, φ.apply_symm_apply f⟩⟩⟩
  rintro ⟨e, he, rfl⟩
  exact hw e he

/-- If `φ` and `φ.symm` are `Iso.StarPreserving`, `G` is preconnected with two distinct edges, and
`G.incidenceSetEdges v` is not nontrivial, then `φ '' G.incidenceSetEdges v = H.incidenceSetEdges w`
for some `w`. -/
private theorem exists_image_incidenceSetEdges_eq_of_not_nontrivial (hG : G.Preconnected)
    (φ : G.lineGraph ≃g H.lineGraph) (hφ : φ.StarPreserving) (hφs : φ.symm.StarPreserving)
    (hE : G.edgeSet.Nontrivial) {v : V} (hv : ¬(G.incidenceSetEdges v).Nontrivial) :
    ∃ w : W, (⇑φ) '' (G.incidenceSetEdges v) = H.incidenceSetEdges w := by
  classical
  have := hE.coe_sort
  obtain ⟨e₀, f₀, hef₀⟩ := exists_pair_ne G.edgeSet
  obtain ⟨e, he⟩ := hG.incidenceSetEdges_nonempty ⟨e₀, e₀.property⟩ v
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
    have hall : ∀ f : G.edgeSet, f = e :=
      hG.forall_eq_of_incidenceSetEdges_endpoints hu hsingle hsingle_u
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
  obtain ⟨u₁, hu₁⟩ := φ.symm.starPreserving_iff.1 hφs w₁
  have he_u₁ : e ∈ G.incidenceSetEdges u₁ := by
    have hmem := hu₁ (φ e) hφe_w₁; rwa [RelIso.symm_apply_apply] at hmem
  rcases Sym2.mem_iff.1 (hu ▸ mem_incidenceSetEdges.1 he_u₁) with rfl | rfl
  · exact ⟨e, he, by rw [← hsingle _ (hu₁ f hf)]; exact φ.apply_symm_apply f⟩
  · by_cases hfn : (H.incidenceSetEdges w₁).Nontrivial
    · exfalso
      have hsubH : H.incidenceSetEdges w₁ ⊆ H.incidenceSetEdges wu := fun g hg =>
        hwu ▸ ⟨φ.symm g, hu₁ g hg, φ.apply_symm_apply g⟩
      exact hw₁ne (eq_of_nontrivial_of_incidenceSetEdges_subset hfn hsubH)
    · exact ⟨e, he, ((Set.not_nontrivial_iff.1 hfn) hf hφe_w₁).symm⟩

/-- If `φ` and `φ.symm` are `Iso.StarPreserving` and `G` is preconnected with two distinct edges,
every vertex of `G` has a unique corresponding vertex of `H` whose incidence-edge set is the image
under `φ`. -/
theorem Iso.existsUnique_image_incidenceSetEdges_eq (φ : G.lineGraph ≃g H.lineGraph)
    (hG : G.Preconnected) (hH : H.Preconnected) (hφ : φ.StarPreserving)
    (hφs : φ.symm.StarPreserving) (hE : G.edgeSet.Nontrivial) (v : V) :
    ∃! w : W, (⇑φ) '' (G.incidenceSetEdges v) = H.incidenceSetEdges w := by
  have hEH : H.edgeSet.Nontrivial :=
    Set.nontrivial_coe_sort.1 (φ.toEquiv.nontrivial_congr.1 (Set.nontrivial_coe_sort.2 hE))
  have hex : ∃ w : W, (⇑φ) '' (G.incidenceSetEdges v) = H.incidenceSetEdges w := by
    by_cases hv : (G.incidenceSetEdges v).Nontrivial
    · exact exists_image_incidenceSetEdges_eq_of_nontrivial φ hφ hφs hv
    · exact exists_image_incidenceSetEdges_eq_of_not_nontrivial hG φ hφ hφs hE hv
  obtain ⟨w, hw⟩ := hex
  exact ⟨w, hw, fun w' hw' => hH.eq_of_incidenceSetEdges_eq hEH (hw'.symm.trans hw)⟩

/-- Helper for `Iso.ofStarPreserving`: if
`φ '' incidenceSetEdges G x = incidenceSetEdges H (ψ x)`
and `ψ x ∈ eH`, then `x ∈ φ.symm eH`. -/
private theorem mem_symm_of_image_incidenceSetEdges_eq (φ : G.lineGraph ≃g H.lineGraph)
    {x : V} {w : W} (hψ : (⇑φ) '' (G.incidenceSetEdges x) = H.incidenceSetEdges w)
    {eH : H.edgeSet} (hw : w ∈ (eH : Sym2 W)) : x ∈ ((φ.symm eH : G.edgeSet) : Sym2 V) := by
  have h1 : eH ∈ (⇑φ) '' G.incidenceSetEdges x := hψ.symm ▸ mem_incidenceSetEdges.2 hw
  obtain ⟨e, he, rfl⟩ := h1
  rw [RelIso.symm_apply_apply]
  exact mem_incidenceSetEdges.1 he

/-- The graph isomorphism `G ≃g H` induced by a star-preserving line-graph isomorphism `φ` whose
inverse is also star-preserving, when `G` and `H` are preconnected and `G` has two distinct
edges. -/
noncomputable def Iso.ofStarPreserving (hG : G.Preconnected) (hH : H.Preconnected)
    (φ : G.lineGraph ≃g H.lineGraph) (hφ : φ.StarPreserving) (hφs : φ.symm.StarPreserving)
    (hE : G.edgeSet.Nontrivial) : G ≃g H :=
  have hEH : H.edgeSet.Nontrivial :=
    Set.nontrivial_coe_sort.1 (φ.toEquiv.nontrivial_congr.1 (Set.nontrivial_coe_sort.2 hE))
  let ψ : V → W := fun v =>
    (Iso.existsUnique_image_incidenceSetEdges_eq φ hG hH hφ hφs hE v).exists.choose
  let hψ : ∀ v, (⇑φ) '' G.incidenceSetEdges v = H.incidenceSetEdges (ψ v) := fun v =>
    (Iso.existsUnique_image_incidenceSetEdges_eq φ hG hH hφ hφs hE v).exists.choose_spec
  let χ : W → V := fun w =>
    (Iso.existsUnique_image_incidenceSetEdges_eq φ.symm hH hG hφs hφ hEH w).exists.choose
  let hχ : ∀ w, (⇑φ.symm) '' H.incidenceSetEdges w = G.incidenceSetEdges (χ w) := fun w =>
    (Iso.existsUnique_image_incidenceSetEdges_eq φ.symm hH hG hφs hφ hEH w).exists.choose_spec
  { toEquiv :=
      { toFun := ψ
        invFun := χ
        left_inv := fun v => hG.eq_of_incidenceSetEdges_eq hE <| by
          rw [← hχ (ψ v), ← hψ v, Set.image_image]; simp [RelIso.symm_apply_apply]
        right_inv := fun w => hH.eq_of_incidenceSetEdges_eq hEH <| by
          rw [← hψ (χ w), ← hχ w, Set.image_image]; simp [RelIso.apply_symm_apply] }
    map_rel_iff' := fun {x y} => ⟨fun hxy => by
      have hne : x ≠ y := fun h => hxy.ne (congrArg ψ h)
      let eH : H.edgeSet := ⟨s(ψ x, ψ y), (mem_edgeSet H).2 hxy⟩
      have hx := mem_symm_of_image_incidenceSetEdges_eq φ (hψ x) (eH := eH) (Sym2.mem_mk_left _ _)
      have hy := mem_symm_of_image_incidenceSetEdges_eq φ (hψ y) (eH := eH) (Sym2.mem_mk_right _ _)
      rw [← mem_edgeSet, ← (Sym2.mem_and_mem_iff hne).1 ⟨hx, hy⟩]
      exact (φ.symm eH).property,
      fun hxy => by
      have hne' : ψ x ≠ ψ y := fun h => hxy.ne <| hG.eq_of_incidenceSetEdges_eq hE <|
        Set.image_injective.2 φ.injective <|
          (hψ x).trans ((congrArg H.incidenceSetEdges h).trans (hψ y).symm)
      let eG : G.edgeSet := ⟨s(x, y), (mem_edgeSet G).2 hxy⟩
      have hx : ψ x ∈ ((φ eG : H.edgeSet) : Sym2 W) :=
        mem_incidenceSetEdges.1 (hψ x ▸ ⟨eG, mem_incidenceSetEdges.2 (Sym2.mem_mk_left _ _), rfl⟩)
      have hy : ψ y ∈ ((φ eG : H.edgeSet) : Sym2 W) :=
        mem_incidenceSetEdges.1 (hψ y ▸ ⟨eG, mem_incidenceSetEdges.2 (Sym2.mem_mk_right _ _), rfl⟩)
      simp only [Equiv.coe_fn_mk]
      rw [← mem_edgeSet, ← (Sym2.mem_and_mem_iff hne').1 ⟨hx, hy⟩]
      exact (φ eG).property⟩ }

/-- `Iso.ofStarPreserving` sends each vertex `v` to the centre of `φ '' G.incidenceSetEdges v`. -/
@[simp]
theorem Iso.incidenceSetEdges_ofStarPreserving (hG : G.Preconnected) (hH : H.Preconnected)
    (φ : G.lineGraph ≃g H.lineGraph) (hφ : φ.StarPreserving) (hφs : φ.symm.StarPreserving)
    (hE : G.edgeSet.Nontrivial) (v : V) :
    H.incidenceSetEdges (Iso.ofStarPreserving hG hH φ hφ hφs hE v) =
      (⇑φ) '' G.incidenceSetEdges v :=
  (Iso.existsUnique_image_incidenceSetEdges_eq φ hG hH hφ hφs hE v).exists.choose_spec.symm

/-- `Iso.ofStarPreserving` induces `φ` on edges: it maps the endpoints of each edge `e` of `G` to
the endpoints of `φ e`. -/
@[simp]
theorem Iso.sym2Map_ofStarPreserving (hG : G.Preconnected) (hH : H.Preconnected)
    (φ : G.lineGraph ≃g H.lineGraph) (hφ : φ.StarPreserving) (hφs : φ.symm.StarPreserving)
    (hE : G.edgeSet.Nontrivial) (e : G.edgeSet) :
    Sym2.map (Iso.ofStarPreserving hG hH φ hφ hφs hE) (e : Sym2 V) = (φ e : Sym2 W) := by
  set ψ := Iso.ofStarPreserving hG hH φ hφ hφs hE
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ x y =>
  have hmem : ∀ z ∈ s(x, y), ψ z ∈ ((φ ⟨s(x, y), he⟩ : H.edgeSet) : Sym2 W) := fun z hz => by
    have : φ ⟨s(x, y), he⟩ ∈ H.incidenceSetEdges (ψ z) := by
      rw [Iso.incidenceSetEdges_ofStarPreserving]
      exact ⟨_, mem_incidenceSetEdges.2 hz, rfl⟩
    exact mem_incidenceSetEdges.1 this
  have hxy : H.Adj (ψ x) (ψ y) := ψ.map_adj_iff.2 ((mem_edgeSet G).1 he)
  rw [Sym2.map_mk]
  exact ((Sym2.mem_and_mem_iff hxy.ne).1
    ⟨hmem x (Sym2.mem_mk_left _ _), hmem y (Sym2.mem_mk_right _ _)⟩).symm

/-- The line-graph isomorphism induced by `Iso.ofStarPreserving` is `φ`. -/
@[simp]
theorem Iso.lineGraph_ofStarPreserving (hG : G.Preconnected) (hH : H.Preconnected)
    (φ : G.lineGraph ≃g H.lineGraph) (hφ : φ.StarPreserving) (hφs : φ.symm.StarPreserving)
    (hE : G.edgeSet.Nontrivial) : (Iso.ofStarPreserving hG hH φ hφ hφs hE).lineGraph = φ :=
  RelIso.ext fun e => Subtype.ext (by simp [Iso.coe_lineGraph_apply])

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
  · have hHempty : H.edgeSet = ∅ :=
      Set.isEmpty_coe_sort.1 (φ.toEquiv.isEmpty_congr.1 (Set.isEmpty_coe_sort.2 hempty))
    exact nonempty_iso_of_edgeSet_eq_empty hG hH hempty hHempty
  · have hGne : G.edgeSet.Nonempty := Set.ne_empty_iff_nonempty.1 hempty
    by_cases hdist : G.edgeSet.Nontrivial
    · by_cases hstar : φ.StarPreserving
      · by_cases hstars : φ.symm.StarPreserving
        · exact ⟨Iso.ofStarPreserving hG.preconnected hH.preconnected φ hstar hstars hdist⟩
        · simp only [Iso.starPreserving_iff, not_forall, not_exists, exists_prop] at hstars
          obtain ⟨w, hw⟩ := hstars
          rcases iso_or_triangle_of_not_star hH hG φ.symm hw with h | h
          · exact absurd ⟨h.2, h.1⟩ hexc.1
          · obtain ⟨e⟩ := h; exact ⟨e.symm⟩
      · simp only [Iso.starPreserving_iff, not_forall, not_exists, exists_prop] at hstar
        obtain ⟨v, hv⟩ := hstar
        rcases iso_or_triangle_of_not_star hG hH φ hv with h | h
        · exact absurd ⟨h.2, h.1⟩ hexc.2
        · exact h
    · have hGsub : G.edgeSet.Subsingleton := Set.not_nontrivial_iff.1 hdist
      obtain ⟨e₀, he₀⟩ := hGne
      have hHne : H.edgeSet.Nonempty := ⟨(φ ⟨e₀, he₀⟩ : Sym2 W), (φ ⟨e₀, he₀⟩).property⟩
      have hHsub : H.edgeSet.Subsingleton :=
        (Set.subsingleton_coe _).1
          (φ.toEquiv.subsingleton_congr.1 ((Set.subsingleton_coe _).2 hGsub))
      obtain ⟨eG⟩ :=
        nonempty_iso_top_fin_two_of_edgeSet_subsingleton hG.preconnected ⟨e₀, he₀⟩ hGsub
      obtain ⟨eH⟩ := nonempty_iso_top_fin_two_of_edgeSet_subsingleton hH.preconnected hHne hHsub
      exact ⟨eG.trans eH.symm⟩

end Iso

end SimpleGraph
