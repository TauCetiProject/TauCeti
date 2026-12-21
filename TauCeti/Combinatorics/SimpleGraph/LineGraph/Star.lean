/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Data.Sym.Sym2

/-!
# Incidence-set stars in line graphs

This file collects lemmas about the set of edges incident to a vertex
(`SimpleGraph.incidenceSetEdges`), viewed as a clique in the line graph, and the star-preservation
predicate for line-graph isomorphisms. It is a stepping stone to Whitney's line
graph isomorphism theorem in `TauCeti.Combinatorics.SimpleGraph.LineGraph.Whitney`.

## Main definitions

* `SimpleGraph.incidenceSetEdges`: the set of edges incident to a vertex, viewed as vertices of the
  line graph.
* `SimpleGraph.Iso.StarPreserving`: predicate stating that a line-graph isomorphism maps every
  `incidenceSetEdges G v` into some `incidenceSetEdges H w`.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The set of edges of `G` incident to `v`, viewed as vertices of `G.lineGraph`. -/
def incidenceSetEdges (G : SimpleGraph V) (v : V) : Set G.edgeSet := {e | v ∈ (e : Sym2 V)}

/-- Membership in `incidenceSetEdges`. -/
@[simp]
theorem mem_incidenceSetEdges {v : V} {e : G.edgeSet} :
    e ∈ G.incidenceSetEdges v ↔ v ∈ (e : Sym2 V) := Iff.rfl

/-- `incidenceSetEdges` is the preimage of `incidenceSet` along `Subtype.val`. -/
theorem incidenceSetEdges_eq_preimage (v : V) :
    G.incidenceSetEdges v = Subtype.val ⁻¹' G.incidenceSet v := by
  ext ⟨e, he⟩
  simp [incidenceSetEdges, incidenceSet]

/-- The image of `incidenceSetEdges` under `Subtype.val` is `incidenceSet`. -/
@[simp]
theorem image_val_incidenceSetEdges (v : V) :
    Subtype.val '' G.incidenceSetEdges v = G.incidenceSet v := by
  ext e
  exact ⟨fun ⟨⟨_, he⟩, hv, h⟩ => h ▸ ⟨he, hv⟩, fun ⟨he, hv⟩ => ⟨⟨e, he⟩, hv, rfl⟩⟩

/-- Two distinct edges incident to a common vertex are adjacent in the line graph. -/
theorem lineGraph_adj_of_mem_incidenceSetEdges {v : V} {e f : G.edgeSet}
    (he : e ∈ G.incidenceSetEdges v) (hf : f ∈ G.incidenceSetEdges v) (hne : e ≠ f) :
    G.lineGraph.Adj e f :=
  lineGraph_adj_iff_exists.2 ⟨hne, v, mem_incidenceSetEdges.1 he, mem_incidenceSetEdges.1 hf⟩

/-- Two edges incident to a common vertex are either equal or adjacent in the line graph. -/
theorem eq_or_lineGraph_adj_of_mem_incidenceSetEdges {v : V} {e f : G.edgeSet}
    (he : e ∈ G.incidenceSetEdges v) (hf : f ∈ G.incidenceSetEdges v) :
    f = e ∨ G.lineGraph.Adj f e := by
  by_cases h : f = e
  · exact Or.inl h
  · exact Or.inr (lineGraph_adj_of_mem_incidenceSetEdges hf he h)

/-- Distinct edges through a common vertex `v` have distinct other endpoints. -/
theorem other_ne_other_of_ne {v : V} {e f : G.edgeSet} (he : v ∈ (e : Sym2 V))
    (hf : v ∈ (f : Sym2 V)) (h : e ≠ f) : Sym2.Mem.other he ≠ Sym2.Mem.other hf :=
  mt (fun h' => Subtype.ext ((Sym2.other_eq_other_iff he hf).1 h')) h

/-- An edge `f` not containing `v` that is line-adjacent to an edge `g` containing `v` must
contain the other endpoint of `g`. -/
theorem other_mem_of_notMem_of_lineGraph_adj {v : V} {f g : G.edgeSet} (hvf : v ∉ (f : Sym2 V))
    (hadj : G.lineGraph.Adj f g) (hg : v ∈ (g : Sym2 V)) :
    Sym2.Mem.other hg ∈ (f : Sym2 V) := by
  obtain ⟨-, x, hxf, hxg⟩ := lineGraph_adj_iff_exists.1 hadj
  have hxg' : x ∈ s(v, Sym2.Mem.other hg) := by rwa [Sym2.other_spec hg]
  rcases Sym2.mem_iff.1 hxg' with rfl | rfl
  · exact absurd hxf hvf
  · exact hxf

/-- Three pairwise adjacent edges of `G` either have a common endpoint, or are the three edges of
a triangle. -/
theorem exists_common_or_triangle_of_pairwise_adj {e₀ e₁ e₂ : G.edgeSet}
    (h₀₁ : G.lineGraph.Adj e₀ e₁) (h₀₂ : G.lineGraph.Adj e₀ e₂)
    (h₁₂ : G.lineGraph.Adj e₁ e₂) :
    (∃ v, v ∈ (e₀ : Sym2 V) ∧ v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) ∨
    (∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (e₀ : Sym2 V) = s(a, b) ∧
      (e₁ : Sym2 V) = s(a, c) ∧ (e₂ : Sym2 V) = s(b, c)) := by
  obtain ⟨hne₀₁, a, ha₀, ha₁⟩ := lineGraph_adj_iff_exists.1 h₀₁
  by_cases ha₂ : a ∈ (e₂ : Sym2 V)
  · exact Or.inl ⟨a, ha₀, ha₁, ha₂⟩
  right
  obtain ⟨-, b, hb₀, hb₂⟩ := lineGraph_adj_iff_exists.1 h₀₂
  obtain ⟨-, c, hc₁, hc₂⟩ := lineGraph_adj_iff_exists.1 h₁₂
  have hab : a ≠ b := fun h => ha₂ (h ▸ hb₂)
  have hac : a ≠ c := fun h => ha₂ (h ▸ hc₂)
  have he₀ : (e₀ : Sym2 V) = s(a, b) := (Sym2.mem_and_mem_iff hab).1 ⟨ha₀, hb₀⟩
  have he₁ : (e₁ : Sym2 V) = s(a, c) := (Sym2.mem_and_mem_iff hac).1 ⟨ha₁, hc₁⟩
  have hbc : b ≠ c := by
    rintro rfl
    exact hne₀₁ (Subtype.ext (he₀.trans he₁.symm))
  exact ⟨a, b, c, hab, hac, hbc, he₀, he₁, (Sym2.mem_and_mem_iff hbc).1 ⟨hb₂, hc₂⟩⟩

/-- An edge meeting all three edges of a triangle is one of them. -/
private theorem eq_of_meets_triangle {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {f₀ f₁ f₂ e : G.edgeSet} (h₀ : (f₀ : Sym2 V) = s(a, b)) (h₁ : (f₁ : Sym2 V) = s(a, c))
    (h₂ : (f₂ : Sym2 V) = s(b, c))
    (m₀ : ∃ x, x ∈ (e : Sym2 V) ∧ x ∈ (f₀ : Sym2 V))
    (m₁ : ∃ x, x ∈ (e : Sym2 V) ∧ x ∈ (f₁ : Sym2 V))
    (m₂ : ∃ x, x ∈ (e : Sym2 V) ∧ x ∈ (f₂ : Sym2 V)) :
    e = f₀ ∨ e = f₁ ∨ e = f₂ := by
  obtain ⟨x, hxe, hxf₀⟩ := m₀
  obtain ⟨y, hye, hyf₁⟩ := m₁
  obtain ⟨z, hze, hzf₂⟩ := m₂
  rw [h₀, Sym2.mem_iff] at hxf₀
  rw [h₁, Sym2.mem_iff] at hyf₁
  rw [h₂, Sym2.mem_iff] at hzf₂
  by_cases ha : a ∈ (e : Sym2 V)
  · rcases hzf₂ with rfl | rfl
    · exact Or.inl (Subtype.ext (((Sym2.mem_and_mem_iff hab).1 ⟨ha, hze⟩).trans h₀.symm))
    · exact Or.inr (Or.inl (Subtype.ext (((Sym2.mem_and_mem_iff hac).1 ⟨ha, hze⟩).trans h₁.symm)))
  · have hb : b ∈ (e : Sym2 V) := hxf₀.elim (fun h => absurd (h ▸ hxe) ha) (fun h => h ▸ hxe)
    have hc : c ∈ (e : Sym2 V) := hyf₁.elim (fun h => absurd (h ▸ hye) ha) (fun h => h ▸ hye)
    exact Or.inr (Or.inr (Subtype.ext (((Sym2.mem_and_mem_iff hbc).1 ⟨hb, hc⟩).trans h₂.symm)))

/-- If three distinct edges lie in `incidenceSetEdges G v`, any edge adjacent in the line graph to
all of them (or equal to one of them) lies in `incidenceSetEdges G v`. -/
private theorem mem_incidenceSetEdges_of_adj_three {v : V} {e₀ e₁ e₂ : G.edgeSet}
    (he₀ : e₀ ∈ G.incidenceSetEdges v) (he₁ : e₁ ∈ G.incidenceSetEdges v)
    (he₂ : e₂ ∈ G.incidenceSetEdges v) (h₀₁ : e₀ ≠ e₁) (h₀₂ : e₀ ≠ e₂) (h₁₂ : e₁ ≠ e₂)
    {f : G.edgeSet} (hf₀ : f = e₀ ∨ G.lineGraph.Adj f e₀) (hf₁ : f = e₁ ∨ G.lineGraph.Adj f e₁)
    (hf₂ : f = e₂ ∨ G.lineGraph.Adj f e₂) : f ∈ G.incidenceSetEdges v := by
  by_contra hvf
  have hvf' : v ∉ (f : Sym2 V) := mt mem_incidenceSetEdges.2 hvf
  have key : ∀ {e : G.edgeSet} (he : e ∈ G.incidenceSetEdges v),
      f = e ∨ G.lineGraph.Adj f e → Sym2.Mem.other (mem_incidenceSetEdges.1 he) ∈ (f : Sym2 V) :=
    fun he hfe => hfe.elim (fun h => absurd (h ▸ he) hvf)
      (fun hadj => other_mem_of_notMem_of_lineGraph_adj hvf' hadj (mem_incidenceSetEdges.1 he))
  have k₀ := key he₀ hf₀
  have k₁ := key he₁ hf₁
  have k₂ := key he₂ hf₂
  have hne₀₁ : Sym2.Mem.other (mem_incidenceSetEdges.1 he₀) ≠
      Sym2.Mem.other (mem_incidenceSetEdges.1 he₁) :=
    other_ne_other_of_ne (mem_incidenceSetEdges.1 he₀) (mem_incidenceSetEdges.1 he₁) h₀₁
  have hf : (f : Sym2 V) =
      s(Sym2.Mem.other (mem_incidenceSetEdges.1 he₀),
        Sym2.Mem.other (mem_incidenceSetEdges.1 he₁)) :=
    (Sym2.mem_and_mem_iff hne₀₁).1 ⟨k₀, k₁⟩
  rcases Sym2.mem_iff.1 (hf ▸ k₂) with h | h
  · exact other_ne_other_of_ne (mem_incidenceSetEdges.1 he₂) (mem_incidenceSetEdges.1 he₀)
      h₀₂.symm h
  · exact other_ne_other_of_ne (mem_incidenceSetEdges.1 he₂) (mem_incidenceSetEdges.1 he₁)
      h₁₂.symm h

/-- Four pairwise adjacent edges have a common endpoint. -/
theorem exists_common_of_pairwise_adj_four {e₀ e₁ e₂ e₃ : G.edgeSet}
    (h₀₁ : G.lineGraph.Adj e₀ e₁) (h₀₂ : G.lineGraph.Adj e₀ e₂) (h₁₂ : G.lineGraph.Adj e₁ e₂)
    (h₀₃ : G.lineGraph.Adj e₀ e₃) (h₁₃ : G.lineGraph.Adj e₁ e₃) (h₂₃ : G.lineGraph.Adj e₂ e₃) :
    ∃ v, v ∈ (e₀ : Sym2 V) ∧ v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) ∧ v ∈ (e₃ : Sym2 V) := by
  rcases exists_common_or_triangle_of_pairwise_adj h₀₁ h₀₂ h₁₂ with
    ⟨v, hv₀, hv₁, hv₂⟩ | ⟨a, b, c, hab, hac, hbc, h₀, h₁, h₂⟩
  · by_cases hv₃ : v ∈ (e₃ : Sym2 V)
    · exact ⟨v, hv₀, hv₁, hv₂, hv₃⟩
    exact absurd (mem_incidenceSetEdges_of_adj_three hv₀ hv₁ hv₂ h₀₁.ne h₀₂.ne h₁₂.ne
      (Or.inr h₀₃.symm) (Or.inr h₁₃.symm) (Or.inr h₂₃.symm)) hv₃
  · exfalso
    obtain ⟨-, m₀⟩ := lineGraph_adj_iff_exists.1 h₀₃.symm
    obtain ⟨-, m₁⟩ := lineGraph_adj_iff_exists.1 h₁₃.symm
    obtain ⟨-, m₂⟩ := lineGraph_adj_iff_exists.1 h₂₃.symm
    rcases eq_of_meets_triangle hab hac hbc h₀ h₁ h₂ m₀ m₁ m₂ with h | h | h
    · exact h₀₃.ne h.symm
    · exact h₁₃.ne h.symm
    · exact h₂₃.ne h.symm

/-- In a preconnected graph with an edge, every vertex is incident to an edge. -/
theorem Preconnected.incidenceSetEdges_nonempty (hG : G.Preconnected) (hE : G.edgeSet.Nonempty)
    (v : V) : (G.incidenceSetEdges v).Nonempty :=
  hG.mem_of_forall_edge_endpoints_mem hE (S := {x | (G.incidenceSetEdges x).Nonempty})
    (fun e _ hx => ⟨e, hx⟩) v

/-- A set of edges that contains `incidenceSetEdges G v` and is closed under adjacency in the line
graph contains every edge incident to a vertex reachable from `v`. -/
private theorem forall_mem_of_closed_of_walk {P : G.edgeSet → Prop} {v : V}
    (hstar : ∀ e ∈ G.incidenceSetEdges v, P e)
    (hclosed : ∀ e f : G.edgeSet, P e → G.lineGraph.Adj f e → P f) :
    ∀ {x : V} (_ : G.Walk x v), ∀ (e : G.edgeSet), x ∈ (e : Sym2 V) → P e := by
  intro x p
  induction p with
  | nil => intro e he; exact hstar e (mem_incidenceSetEdges.2 he)
  | @cons x b c hxb _q ih =>
    intro e he
    let f : G.edgeSet := ⟨s(x, b), hxb⟩
    have hPf : P f := ih hstar f (Sym2.mem_mk_right x b)
    by_cases hef : e = f
    · exact hef ▸ hPf
    · exact hclosed f e hPf (lineGraph_adj_iff_exists.2 ⟨hef, x, he, Sym2.mem_mk_left x b⟩)

/-- In a preconnected graph, a set of edges containing `incidenceSetEdges G v` and closed under
line-graph adjacency contains every edge. -/
theorem Preconnected.forall_of_closed (hG : G.Preconnected) {P : G.edgeSet → Prop} {v : V}
    (hstar : ∀ e ∈ G.incidenceSetEdges v, P e)
    (hclosed : ∀ e f : G.edgeSet, P e → G.lineGraph.Adj f e → P f) : ∀ e, P e := by
  intro e
  have hx : (e : Sym2 V).out.1 ∈ (e : Sym2 V) := Sym2.out_fst_mem _
  obtain ⟨p⟩ := hG (e : Sym2 V).out.1 v
  exact forall_mem_of_closed_of_walk hstar hclosed p e hx

/-- If `incidenceSetEdges G a` has two distinct edges, it determines `a`: any vertex whose
incident edges contain it is `a`. -/
theorem eq_of_nontrivial_of_incidenceSetEdges_subset {a b : V}
    (ha : (G.incidenceSetEdges a).Nontrivial)
    (hsub : G.incidenceSetEdges a ⊆ G.incidenceSetEdges b) : a = b := by
  by_contra hab
  obtain ⟨e, he, f, hf, hef⟩ := ha
  have key : ∀ g ∈ G.incidenceSetEdges a, (g : Sym2 V) = s(a, b) := fun g hg =>
    (Sym2.mem_and_mem_iff hab).1 ⟨mem_incidenceSetEdges.1 hg, mem_incidenceSetEdges.1 (hsub hg)⟩
  exact hef (Subtype.ext ((key e he).trans (key f hf).symm))

/-- In a preconnected graph, if every edge incident to either endpoint of an edge `e = s(a, b)`
equals `e`, then `e` is the only edge of the graph. -/
theorem Preconnected.forall_eq_of_incidenceSetEdges_endpoints (hG : G.Preconnected)
    {a b : V} {e : G.edgeSet} (he : (e : Sym2 V) = s(a, b))
    (ha : ∀ f ∈ G.incidenceSetEdges a, f = e) (hb : ∀ f ∈ G.incidenceSetEdges b, f = e)
    (f : G.edgeSet) : f = e :=
  hG.forall_of_closed (v := a) ha (fun d d' hd hadj => by
    subst hd
    obtain ⟨-, x, hxd', hxe⟩ := lineGraph_adj_iff_exists.1 hadj
    rw [he, Sym2.mem_iff] at hxe
    exact hxe.elim (fun h => ha d' (h ▸ mem_incidenceSetEdges.2 hxd'))
      (fun h => hb d' (h ▸ mem_incidenceSetEdges.2 hxd'))) f

/-- In a preconnected graph with two distinct edges, equal incidence-edge sets have equal
centres. -/
theorem Preconnected.eq_of_incidenceSetEdges_eq (hG : G.Preconnected)
    (hE : G.edgeSet.Nontrivial) {a b : V}
    (hstar : G.incidenceSetEdges a = G.incidenceSetEdges b) : a = b := by
  by_contra hab
  have := hE.coe_sort
  obtain ⟨e₀, f₀, hef⟩ := exists_pair_ne G.edgeSet
  obtain ⟨g, hg⟩ := hG.incidenceSetEdges_nonempty ⟨e₀, e₀.property⟩ a
  have hgb : g ∈ G.incidenceSetEdges b := hstar ▸ hg
  have hg_eq : (g : Sym2 V) = s(a, b) :=
    (Sym2.mem_and_mem_iff hab).1 ⟨mem_incidenceSetEdges.1 hg, mem_incidenceSetEdges.1 hgb⟩
  have key : ∀ d ∈ G.incidenceSetEdges a, d = g := fun d hd =>
    Subtype.ext (((Sym2.mem_and_mem_iff hab).1
      ⟨mem_incidenceSetEdges.1 hd, mem_incidenceSetEdges.1 (hstar ▸ hd)⟩).trans hg_eq.symm)
  have hall : ∀ d : G.edgeSet, d = g :=
    hG.forall_eq_of_incidenceSetEdges_endpoints hg_eq key (fun d hd => key d (hstar.symm ▸ hd))
  exact hef ((hall e₀).trans (hall f₀).symm)

section Iso

variable {W : Type*} {H : SimpleGraph W}

/-- `φ` is star-preserving if it maps each `incidenceSetEdges G v` into some
`incidenceSetEdges H w`. -/
def Iso.StarPreserving (φ : G.lineGraph ≃g H.lineGraph) : Prop :=
  ∀ v : V, ∃ w : W, ∀ e ∈ G.incidenceSetEdges v, φ e ∈ H.incidenceSetEdges w

/-- Characterization of `Iso.StarPreserving`. -/
theorem Iso.starPreserving_iff (φ : G.lineGraph ≃g H.lineGraph) :
    φ.StarPreserving ↔
      ∀ v : V, ∃ w : W, ∀ e ∈ G.incidenceSetEdges v, φ e ∈ H.incidenceSetEdges w :=
  Iff.rfl

/-- Three edges whose underlying `Sym2` values are the sides `s(a, b)`, `s(a, c)`, `s(b, c)`
of a triangle on distinct vertices are pairwise distinct. -/
theorem ne_of_eq_triangle_sides {f₀ f₁ f₂ : H.edgeSet} {a b c : W}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h₀ : (f₀ : Sym2 W) = s(a, b))
    (h₁ : (f₁ : Sym2 W) = s(a, c)) (h₂ : (f₂ : Sym2 W) = s(b, c)) :
    f₀ ≠ f₁ ∧ f₀ ≠ f₂ ∧ f₁ ≠ f₂ :=
  ⟨fun h => hbc (Sym2.congr_right.1 (h₀.symm.trans ((congrArg Subtype.val h).trans h₁))),
    fun h => hac (Sym2.congr_right.1
      (Sym2.eq_swap.symm.trans (h₀.symm.trans ((congrArg Subtype.val h).trans h₂)))),
    fun h => hab (Sym2.congr_left.1 (h₁.symm.trans ((congrArg Subtype.val h).trans h₂)))⟩

/-- Preimages of the three sides of a triangle under a line-graph isomorphism are pairwise
distinct. -/
theorem Iso.ne_of_triangle_image (φ : G.lineGraph ≃g H.lineGraph) {e₀ e₁ e₂ : G.edgeSet} {a b c : W}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c)) :
    e₀ ≠ e₁ ∧ e₀ ≠ e₂ ∧ e₁ ≠ e₂ := by
  obtain ⟨d₀₁, d₀₂, d₁₂⟩ := ne_of_eq_triangle_sides hab hac hbc hφ₀ hφ₁ hφ₂
  exact ⟨fun h => d₀₁ (congrArg φ h), fun h => d₀₂ (congrArg φ h), fun h => d₁₂ (congrArg φ h)⟩

/-- An incidence-edge set with at most two edges is mapped into an incidence-edge set, provided the
target vertex type is nonempty. -/
private theorem exists_incidenceSetEdges_of_card_le_two [Nonempty W]
    (φ : G.lineGraph ≃g H.lineGraph) {v : V}
    (hsmall : ∀ e₀ e₁ e₂ : G.edgeSet, e₀ ∈ G.incidenceSetEdges v → e₁ ∈ G.incidenceSetEdges v →
      e₂ ∈ G.incidenceSetEdges v → e₀ = e₁ ∨ e₀ = e₂ ∨ e₁ = e₂) :
    ∃ w : W, ∀ e ∈ G.incidenceSetEdges v, φ e ∈ H.incidenceSetEdges w := by
  classical
  rcases Set.eq_empty_or_nonempty (G.incidenceSetEdges v) with h0 | ⟨e₀, he₀⟩
  · exact ⟨Classical.arbitrary W, fun e he => by simp [h0] at he⟩
  by_cases hsingle : ∀ e ∈ G.incidenceSetEdges v, e = e₀
  · refine ⟨((φ e₀ : H.edgeSet) : Sym2 W).out.1, fun e he => ?_⟩
    rw [hsingle e he, mem_incidenceSetEdges]
    exact Sym2.out_fst_mem _
  push Not at hsingle
  obtain ⟨e₁, he₁, hne₁₀⟩ := hsingle
  have hpair : ∀ e ∈ G.incidenceSetEdges v, e = e₀ ∨ e = e₁ := fun e he =>
    (hsmall e e₀ e₁ he he₀ he₁).elim Or.inl
      (fun h => h.elim Or.inr (fun h' => absurd h'.symm hne₁₀))
  have hadj : H.lineGraph.Adj (φ e₀) (φ e₁) :=
    φ.map_rel_iff.2 (lineGraph_adj_of_mem_incidenceSetEdges he₀ he₁ hne₁₀.symm)
  obtain ⟨-, w, hw₀, hw₁⟩ := lineGraph_adj_iff_exists.1 hadj
  exact ⟨w, fun e he => (hpair e he).elim (fun h => h ▸ mem_incidenceSetEdges.2 hw₀)
    (fun h => h ▸ mem_incidenceSetEdges.2 hw₁)⟩

/-- Distinct edges in an incidence-edge set map to adjacent vertices in the target line graph. -/
private theorem lineGraph_adj_apply_of_mem_incidenceSetEdges (φ : G.lineGraph ≃g H.lineGraph)
    {v : V} {e f : G.edgeSet} (he : e ∈ G.incidenceSetEdges v) (hf : f ∈ G.incidenceSetEdges v)
    (hne : e ≠ f) : H.lineGraph.Adj (φ e) (φ f) :=
  φ.map_rel_iff.2 (lineGraph_adj_of_mem_incidenceSetEdges he hf hne)

/-- Images of two edges in an incidence-edge set are either equal or adjacent in the target line
graph. -/
private theorem eq_or_lineGraph_adj_apply_of_mem_incidenceSetEdges (φ : G.lineGraph ≃g H.lineGraph)
    {v : V} {e f : G.edgeSet} (he : e ∈ G.incidenceSetEdges v) (hf : f ∈ G.incidenceSetEdges v) :
    φ f = φ e ∨ H.lineGraph.Adj (φ f) (φ e) :=
  (eq_or_lineGraph_adj_of_mem_incidenceSetEdges he hf).imp (congrArg φ) (φ.map_rel_iff.2)

/-- An incidence-edge set with at least four edges is mapped into an incidence-edge set. -/
private theorem exists_incidenceSetEdges_of_four (φ : G.lineGraph ≃g H.lineGraph) {v : V}
    {e₀ e₁ e₂ e₃ : G.edgeSet}
    (he₀ : e₀ ∈ G.incidenceSetEdges v) (he₁ : e₁ ∈ G.incidenceSetEdges v)
    (he₂ : e₂ ∈ G.incidenceSetEdges v) (he₃ : e₃ ∈ G.incidenceSetEdges v)
    (h₀₁ : e₀ ≠ e₁) (h₀₂ : e₀ ≠ e₂) (h₀₃ : e₀ ≠ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃)
    (h₂₃ : e₂ ≠ e₃) :
    ∃ w : W, ∀ e ∈ G.incidenceSetEdges v, φ e ∈ H.incidenceSetEdges w := by
  obtain ⟨w, hw₀, hw₁, hw₂, -⟩ := exists_common_of_pairwise_adj_four
    (lineGraph_adj_apply_of_mem_incidenceSetEdges φ he₀ he₁ h₀₁)
    (lineGraph_adj_apply_of_mem_incidenceSetEdges φ he₀ he₂ h₀₂)
    (lineGraph_adj_apply_of_mem_incidenceSetEdges φ he₁ he₂ h₁₂)
    (lineGraph_adj_apply_of_mem_incidenceSetEdges φ he₀ he₃ h₀₃)
    (lineGraph_adj_apply_of_mem_incidenceSetEdges φ he₁ he₃ h₁₃)
    (lineGraph_adj_apply_of_mem_incidenceSetEdges φ he₂ he₃ h₂₃)
  refine ⟨w, fun e he => mem_incidenceSetEdges_of_adj_three (v := w)
    (mem_incidenceSetEdges.2 hw₀) (mem_incidenceSetEdges.2 hw₁) (mem_incidenceSetEdges.2 hw₂)
    (fun h => h₀₁ (φ.injective h)) (fun h => h₀₂ (φ.injective h)) (fun h => h₁₂ (φ.injective h))
    (eq_or_lineGraph_adj_apply_of_mem_incidenceSetEdges φ he₀ he)
    (eq_or_lineGraph_adj_apply_of_mem_incidenceSetEdges φ he₁ he)
    (eq_or_lineGraph_adj_apply_of_mem_incidenceSetEdges φ he₂ he)⟩

/-- If `incidenceSetEdges G v` is not mapped into any `incidenceSetEdges H w`, then it consists
of exactly three edges whose images form a triangle of `H`. -/
theorem Iso.exists_triangle_of_not_star [Nonempty W] (φ : G.lineGraph ≃g H.lineGraph) {v : V}
    (hv : ∀ w : W, ∃ e ∈ G.incidenceSetEdges v, φ e ∉ H.incidenceSetEdges w) :
    ∃ e₀ e₁ e₂ : G.edgeSet, e₀ ∈ G.incidenceSetEdges v ∧ e₁ ∈ G.incidenceSetEdges v ∧
      e₂ ∈ G.incidenceSetEdges v ∧ (∀ e ∈ G.incidenceSetEdges v, e = e₀ ∨ e = e₁ ∨ e = e₂) ∧
      ∃ a b c : W, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b) ∧ ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c) ∧
        ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c) := by
  classical
  have hthree : ∃ e₀ e₁ e₂ : G.edgeSet, e₀ ∈ G.incidenceSetEdges v ∧ e₁ ∈ G.incidenceSetEdges v ∧
      e₂ ∈ G.incidenceSetEdges v ∧ e₀ ≠ e₁ ∧ e₀ ≠ e₂ ∧ e₁ ≠ e₂ := by
    by_contra h
    push Not at h
    obtain ⟨w, hw⟩ := exists_incidenceSetEdges_of_card_le_two φ (v := v)
      (fun e₀ e₁ e₂ h₀ h₁ h₂ => by
        by_contra hc; push Not at hc
        exact hc.2.2 (h e₀ e₁ e₂ h₀ h₁ h₂ hc.1 hc.2.1))
    obtain ⟨e, he, hnot⟩ := hv w
    exact hnot (hw e he)
  obtain ⟨e₀, e₁, e₂, he₀, he₁, he₂, h₀₁, h₀₂, h₁₂⟩ := hthree
  have hcover : ∀ e ∈ G.incidenceSetEdges v, e = e₀ ∨ e = e₁ ∨ e = e₂ := by
    intro e he
    by_contra hc; push Not at hc
    obtain ⟨w, hw⟩ := exists_incidenceSetEdges_of_four φ he₀ he₁ he₂ he h₀₁ h₀₂ (Ne.symm hc.1)
      h₁₂ (Ne.symm hc.2.1) (Ne.symm hc.2.2)
    obtain ⟨f, hf, hnot⟩ := hv w
    exact hnot (hw f hf)
  refine ⟨e₀, e₁, e₂, he₀, he₁, he₂, hcover, ?_⟩
  rcases exists_common_or_triangle_of_pairwise_adj
    (lineGraph_adj_apply_of_mem_incidenceSetEdges φ he₀ he₁ h₀₁)
    (lineGraph_adj_apply_of_mem_incidenceSetEdges φ he₀ he₂ h₀₂)
    (lineGraph_adj_apply_of_mem_incidenceSetEdges φ he₁ he₂ h₁₂) with ⟨w, hw₀, hw₁, hw₂⟩ | htri
  · exfalso
    obtain ⟨f, hf, hnot⟩ := hv w
    exact hnot (mem_incidenceSetEdges_of_adj_three (v := w)
      (mem_incidenceSetEdges.2 hw₀) (mem_incidenceSetEdges.2 hw₁) (mem_incidenceSetEdges.2 hw₂)
      (fun h => h₀₁ (φ.injective h)) (fun h => h₀₂ (φ.injective h)) (fun h => h₁₂ (φ.injective h))
      (eq_or_lineGraph_adj_apply_of_mem_incidenceSetEdges φ he₀ hf)
      (eq_or_lineGraph_adj_apply_of_mem_incidenceSetEdges φ he₁ hf)
      (eq_or_lineGraph_adj_apply_of_mem_incidenceSetEdges φ he₂ hf))
  · exact htri

end Iso

end SimpleGraph
