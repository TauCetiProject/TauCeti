/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Data.Sym.Sym2

/-!
# Incidence-set stars in line graphs

This file collects lemmas about the set of edges incident to a vertex
(`SimpleGraph.incidenceSetEdges`), viewed as a clique in the line graph, and their images under a
line-graph isomorphism when a 3-star maps onto a triangle. It is a stepping stone to Whitney's line
graph isomorphism theorem in `TauCeti.Combinatorics.SimpleGraph.LineGraph.Whitney`.

## Main definitions

* `SimpleGraph.incidenceSetEdges`: the set of edges incident to a vertex, viewed as vertices of the
  line graph.
* `SimpleGraph.StarPreserving`: a line-graph isomorphism mapping every `incidenceSetEdges G v` into
  some `incidenceSetEdges H w`.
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

/-- Membership in `incidenceSetEdges` matches membership of the underlying `Sym2` in
`SimpleGraph.incidenceSet`. -/
theorem mem_incidenceSetEdges_iff_mem_incidenceSet {v : V} {e : G.edgeSet} :
    e ∈ G.incidenceSetEdges v ↔ (e : Sym2 V) ∈ G.incidenceSet v := by
  simp [incidenceSet, e.property]

/-- The image of `incidenceSetEdges G v` under `Subtype.val` is `G.incidenceSet v`. -/
theorem val_image_incidenceSetEdges (v : V) :
    Subtype.val '' G.incidenceSetEdges v = G.incidenceSet v := by
  ext s
  constructor
  · rintro ⟨e, he, rfl⟩
    exact mem_incidenceSetEdges_iff_mem_incidenceSet.1 he
  · intro hs
    exact ⟨⟨s, hs.1⟩, hs.2, rfl⟩

/-- Two distinct edges incident to a common vertex are adjacent in the line graph. -/
theorem lineGraph_adj_of_mem_incidenceSetEdges {v : V} {e f : G.edgeSet}
    (he : e ∈ G.incidenceSetEdges v) (hf : f ∈ G.incidenceSetEdges v) (hne : e ≠ f) :
    G.lineGraph.Adj e f :=
  lineGraph_adj_iff_exists.2 ⟨hne, v, mem_incidenceSetEdges.1 he, mem_incidenceSetEdges.1 hf⟩

/-- Two edges incident to a common vertex are either equal or adjacent in the line graph. -/
theorem eq_or_adj_of_mem_incidenceSetEdges {v : V} {e f : G.edgeSet}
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
theorem other_mem_of_adj_of_not_mem {v : V} {f g : G.edgeSet} (hvf : v ∉ (f : Sym2 V))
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
      (fun hadj => other_mem_of_adj_of_not_mem hvf' hadj (mem_incidenceSetEdges.1 he))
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
    (v : V) : (G.incidenceSetEdges v).Nonempty := by
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.inductionOn with
  | mk x y =>
  have : Nontrivial V := nontrivial_of_ne x y (G.ne_of_adj he)
  obtain ⟨u, hu⟩ := hG.exists_adj_of_nontrivial v
  exact ⟨⟨s(v, u), hu⟩, Sym2.mem_mk_left v u⟩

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
theorem eq_of_incidenceSetEdges_subset_of_nontrivial {a b : V}
    (ha : (G.incidenceSetEdges a).Nontrivial)
    (hsub : G.incidenceSetEdges a ⊆ G.incidenceSetEdges b) : a = b := by
  by_contra hab
  obtain ⟨e, he, f, hf, hef⟩ := ha
  have key : ∀ g ∈ G.incidenceSetEdges a, (g : Sym2 V) = s(a, b) := fun g hg =>
    (Sym2.mem_and_mem_iff hab).1 ⟨mem_incidenceSetEdges.1 hg, mem_incidenceSetEdges.1 (hsub hg)⟩
  exact hef (Subtype.ext ((key e he).trans (key f hf).symm))

/-- In a preconnected graph with two distinct edges, equal incidence-edge sets have equal
centres. -/
theorem Preconnected.eq_of_incidenceSetEdges_eq (hG : G.Preconnected)
    (hE : ∃ e f : G.edgeSet, e ≠ f) {a b : V}
    (hstar : G.incidenceSetEdges a = G.incidenceSetEdges b) : a = b := by
  by_contra hab
  obtain ⟨e₀, f₀, hef⟩ := hE
  obtain ⟨g, hg⟩ := hG.incidenceSetEdges_nonempty ⟨e₀, e₀.property⟩ a
  have hgb : g ∈ G.incidenceSetEdges b := hstar ▸ hg
  have hg_eq : (g : Sym2 V) = s(a, b) :=
    (Sym2.mem_and_mem_iff hab).1 ⟨mem_incidenceSetEdges.1 hg, mem_incidenceSetEdges.1 hgb⟩
  have hall : ∀ d : G.edgeSet, d = g := by
    apply hG.forall_of_closed (v := a) (P := fun d => d = g)
    · intro d hd
      have hdb : d ∈ G.incidenceSetEdges b := hstar ▸ hd
      exact Subtype.ext (((Sym2.mem_and_mem_iff hab).1
        ⟨mem_incidenceSetEdges.1 hd, mem_incidenceSetEdges.1 hdb⟩).trans hg_eq.symm)
    · intro d d' hd hadj
      subst hd
      obtain ⟨-, x, hxd', hxg⟩ := lineGraph_adj_iff_exists.1 hadj
      rw [hg_eq, Sym2.mem_iff] at hxg
      have hda : d' ∈ G.incidenceSetEdges a := by
        rcases hxg with rfl | rfl
        · exact mem_incidenceSetEdges.2 hxd'
        · exact hstar.symm ▸ mem_incidenceSetEdges.2 hxd'
      have hdb : d' ∈ G.incidenceSetEdges b := hstar ▸ hda
      exact Subtype.ext (((Sym2.mem_and_mem_iff hab).1
        ⟨mem_incidenceSetEdges.1 hda, mem_incidenceSetEdges.1 hdb⟩).trans hg_eq.symm)
  exact hef ((hall e₀).trans (hall f₀).symm)

section Iso

variable {W : Type*} {H : SimpleGraph W}

/-- A line-graph isomorphism maps each `incidenceSetEdges G v` into some
`incidenceSetEdges H w`. -/
def StarPreserving (φ : G.lineGraph ≃g H.lineGraph) : Prop :=
  ∀ v : V, ∃ w : W, ∀ e ∈ G.incidenceSetEdges v, φ e ∈ H.incidenceSetEdges w

/-- Characterization of `StarPreserving`. -/
theorem starPreserving_iff (φ : G.lineGraph ≃g H.lineGraph) :
    StarPreserving φ ↔
      ∀ v : V, ∃ w : W, ∀ e ∈ G.incidenceSetEdges v, φ e ∈ H.incidenceSetEdges w :=
  Iff.rfl

/-- Three edges whose underlying `Sym2` values are the sides `s(a, b)`, `s(a, c)`, `s(b, c)`
of a triangle on distinct vertices are pairwise distinct. -/
theorem ne_of_eq_triangle_sides {f₀ f₁ f₂ : H.edgeSet} {a b c : W}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h₀ : (f₀ : Sym2 W) = s(a, b))
    (h₁ : (f₁ : Sym2 W) = s(a, c)) (h₂ : (f₂ : Sym2 W) = s(b, c)) :
    f₀ ≠ f₁ ∧ f₀ ≠ f₂ ∧ f₁ ≠ f₂ := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' : s(a, b) = s(a, c) := h₀.symm.trans ((congrArg Subtype.val h).trans h₁)
    rw [Sym2.eq_iff] at h'
    exact h'.elim (fun ⟨_, h⟩ => hbc h) (fun ⟨h, _⟩ => hac h)
  · have h' : s(a, b) = s(b, c) := h₀.symm.trans ((congrArg Subtype.val h).trans h₂)
    rw [Sym2.eq_iff] at h'
    exact h'.elim (fun ⟨h, _⟩ => hab h) (fun ⟨h, _⟩ => hac h)
  · have h' : s(a, c) = s(b, c) := h₁.symm.trans ((congrArg Subtype.val h).trans h₂)
    rw [Sym2.eq_iff] at h'
    exact h'.elim (fun ⟨h, _⟩ => hab h) (fun ⟨h, _⟩ => hac h)

/-- Preimages of the three sides of a triangle under a line-graph isomorphism are pairwise
distinct. -/
theorem ne_of_triangle_image (φ : G.lineGraph ≃g H.lineGraph) {e₀ e₁ e₂ : G.edgeSet} {a b c : W}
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
private theorem eq_or_adj_apply_of_mem_incidenceSetEdges (φ : G.lineGraph ≃g H.lineGraph)
    {v : V} {e f : G.edgeSet} (he : e ∈ G.incidenceSetEdges v) (hf : f ∈ G.incidenceSetEdges v) :
    φ f = φ e ∨ H.lineGraph.Adj (φ f) (φ e) :=
  (eq_or_adj_of_mem_incidenceSetEdges he hf).imp (congrArg φ) (φ.map_rel_iff.2)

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
    (eq_or_adj_apply_of_mem_incidenceSetEdges φ he₀ he)
    (eq_or_adj_apply_of_mem_incidenceSetEdges φ he₁ he)
    (eq_or_adj_apply_of_mem_incidenceSetEdges φ he₂ he)⟩

/-- If `incidenceSetEdges G v` is not mapped into any `incidenceSetEdges H w`, then it consists
of exactly three edges whose images form a triangle of `H`. -/
theorem exists_triangle_of_not_star [Nonempty W] (φ : G.lineGraph ≃g H.lineGraph) {v : V}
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
      (eq_or_adj_apply_of_mem_incidenceSetEdges φ he₀ hf)
      (eq_or_adj_apply_of_mem_incidenceSetEdges φ he₁ hf)
      (eq_or_adj_apply_of_mem_incidenceSetEdges φ he₂ hf))
  · exact htri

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

/-- In the exceptional configuration, an edge outside `incidenceSetEdges G v` that is adjacent to
one edge of the star is adjacent to another one. -/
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
  obtain ⟨d₀₁, d₀₂, d₁₂⟩ := ne_of_triangle_image φ hab hac hbc hφ₀ hφ₁ hφ₂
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
  have k := other_mem_of_adj_of_not_mem hvf hfe (mem_incidenceSetEdges.1 he)
  have k' := other_mem_of_adj_of_not_mem hvf hfe' (mem_incidenceSetEdges.1 he')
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
theorem eq_spoke_or_chord_of_triangle_image (hG : G.Preconnected) (φ : G.lineGraph ≃g H.lineGraph)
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

end Iso

end SimpleGraph
