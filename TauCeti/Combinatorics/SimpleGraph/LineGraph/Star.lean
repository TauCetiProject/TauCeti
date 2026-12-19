/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Tactic.FinCases

/-!
# Stars in line graphs

This file collects the lemmas about edge stars in a simple graph and their images under a
line-graph isomorphism in which a star maps to a triangle.  It is a stepping stone to Whitney's
line graph isomorphism theorem in `TauCeti.Combinatorics.SimpleGraph.LineGraph.Whitney`.

## Main definitions

* `SimpleGraph.edgeStar`: the set of edges incident to a vertex, viewed in the line graph.
* `SimpleGraph.StarPreserving`: a line-graph isomorphism mapping every star into a star.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The star of `v`, as a set of vertices of the line graph: the edges of `G` incident to `v`. -/
def edgeStar (G : SimpleGraph V) (v : V) : Set G.edgeSet := {e | v ∈ (e : Sym2 V)}

/-- Membership in `edgeStar`. -/
@[simp]
theorem mem_edgeStar {v : V} {e : G.edgeSet} : e ∈ edgeStar G v ↔ v ∈ (e : Sym2 V) := Iff.rfl

/-- An edge containing `v` is `s(v, other)`. -/
theorem sym2_eq_mk_other {e : Sym2 V} {v : V} (h : v ∈ e) : e = s(v, Sym2.Mem.other h) :=
  (Sym2.other_spec h).symm

/-- The other endpoint of an edge containing `v` is distinct from `v`. -/
theorem other_ne_self {e : G.edgeSet} {v : V} (h : v ∈ (e : Sym2 V)) :
    Sym2.Mem.other h ≠ v :=
  G.edge_other_ne e.property h

/-- Two distinct edges of a common star are adjacent in the line graph. -/
theorem lineGraph_adj_of_mem_edgeStar {v : V} {e f : G.edgeSet} (he : e ∈ edgeStar G v)
    (hf : f ∈ edgeStar G v) (hne : e ≠ f) : G.lineGraph.Adj e f :=
  lineGraph_adj_iff_exists.2 ⟨hne, v, he, hf⟩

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
theorem eq_of_meets_triangle {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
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
  · have hb : b ∈ (e : Sym2 V) := by
      rcases hxf₀ with rfl | rfl
      · exact absurd hxe ha
      · exact hxe
    have hc : c ∈ (e : Sym2 V) := by
      rcases hyf₁ with rfl | rfl
      · exact absurd hye ha
      · exact hye
    exact Or.inr (Or.inr (Subtype.ext (((Sym2.mem_and_mem_iff hbc).1 ⟨hb, hc⟩).trans h₂.symm)))

/-- Four pairwise adjacent edges have a common endpoint. -/
theorem exists_common_of_pairwise_adj_four {e₀ e₁ e₂ e₃ : G.edgeSet}
    (h₀₁ : G.lineGraph.Adj e₀ e₁) (h₀₂ : G.lineGraph.Adj e₀ e₂) (h₁₂ : G.lineGraph.Adj e₁ e₂)
    (h₀₃ : G.lineGraph.Adj e₀ e₃) (h₁₃ : G.lineGraph.Adj e₁ e₃) (h₂₃ : G.lineGraph.Adj e₂ e₃) :
    ∃ v, v ∈ (e₀ : Sym2 V) ∧ v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) ∧ v ∈ (e₃ : Sym2 V) := by
  rcases exists_common_or_triangle_of_pairwise_adj h₀₁ h₀₂ h₁₂ with h | ⟨a, b, c, hab, hac, hbc,
    h₀, h₁, h₂⟩
  · obtain ⟨v, hv₀, hv₁, hv₂⟩ := h
    by_cases hv₃ : v ∈ (e₃ : Sym2 V)
    · exact ⟨v, hv₀, hv₁, hv₂, hv₃⟩
    exfalso
    have key : ∀ {f : G.edgeSet}, G.lineGraph.Adj e₃ f → ∀ hvf : v ∈ (f : Sym2 V),
        Sym2.Mem.other hvf ∈ (e₃ : Sym2 V) := by
      intro f hadj hvf
      obtain ⟨-, x, hx₃, hxf⟩ := lineGraph_adj_iff_exists.1 hadj
      have hxf' : x ∈ s(v, Sym2.Mem.other hvf) := by rw [← sym2_eq_mk_other hvf]; exact hxf
      rcases Sym2.mem_iff.1 hxf' with rfl | rfl
      · exact absurd hx₃ hv₃
      · exact hx₃
    have k₀ := key h₀₃.symm hv₀
    have k₁ := key h₁₃.symm hv₁
    have k₂ := key h₂₃.symm hv₂
    set a₀ := Sym2.Mem.other (show v ∈ (e₀ : Sym2 V) from hv₀)
    set a₁ := Sym2.Mem.other (show v ∈ (e₁ : Sym2 V) from hv₁)
    set a₂ := Sym2.Mem.other (show v ∈ (e₂ : Sym2 V) from hv₂)
    have h₀₁' : a₀ ≠ a₁ := by
      intro h
      apply h₀₁.ne
      apply Subtype.ext
      rw [sym2_eq_mk_other hv₀, sym2_eq_mk_other hv₁]
      exact congrArg (fun t => s(v, t)) h
    have hne : a₀ ≠ a₁ := h₀₁'
    have he₃ : (e₃ : Sym2 V) = s(a₀, a₁) := (Sym2.mem_and_mem_iff hne).1 ⟨k₀, k₁⟩
    rcases Sym2.mem_iff.1 (show a₂ ∈ s(a₀, a₁) by rw [← he₃]; exact k₂) with h | h
    · apply h₀₂.ne
      apply Subtype.ext
      rw [sym2_eq_mk_other hv₀, sym2_eq_mk_other hv₂]
      exact congrArg (fun t => s(v, t)) h.symm
    · apply h₁₂.ne
      apply Subtype.ext
      rw [sym2_eq_mk_other hv₁, sym2_eq_mk_other hv₂]
      exact congrArg (fun t => s(v, t)) h.symm
  · exfalso
    obtain ⟨-, m₀⟩ : _ ∧ _ := lineGraph_adj_iff_exists.1 h₀₃.symm
    obtain ⟨-, m₁⟩ := lineGraph_adj_iff_exists.1 h₁₃.symm
    obtain ⟨-, m₂⟩ := lineGraph_adj_iff_exists.1 h₂₃.symm
    rcases eq_of_meets_triangle hab hac hbc h₀ h₁ h₂ m₀ m₁ m₂ with h | h | h
    · exact h₀₃.ne h.symm
    · exact h₁₃.ne h.symm
    · exact h₂₃.ne h.symm

/-- If three distinct edges lie in the star of `v`, any edge adjacent in the line graph to all of
them (or equal to one of them) lies in the star of `v`. -/
theorem mem_edgeStar_of_adj_three {v : V} {e₀ e₁ e₂ : G.edgeSet}
    (he₀ : e₀ ∈ edgeStar G v) (he₁ : e₁ ∈ edgeStar G v) (he₂ : e₂ ∈ edgeStar G v)
    (h₀₁ : e₀ ≠ e₁) (h₀₂ : e₀ ≠ e₂) (h₁₂ : e₁ ≠ e₂) {f : G.edgeSet}
    (hf₀ : f = e₀ ∨ G.lineGraph.Adj f e₀) (hf₁ : f = e₁ ∨ G.lineGraph.Adj f e₁)
    (hf₂ : f = e₂ ∨ G.lineGraph.Adj f e₂) : f ∈ edgeStar G v := by
  by_contra hvf
  have key : ∀ {e : G.edgeSet}, e ∈ edgeStar G v → f = e ∨ G.lineGraph.Adj f e →
      ∀ he : v ∈ (e : Sym2 V), Sym2.Mem.other he ∈ (f : Sym2 V) := by
    intro e he hfe hev
    rcases hfe with rfl | hadj
    · exact absurd he hvf
    obtain ⟨-, x, hxf, hxe⟩ := lineGraph_adj_iff_exists.1 hadj
    have hxe' : x ∈ s(v, Sym2.Mem.other hev) := by rw [← sym2_eq_mk_other hev]; exact hxe
    rcases Sym2.mem_iff.1 hxe' with rfl | rfl
    · exact absurd hxf hvf
    · exact hxf
  have k₀ := key he₀ hf₀ he₀
  have k₁ := key he₁ hf₁ he₁
  have k₂ := key he₂ hf₂ he₂
  set a₀ := Sym2.Mem.other (show v ∈ (e₀ : Sym2 V) from he₀)
  set a₁ := Sym2.Mem.other (show v ∈ (e₁ : Sym2 V) from he₁)
  set a₂ := Sym2.Mem.other (show v ∈ (e₂ : Sym2 V) from he₂)
  have distinct : ∀ {e e' : G.edgeSet} (he : v ∈ (e : Sym2 V)) (he' : v ∈ (e' : Sym2 V)),
      e ≠ e' → Sym2.Mem.other he ≠ Sym2.Mem.other he' := by
    intro e e' he he' hnee h
    apply hnee
    apply Subtype.ext
    rw [sym2_eq_mk_other he, sym2_eq_mk_other he']
    exact congrArg (fun t => s(v, t)) h
  have hf : (f : Sym2 V) = s(a₀, a₁) :=
    (Sym2.mem_and_mem_iff (distinct he₀ he₁ h₀₁)).1 ⟨k₀, k₁⟩
  rcases Sym2.mem_iff.1 (show a₂ ∈ s(a₀, a₁) by rw [← hf]; exact k₂) with h | h
  · exact distinct he₂ he₀ h₀₂.symm h
  · exact distinct he₂ he₁ h₁₂.symm h

/-- In a connected graph with an edge, every vertex is incident to an edge. -/
theorem edgeStar_nonempty_of_connected (hG : G.Connected) (hE : G.edgeSet.Nonempty) (v : V) :
    (edgeStar G v).Nonempty := by
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.inductionOn with
  | mk x y =>
  have _hxy : G.Adj x y := he
  by_cases hvx : v = x
  · exact ⟨⟨s(x, y), he⟩, by rw [mem_edgeStar, hvx]; exact Sym2.mem_mk_left x y⟩
  obtain ⟨p⟩ := hG.preconnected v x
  obtain ⟨w, hw, -⟩ := (Walk.not_nil_iff (p := p)).1 (fun h => hvx h.eq)
  exact ⟨⟨s(v, w), hw⟩, by rw [mem_edgeStar]; exact Sym2.mem_mk_left v w⟩

/-- A set of edges that contains the star of `v` and is closed under adjacency in the line graph
contains every edge incident to a vertex reachable from `v`. -/
theorem forall_mem_of_closed_of_walk {P : G.edgeSet → Prop} {v : V}
    (hstar : ∀ e ∈ edgeStar G v, P e)
    (hclosed : ∀ e f : G.edgeSet, P e → G.lineGraph.Adj f e → P f) :
    ∀ {x : V} (_ : G.Walk x v), ∀ (e : G.edgeSet), x ∈ (e : Sym2 V) → P e := by
  intro x p
  suffices h : ∀ (e : G.edgeSet), x ∈ (e : Sym2 V) → P e from h
  induction p with
  | nil => intro e he; exact hstar e he
  | @cons x b c hxb _q ih =>
    intro e he
    let f : G.edgeSet := ⟨s(x, b), hxb⟩
    have hPf : P f := ih hstar f (Sym2.mem_mk_right x b)
    by_cases hef : e = f
    · exact hef ▸ hPf
    · exact hclosed f e hPf (lineGraph_adj_iff_exists.2 ⟨hef, x, he, Sym2.mem_mk_left x b⟩)

/-- In a connected graph, a set of edges containing the star of `v` and closed under line-graph
adjacency contains every edge. -/
theorem forall_of_closed_of_connected (hG : G.Connected) {P : G.edgeSet → Prop} {v : V}
    (hstar : ∀ e ∈ edgeStar G v, P e)
    (hclosed : ∀ e f : G.edgeSet, P e → G.lineGraph.Adj f e → P f) : ∀ e, P e := by
  intro e
  have hx : (e : Sym2 V).out.1 ∈ (e : Sym2 V) := Sym2.out_fst_mem _
  obtain ⟨p⟩ := hG.preconnected (e : Sym2 V).out.1 v
  exact forall_mem_of_closed_of_walk hstar hclosed p e hx

section Iso

variable {W : Type*} {H : SimpleGraph W}

/-- A line-graph isomorphism maps each star of `G` into some star of `H`. -/
def StarPreserving (φ : G.lineGraph ≃g H.lineGraph) : Prop :=
  ∀ v : V, ∃ w : W, ∀ e ∈ edgeStar G v, φ e ∈ edgeStar H w

/-- A star with at most two edges is mapped into a star, provided the target vertex type is
nonempty. -/
theorem exists_star_of_not_three [Nonempty W] (φ : G.lineGraph ≃g H.lineGraph) {v : V}
    (hsmall : ∀ e₀ e₁ e₂ : G.edgeSet, e₀ ∈ edgeStar G v → e₁ ∈ edgeStar G v →
      e₂ ∈ edgeStar G v → e₀ = e₁ ∨ e₀ = e₂ ∨ e₁ = e₂) :
    ∃ w : W, ∀ e ∈ edgeStar G v, φ e ∈ edgeStar H w := by
  classical
  rcases Set.eq_empty_or_nonempty (edgeStar G v) with h0 | ⟨e₀, he₀⟩
  · exact ⟨Classical.arbitrary W, fun e he => by simp [h0] at he⟩
  by_cases hsingle : ∀ e ∈ edgeStar G v, e = e₀
  · refine ⟨((φ e₀ : H.edgeSet) : Sym2 W).out.1, fun e he => ?_⟩
    rw [hsingle e he, mem_edgeStar]
    exact Sym2.out_fst_mem _
  push Not at hsingle
  obtain ⟨e₁, he₁, hne₁₀⟩ := hsingle
  -- every edge of the star is `e₀` or `e₁`
  have hpair : ∀ e ∈ edgeStar G v, e = e₀ ∨ e = e₁ := by
    intro e he
    rcases hsmall e e₀ e₁ he he₀ he₁ with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h.symm hne₁₀
  have hadj : H.lineGraph.Adj (φ e₀) (φ e₁) :=
    φ.map_rel_iff.2 (lineGraph_adj_of_mem_edgeStar he₀ he₁ hne₁₀.symm)
  obtain ⟨-, w, hw₀, hw₁⟩ := lineGraph_adj_iff_exists.1 hadj
  refine ⟨w, fun e he => ?_⟩
  rcases hpair e he with rfl | rfl
  · exact hw₀
  · exact hw₁

/-- A star with at least four edges is mapped into a star. -/
theorem exists_star_of_four (φ : G.lineGraph ≃g H.lineGraph) {v : V}
    {e₀ e₁ e₂ e₃ : G.edgeSet}
    (he₀ : e₀ ∈ edgeStar G v) (he₁ : e₁ ∈ edgeStar G v) (he₂ : e₂ ∈ edgeStar G v)
    (he₃ : e₃ ∈ edgeStar G v)
    (h₀₁ : e₀ ≠ e₁) (h₀₂ : e₀ ≠ e₂) (h₀₃ : e₀ ≠ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃)
    (h₂₃ : e₂ ≠ e₃) :
    ∃ w : W, ∀ e ∈ edgeStar G v, φ e ∈ edgeStar H w := by
  have hadj : ∀ {e f : G.edgeSet}, e ∈ edgeStar G v → f ∈ edgeStar G v → e ≠ f →
      H.lineGraph.Adj (φ e) (φ f) :=
    fun he hf hne => φ.map_rel_iff.2 (lineGraph_adj_of_mem_edgeStar he hf hne)
  obtain ⟨w, hw₀, hw₁, hw₂, _hw₃⟩ := exists_common_of_pairwise_adj_four
    (hadj he₀ he₁ h₀₁) (hadj he₀ he₂ h₀₂) (hadj he₁ he₂ h₁₂)
    (hadj he₀ he₃ h₀₃) (hadj he₁ he₃ h₁₃) (hadj he₂ he₃ h₂₃)
  refine ⟨w, fun e he => ?_⟩
  rw [mem_edgeStar]
  have hinj : Function.Injective φ := φ.injective
  have key : φ e ∈ edgeStar H w := by
    apply mem_edgeStar_of_adj_three (v := w) hw₀ hw₁ hw₂
      (fun h => h₀₁ (hinj h)) (fun h => h₀₂ (hinj h)) (fun h => h₁₂ (hinj h))
    · by_cases h : e = e₀
      · exact Or.inl (by rw [h])
      · exact Or.inr (hadj he he₀ h)
    · by_cases h : e = e₁
      · exact Or.inl (by rw [h])
      · exact Or.inr (hadj he he₁ h)
    · by_cases h : e = e₂
      · exact Or.inl (by rw [h])
      · exact Or.inr (hadj he he₂ h)
  exact key

/-- If the star of `v` is not mapped into any star, then it consists of exactly three edges whose
images form a triangle of `H`. -/
theorem exists_triangle_of_not_star [Nonempty W] (φ : G.lineGraph ≃g H.lineGraph) {v : V}
    (hv : ∀ w : W, ∃ e ∈ edgeStar G v, φ e ∉ edgeStar H w) :
    ∃ e₀ e₁ e₂ : G.edgeSet, e₀ ∈ edgeStar G v ∧ e₁ ∈ edgeStar G v ∧ e₂ ∈ edgeStar G v ∧
      (∀ e ∈ edgeStar G v, e = e₀ ∨ e = e₁ ∨ e = e₂) ∧
      ∃ a b c : W, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b) ∧ ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c) ∧
        ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c) := by
  classical
  -- three distinct edges in the star
  have hthree : ∃ e₀ e₁ e₂ : G.edgeSet, e₀ ∈ edgeStar G v ∧ e₁ ∈ edgeStar G v ∧
      e₂ ∈ edgeStar G v ∧ e₀ ≠ e₁ ∧ e₀ ≠ e₂ ∧ e₁ ≠ e₂ := by
    by_contra h
    push Not at h
    obtain ⟨w, hw⟩ := exists_star_of_not_three φ (v := v) (fun e₀ e₁ e₂ h₀ h₁ h₂ => by
      by_contra hc
      push Not at hc
      exact hc.2.2 (h e₀ e₁ e₂ h₀ h₁ h₂ hc.1 hc.2.1))
    obtain ⟨e, he, hnot⟩ := hv w
    exact hnot (hw e he)
  obtain ⟨e₀, e₁, e₂, he₀, he₁, he₂, h₀₁, h₀₂, h₁₂⟩ := hthree
  have hcover : ∀ e ∈ edgeStar G v, e = e₀ ∨ e = e₁ ∨ e = e₂ := by
    intro e he
    by_contra hc
    push Not at hc
    obtain ⟨w, hw⟩ := exists_star_of_four φ he₀ he₁ he₂ he h₀₁ h₀₂ (Ne.symm hc.1)
      h₁₂ (Ne.symm hc.2.1) (Ne.symm hc.2.2)
    obtain ⟨f, hf, hnot⟩ := hv w
    exact hnot (hw f hf)
  refine ⟨e₀, e₁, e₂, he₀, he₁, he₂, hcover, ?_⟩
  have hadj : ∀ {e f : G.edgeSet}, e ∈ edgeStar G v → f ∈ edgeStar G v → e ≠ f →
      H.lineGraph.Adj (φ e) (φ f) :=
    fun he hf hne => φ.map_rel_iff.2 (lineGraph_adj_of_mem_edgeStar he hf hne)
  rcases exists_common_or_triangle_of_pairwise_adj (hadj he₀ he₁ h₀₁) (hadj he₀ he₂ h₀₂)
    (hadj he₁ he₂ h₁₂) with ⟨w, hw₀, hw₁, hw₂⟩ | htri
  · exfalso
    obtain ⟨f, hf, hnot⟩ := hv w
    apply hnot
    rw [mem_edgeStar]
    have hinj : Function.Injective φ := φ.injective
    apply mem_edgeStar_of_adj_three (v := w) hw₀ hw₁ hw₂
      (fun h => h₀₁ (hinj h)) (fun h => h₀₂ (hinj h)) (fun h => h₁₂ (hinj h))
    · rcases hcover f hf with h | _h₁ | _h₂
      · exact Or.inl (by rw [h])
      · by_cases hh : f = e₀
        · exact Or.inl (congrArg φ hh)
        · exact Or.inr (hadj hf he₀ hh)
      · by_cases hh : f = e₀
        · exact Or.inl (congrArg φ hh)
        · exact Or.inr (hadj hf he₀ hh)
    · rcases hcover f hf with _h | h | _h₂
      · by_cases hh : f = e₁
        · exact Or.inl (congrArg φ hh)
        · exact Or.inr (hadj hf he₁ hh)
      · exact Or.inl (by rw [h])
      · by_cases hh : f = e₁
        · exact Or.inl (congrArg φ hh)
        · exact Or.inr (hadj hf he₁ hh)
    · rcases hcover f hf with _h | _h₁ | h
      · by_cases hh : f = e₂
        · exact Or.inl (congrArg φ hh)
        · exact Or.inr (hadj hf he₂ hh)
      · by_cases hh : f = e₂
        · exact Or.inl (congrArg φ hh)
        · exact Or.inr (hadj hf he₂ hh)
      · exact Or.inl (by rw [h])
  · exact htri

/-- An edge of `H` adjacent to the side `s(a, b)` of the triangle `a, b, c` and different from the
sides is adjacent to `s(a, c)` or to `s(b, c)`. -/
theorem adj_or_adj_of_adj_triangle_side {a b c : W} {f₀ f₁ f₂ g : H.edgeSet}
    (h₀ : (f₀ : Sym2 W) = s(a, b)) (h₁ : (f₁ : Sym2 W) = s(a, c))
    (h₂ : (f₂ : Sym2 W) = s(b, c)) (hg₀ : H.lineGraph.Adj g f₀) (hg₁ : g ≠ f₁) (hg₂ : g ≠ f₂) :
    H.lineGraph.Adj g f₁ ∨ H.lineGraph.Adj g f₂ := by
  obtain ⟨-, x, hxg, hxf⟩ := lineGraph_adj_iff_exists.1 hg₀
  rw [h₀, Sym2.mem_iff] at hxf
  rcases hxf with rfl | rfl
  · exact Or.inl (lineGraph_adj_iff_exists.2 ⟨hg₁, x, hxg, by rw [h₁]; exact Sym2.mem_mk_left _ _⟩)
  · exact Or.inr (lineGraph_adj_iff_exists.2 ⟨hg₂, x, hxg, by rw [h₂]; exact Sym2.mem_mk_left _ _⟩)

/-- In the exceptional configuration, an edge outside the star of `v` that is adjacent to one edge
of the star is adjacent to another one. -/
theorem adj_other_of_adj_star (φ : G.lineGraph ≃g H.lineGraph) {v : V} {e₀ e₁ e₂ : G.edgeSet}
    (he₀ : e₀ ∈ edgeStar G v) (he₁ : e₁ ∈ edgeStar G v) (he₂ : e₂ ∈ edgeStar G v)
    (hcover : ∀ e ∈ edgeStar G v, e = e₀ ∨ e = e₁ ∨ e = e₂)
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c))
    {f e : G.edgeSet} (hf : f ∉ edgeStar G v) (he : e ∈ edgeStar G v) (hfe : G.lineGraph.Adj f e) :
    ∃ e' ∈ edgeStar G v, e' ≠ e ∧ G.lineGraph.Adj f e' := by
  have hinj : Function.Injective φ := φ.injective
  have hnot : ∀ e' ∈ edgeStar G v, φ f ≠ φ e' := fun e' he' h => hf (hinj h ▸ he')
  have himg : H.lineGraph.Adj (φ f) (φ e) := φ.map_rel_iff.2 hfe
  have back : ∀ e' : G.edgeSet, H.lineGraph.Adj (φ f) (φ e') → G.lineGraph.Adj f e' :=
    fun e' h => φ.map_rel_iff.1 h
  have d₀₁ : e₀ ≠ e₁ := by
    intro h
    have := hφ₀.symm.trans ((congrArg (fun x : H.edgeSet => (x : Sym2 W)) (congrArg φ h)).trans hφ₁)
    rw [Sym2.eq_iff] at this
    rcases this with ⟨-, h⟩ | ⟨h, -⟩
    · exact hbc h
    · exact hac h
  have d₀₂ : e₀ ≠ e₂ := by
    intro h
    have := hφ₀.symm.trans ((congrArg (fun x : H.edgeSet => (x : Sym2 W)) (congrArg φ h)).trans hφ₂)
    rw [Sym2.eq_iff] at this
    rcases this with ⟨h, -⟩ | ⟨h, -⟩
    · exact hab h
    · exact hac h
  have d₁₂ : e₁ ≠ e₂ := by
    intro h
    have := hφ₁.symm.trans ((congrArg (fun x : H.edgeSet => (x : Sym2 W)) (congrArg φ h)).trans hφ₂)
    rw [Sym2.eq_iff] at this
    rcases this with ⟨h, -⟩ | ⟨h, -⟩
    · exact hab h
    · exact hac h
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

/-- An edge outside the star of `v` adjacent to two distinct edges `e`, `e'` of the star joins the
endpoints of `e` and `e'` other than `v`. -/
theorem eq_mk_other_of_adj_two {v : V} {f e e' : G.edgeSet} (hf : f ∉ edgeStar G v)
    (he : e ∈ edgeStar G v) (he' : e' ∈ edgeStar G v) (hfe : G.lineGraph.Adj f e)
    (hfe' : G.lineGraph.Adj f e') (hne : e ≠ e') :
    (f : Sym2 V) = s(Sym2.Mem.other (show v ∈ (e : Sym2 V) from he),
      Sym2.Mem.other (show v ∈ (e' : Sym2 V) from he')) := by
  have other_mem : ∀ {g : G.edgeSet}, G.lineGraph.Adj f g → ∀ hg : v ∈ (g : Sym2 V),
      Sym2.Mem.other hg ∈ (f : Sym2 V) := by
    intro g hfg hg
    obtain ⟨-, x, hxf, hxg⟩ := lineGraph_adj_iff_exists.1 hfg
    have hxg' : x ∈ s(v, Sym2.Mem.other hg) := by rw [← sym2_eq_mk_other hg]; exact hxg
    rcases Sym2.mem_iff.1 hxg' with rfl | rfl
    · exact absurd hxf hf
    · exact hxf
  have k := other_mem hfe he
  have k' := other_mem hfe' he'
  have hne' : Sym2.Mem.other (show v ∈ (e : Sym2 V) from he) ≠
      Sym2.Mem.other (show v ∈ (e' : Sym2 V) from he') := by
    intro h
    apply hne
    apply Subtype.ext
    rw [sym2_eq_mk_other (show v ∈ (e : Sym2 V) from he),
      sym2_eq_mk_other (show v ∈ (e' : Sym2 V) from he')]
    exact congrArg (fun t => s(v, t)) h
  exact (Sym2.mem_and_mem_iff hne').1 ⟨k, k'⟩

/-- Every edge outside the star of `v` that is adjacent to an edge of the star is a chord joining
two of the three outer endpoints. -/
theorem chord_of_adj_star (φ : G.lineGraph ≃g H.lineGraph) {v : V} {e₀ e₁ e₂ : G.edgeSet}
    (he₀ : e₀ ∈ edgeStar G v) (he₁ : e₁ ∈ edgeStar G v) (he₂ : e₂ ∈ edgeStar G v)
    (hcover : ∀ e ∈ edgeStar G v, e = e₀ ∨ e = e₁ ∨ e = e₂)
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c))
    {f : G.edgeSet} (hf : f ∉ edgeStar G v) {e : G.edgeSet} (he : e ∈ edgeStar G v)
    (hfe : G.lineGraph.Adj f e) :
    (f : Sym2 V) = s(Sym2.Mem.other (show v ∈ (e₀ : Sym2 V) from he₀),
        Sym2.Mem.other (show v ∈ (e₁ : Sym2 V) from he₁)) ∨
    (f : Sym2 V) = s(Sym2.Mem.other (show v ∈ (e₀ : Sym2 V) from he₀),
        Sym2.Mem.other (show v ∈ (e₂ : Sym2 V) from he₂)) ∨
    (f : Sym2 V) = s(Sym2.Mem.other (show v ∈ (e₁ : Sym2 V) from he₁),
        Sym2.Mem.other (show v ∈ (e₂ : Sym2 V) from he₂)) := by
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

/-- In the exceptional configuration, if `G` is connected then every edge of `G` is a spoke at `v`
or a chord joining two of the three outer endpoints. -/
theorem local_of_triangle_image (hG : G.Connected) (φ : G.lineGraph ≃g H.lineGraph) {v : V}
    {e₀ e₁ e₂ : G.edgeSet}
    (he₀ : e₀ ∈ edgeStar G v) (he₁ : e₁ ∈ edgeStar G v) (he₂ : e₂ ∈ edgeStar G v)
    (hcover : ∀ e ∈ edgeStar G v, e = e₀ ∨ e = e₁ ∨ e = e₂)
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c)) (f : G.edgeSet) :
    f = e₀ ∨ f = e₁ ∨ f = e₂ ∨
    (f : Sym2 V) = s(Sym2.Mem.other (show v ∈ (e₀ : Sym2 V) from he₀),
        Sym2.Mem.other (show v ∈ (e₁ : Sym2 V) from he₁)) ∨
    (f : Sym2 V) = s(Sym2.Mem.other (show v ∈ (e₀ : Sym2 V) from he₀),
        Sym2.Mem.other (show v ∈ (e₂ : Sym2 V) from he₂)) ∨
    (f : Sym2 V) = s(Sym2.Mem.other (show v ∈ (e₁ : Sym2 V) from he₁),
        Sym2.Mem.other (show v ∈ (e₂ : Sym2 V) from he₂)) := by
  let A₀ := Sym2.Mem.other (show v ∈ (e₀ : Sym2 V) from he₀)
  let A₁ := Sym2.Mem.other (show v ∈ (e₁ : Sym2 V) from he₁)
  let A₂ := Sym2.Mem.other (show v ∈ (e₂ : Sym2 V) from he₂)
  let P : G.edgeSet → Prop := fun f => f = e₀ ∨ f = e₁ ∨ f = e₂ ∨
    (f : Sym2 V) = s(A₀, A₁) ∨ (f : Sym2 V) = s(A₀, A₂) ∨ (f : Sym2 V) = s(A₁, A₂)
  have hstar : ∀ e ∈ edgeStar G v, P e := by
    intro e he
    rcases hcover e he with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have hchord : ∀ f : G.edgeSet, f ∉ edgeStar G v → ∀ e, e ∈ edgeStar G v →
      G.lineGraph.Adj f e → P f := by
    intro f hf e he hfe
    rcases chord_of_adj_star φ he₀ he₁ he₂ hcover hab hac hbc hφ₀ hφ₁ hφ₂ hf he hfe with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  -- a chord meets a spoke
  have hclosed : ∀ e f : G.edgeSet, P e → G.lineGraph.Adj f e → P f := by
    intro e f he hfe
    by_cases hfs : f ∈ edgeStar G v
    · exact hstar f hfs
    rcases he with he | he | he | he | he | he
    · exact hchord f hfs e₀ he₀ (he ▸ hfe)
    · exact hchord f hfs e₁ he₁ (he ▸ hfe)
    · exact hchord f hfs e₂ he₂ (he ▸ hfe)
    · -- f meets the chord A₀A₁, hence meets A₀ or A₁, hence is adjacent to e₀ or e₁
      obtain ⟨-, y, hyf, hye⟩ := lineGraph_adj_iff_exists.1 hfe
      rw [he, Sym2.mem_iff] at hye
      rcases hye with hy | hy
      · by_cases h : f = e₀
        · exact Or.inl h
        · exact hchord f hfs e₀ he₀ (lineGraph_adj_iff_exists.2
            ⟨h, y, hyf, hy.symm ▸ (by rw [sym2_eq_mk_other he₀]; exact Sym2.mem_mk_right _ _)⟩)
      · by_cases h : f = e₁
        · exact Or.inr (Or.inl h)
        · exact hchord f hfs e₁ he₁ (lineGraph_adj_iff_exists.2
            ⟨h, y, hyf, hy.symm ▸ (by rw [sym2_eq_mk_other he₁]; exact Sym2.mem_mk_right _ _)⟩)
    · obtain ⟨-, y, hyf, hye⟩ := lineGraph_adj_iff_exists.1 hfe
      rw [he, Sym2.mem_iff] at hye
      rcases hye with hy | hy
      · by_cases h : f = e₀
        · exact Or.inl h
        · exact hchord f hfs e₀ he₀ (lineGraph_adj_iff_exists.2
            ⟨h, y, hyf, hy.symm ▸ (by rw [sym2_eq_mk_other he₀]; exact Sym2.mem_mk_right _ _)⟩)
      · by_cases h : f = e₂
        · exact Or.inr (Or.inr (Or.inl h))
        · exact hchord f hfs e₂ he₂ (lineGraph_adj_iff_exists.2
            ⟨h, y, hyf, hy.symm ▸ (by rw [sym2_eq_mk_other he₂]; exact Sym2.mem_mk_right _ _)⟩)
    · obtain ⟨-, y, hyf, hye⟩ := lineGraph_adj_iff_exists.1 hfe
      rw [he, Sym2.mem_iff] at hye
      rcases hye with hy | hy
      · by_cases h : f = e₁
        · exact Or.inr (Or.inl h)
        · exact hchord f hfs e₁ he₁ (lineGraph_adj_iff_exists.2
            ⟨h, y, hyf, hy.symm ▸ (by rw [sym2_eq_mk_other he₁]; exact Sym2.mem_mk_right _ _)⟩)
      · by_cases h : f = e₂
        · exact Or.inr (Or.inr (Or.inl h))
        · exact hchord f hfs e₂ he₂ (lineGraph_adj_iff_exists.2
            ⟨h, y, hyf, hy.symm ▸ (by rw [sym2_eq_mk_other he₂]; exact Sym2.mem_mk_right _ _)⟩)
  exact forall_of_closed_of_connected hG hstar hclosed f

end Iso

/-- A chord `s(P, Q)` with endpoints distinct from `v` is adjacent in the line graph to the
spoke `s(v, R)` exactly when `R` is one of its endpoints. -/
theorem chord_adj_spoke_of_ne {v : V} {f g : G.edgeSet} (P Q R : V) (hf : (f : Sym2 V) = s(P, Q))
    (hg : (g : Sym2 V) = s(v, R)) (hPv : P ≠ v) (hQv : Q ≠ v) :
    G.lineGraph.Adj f g ↔ P = R ∨ Q = R := by
  constructor
  · intro h
    obtain ⟨-, x, hxf, hxg⟩ := lineGraph_adj_iff_exists.1 h
    rw [hg, Sym2.mem_iff] at hxg
    rw [hf, Sym2.mem_iff] at hxf
    rcases hxg with rfl | rfl
    · rcases hxf with h | h
      · exact absurd h.symm hPv
      · exact absurd h.symm hQv
    · exact hxf.imp Eq.symm Eq.symm
  · intro hPR
    refine lineGraph_adj_iff_exists.2 ⟨?_, R, ?_, by rw [hg]; exact Sym2.mem_mk_right _ _⟩
    · intro h
      have h' : s(P, Q) = s(v, R) := by rw [← hf, ← hg, h]
      have hv : v ∈ s(P, Q) := by rw [h']; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.1 hv with h | h
      · exact hPv h.symm
      · exact hQv h.symm
    · rcases hPR with rfl | rfl
      · rw [hf]; exact Sym2.mem_mk_left _ _
      · rw [hf]; exact Sym2.mem_mk_right _ _

/-- Pendants at distinct triangle vertices that are adjacent in the line graph share their outer
endpoint. -/
theorem pendant_eq_of_adj {W : Type*} {H : SimpleGraph W} {t u p q : W} (hpq : p ≠ q)
    (htp : t ≠ p) (htq : t ≠ q) (hup : u ≠ p) (f g : H.edgeSet)
    (hf : (f : Sym2 W) = s(p, t)) (hg : (g : Sym2 W) = s(q, u)) (hadj : H.lineGraph.Adj f g) :
    t = u := by
  obtain ⟨-, x, hxf, hxg⟩ := lineGraph_adj_iff_exists.1 hadj
  rw [hf, Sym2.mem_iff] at hxf
  rw [hg, Sym2.mem_iff] at hxg
  rcases hxf with rfl | rfl <;> rcases hxg with h | h
  · exact absurd h hpq
  · exact absurd h.symm hup
  · exact absurd h htq
  · exact h

/-- An edge adjacent to the sides `s(a, b)` and `s(a, c)` of the triangle `a, b, c`, but not to
the side `s(b, c)` and different from the sides, is a pendant edge at `a`. -/
theorem exists_pendant_of_adj_two {W : Type*} {H : SimpleGraph W} {a b c : W}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {f₀ f₁ f₂ g : H.edgeSet}
    (h₀ : (f₀ : Sym2 W) = s(a, b)) (h₁ : (f₁ : Sym2 W) = s(a, c))
    (h₂ : (f₂ : Sym2 W) = s(b, c)) (hg₀ : H.lineGraph.Adj g f₀) (hg₁ : H.lineGraph.Adj g f₁)
    (hg₂ : ¬ H.lineGraph.Adj g f₂) (hne₂ : g ≠ f₂) :
    ∃ t : W, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ (g : Sym2 W) = s(a, t) := by
  obtain ⟨-, x, hxg, hxf₀⟩ := lineGraph_adj_iff_exists.1 hg₀
  obtain ⟨-, y, hyg, hyf₁⟩ := lineGraph_adj_iff_exists.1 hg₁
  rw [h₀, Sym2.mem_iff] at hxf₀
  rw [h₁, Sym2.mem_iff] at hyf₁
  have ha : a ∈ (g : Sym2 W) := by
    by_contra ha
    have hb : b ∈ (g : Sym2 W) := by
      rcases hxf₀ with rfl | rfl
      · exact absurd hxg ha
      · exact hxg
    have hc : c ∈ (g : Sym2 W) := by
      rcases hyf₁ with rfl | rfl
      · exact absurd hyg ha
      · exact hyg
    exact hne₂ (Subtype.ext (((Sym2.mem_and_mem_iff hbc).1 ⟨hb, hc⟩).trans h₂.symm))
  -- the other endpoint
  refine ⟨Sym2.Mem.other ha, ?_, ?_, ?_, sym2_eq_mk_other ha⟩
  · exact other_ne_self (G := H) ha
  · intro ht
    have hg : g = f₀ := Subtype.ext ((sym2_eq_mk_other ha).trans (by rw [ht, h₀]))
    -- then g adjacent to f₂? f₀ = s(a,b) meets f₂ = s(b,c) at b
    apply hg₂
    rw [hg]
    refine lineGraph_adj_iff_exists.2 ⟨?_, b, by rw [h₀]; exact Sym2.mem_mk_right _ _,
      by rw [h₂]; exact Sym2.mem_mk_left _ _⟩
    intro h
    have := congrArg (fun z : H.edgeSet => (z : Sym2 W)) h
    simp only [h₀, h₂] at this
    rw [Sym2.eq_iff] at this
    rcases this with ⟨h, -⟩ | ⟨h, -⟩
    · exact hab h
    · exact hac h
  · intro ht
    have hg : g = f₁ := Subtype.ext ((sym2_eq_mk_other ha).trans (by rw [ht, h₁]))
    apply hg₂
    rw [hg]
    refine lineGraph_adj_iff_exists.2 ⟨?_, c, by rw [h₁]; exact Sym2.mem_mk_right _ _,
      by rw [h₂]; exact Sym2.mem_mk_right _ _⟩
    intro h
    have := congrArg (fun z : H.edgeSet => (z : Sym2 W)) h
    simp only [h₁, h₂] at this
    rw [Sym2.eq_iff] at this
    rcases this with ⟨h, -⟩ | ⟨-, h⟩
    · exact hab h
    · exact hbc h.symm

/-- Two edges `s(p, q)` and `s(r, t)` with pairwise distinct endpoints are not adjacent in the
line graph. -/
theorem not_lineGraph_adj_of_disjoint {p q r t : V} {e f : G.edgeSet} (he : (e : Sym2 V) = s(p, q))
    (hf : (f : Sym2 V) = s(r, t)) (hpr : p ≠ r) (hpt : p ≠ t) (hqr : q ≠ r) (hqt : q ≠ t) :
    ¬ G.lineGraph.Adj e f := by
  intro h
  obtain ⟨-, x, hxe, hxf⟩ := lineGraph_adj_iff_exists.1 h
  rw [he, Sym2.mem_iff] at hxe
  rw [hf, Sym2.mem_iff] at hxf
  rcases hxe with rfl | rfl <;> rcases hxf with h | h
  · exact hpr h
  · exact hpt h
  · exact hqr h
  · exact hqt h

/-- Three pairwise adjacent edges that are all the edges of the graph give a line graph
isomorphic to `K₃`. -/
noncomputable def lineGraphIsoTopFinThree (e₀ e₁ e₂ : G.edgeSet) (h₀₁ : e₀ ≠ e₁) (h₀₂ : e₀ ≠ e₂)
    (h₁₂ : e₁ ≠ e₂) (hadj₀₁ : G.lineGraph.Adj e₀ e₁) (hadj₀₂ : G.lineGraph.Adj e₀ e₂)
    (hadj₁₂ : G.lineGraph.Adj e₁ e₂) (hcover : ∀ e : G.edgeSet, e = e₀ ∨ e = e₁ ∨ e = e₂) :
    G.lineGraph ≃g (⊤ : SimpleGraph (Fin 3)) := by
  classical
  let F : G.edgeSet → Fin 3 := fun e => if e = e₀ then 0 else if e = e₁ then 1 else 2
  let Fi : Fin 3 → G.edgeSet := fun i => if i = 0 then e₀ else if i = 1 then e₁ else e₂
  have hF : Function.Bijective F := by
    refine Function.bijective_iff_has_inverse.2 ⟨Fi, fun e => ?_, fun i => ?_⟩
    · rcases hcover e with rfl | rfl | rfl
      · simp [F, Fi]
      · simp [F, Fi, h₀₁.symm]
      · simp [F, Fi, h₀₂.symm, h₁₂.symm]
    · fin_cases i <;> simp [F, Fi, h₀₁.symm, h₀₂.symm, h₁₂.symm]
  refine ⟨Equiv.ofBijective F hF, fun {e f} => ?_⟩
  have hadj : ∀ x y : G.edgeSet, x ≠ y → G.lineGraph.Adj x y := by
    intro x y hxy
    rcases hcover x with rfl | rfl | rfl <;> rcases hcover y with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hadj₀₁
    · exact hadj₀₂
    · exact hadj₀₁.symm
    · exact absurd rfl hxy
    · exact hadj₁₂
    · exact hadj₀₂.symm
    · exact hadj₁₂.symm
    · exact absurd rfl hxy
  simp only [top_adj, Equiv.ofBijective_apply]
  constructor
  · intro h
    exact hadj e f (fun hef => h (congrArg F hef))
  · intro h hF'
    exact h.ne (hF.1 hF')

end SimpleGraph
