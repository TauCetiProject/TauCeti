/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Bipartite semiregular graphs

A finite simple graph is *bipartite semiregular* (`SimpleGraph.IsBipartiteSemiregular`) when it
has a proper colouring by `Bool` whose two colour classes each have constant degree: the vertices
of one colour all have degree `a` and those of the other colour all have degree `b`. Regular
bipartite graphs are bipartite semiregular.

Every edge joins the two colour classes, so in a bipartite semiregular graph all edges `xy` have
the same degree sum `d(x) + d(y)`, which is therefore `SimpleGraph.maxEdgeDegreeSum`. On a
preconnected graph the converse holds: a bipartite graph whose edges all have degree sum `s` is
bipartite semiregular, since along a walk from `x` the degree alternates between `d(x)` and
`s - d(x)` while the colour alternates
(`SimpleGraph.Preconnected.isBipartiteSemiregular_iff`). Without preconnectedness the converse
fails: the disjoint union of the star `K_{1,3}` and the `4`-cycle is bipartite with degree sum `4`
on every edge, but every colouring puts a vertex of the cycle, of degree `2`, in the class of the
centre of the star, of degree `3`.

Among connected graphs, the bipartite semiregular graphs are exactly those whose largest
Laplacian eigenvalue is the largest degree sum along an edge
(`SimpleGraph.Connected.largestLapEigenvalue_eq_maxEdgeDegreeSum_iff`).

## Main results

* `SimpleGraph.IsBipartiteSemiregular.degree_add_degree_eq_maxEdgeDegreeSum`: in a bipartite
  semiregular graph every edge `xy` has `d(x) + d(y) = maxEdgeDegreeSum`.
* `SimpleGraph.Preconnected.isBipartiteSemiregular_iff`: a preconnected graph is bipartite
  semiregular exactly when it is bipartite and every edge attains `maxEdgeDegreeSum`.
* `SimpleGraph.IsRegularOfDegree.isBipartiteSemiregular`: a regular bipartite graph is bipartite
  semiregular.
* `SimpleGraph.Iso.isBipartiteSemiregular_iff`: the notion is invariant under isomorphism.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Corollary 3.9.2.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A graph is **bipartite semiregular** when it has a proper colouring by `Bool` whose colour
classes each have constant degree. -/
def IsBipartiteSemiregular : Prop :=
  ∃ c : G.Coloring Bool, ∀ x y, c x = c y → G.degree x = G.degree y

variable {G}

/-- A graph is bipartite semiregular exactly when some colouring by `Bool` gives vertices of the
same colour the same degree. -/
theorem isBipartiteSemiregular_iff : G.IsBipartiteSemiregular ↔
    ∃ c : G.Coloring Bool, ∀ x y, c x = c y → G.degree x = G.degree y :=
  Iff.rfl

/-- Two colours of `Bool` that differ from a third colour are equal. -/
private theorem eq_of_ne_of_ne {a b c : Bool} (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- A bipartite semiregular graph is bipartite. -/
theorem IsBipartiteSemiregular.isBipartite (h : G.IsBipartiteSemiregular) : G.IsBipartite :=
  let ⟨c, _⟩ := h
  ⟨G.recolorOfEquiv finTwoEquiv.symm c⟩

/-- In a bipartite semiregular graph all edges have the same degree sum. -/
theorem IsBipartiteSemiregular.degree_add_degree_eq (h : G.IsBipartiteSemiregular) {x y x' y' : V}
    (hxy : G.Adj x y) (hxy' : G.Adj x' y') :
    G.degree x + G.degree y = G.degree x' + G.degree y' := by
  obtain ⟨c, hc⟩ := h
  have h₁ := c.valid hxy
  have h₂ := c.valid hxy'
  by_cases hx : c x = c x'
  · rw [hc x x' hx, hc y y' (eq_of_ne_of_ne (Ne.symm h₁) (hx ▸ h₂))]
  · rw [hc x y' (eq_of_ne_of_ne hx h₂), hc y x' (eq_of_ne_of_ne (Ne.symm h₁) hx), add_comm]

/-- In a bipartite semiregular graph every edge `xy` has `d(x) + d(y) = maxEdgeDegreeSum`. -/
theorem IsBipartiteSemiregular.degree_add_degree_eq_maxEdgeDegreeSum
    (h : G.IsBipartiteSemiregular) {x y : V} (hxy : G.Adj x y) :
    G.degree x + G.degree y = G.maxEdgeDegreeSum := by
  obtain ⟨x', y', hxy', heq⟩ :=
    G.exists_adj_degree_add_degree_eq_maxEdgeDegreeSum (ne_bot_iff_exists_adj.2 ⟨x, y, hxy⟩)
  exact (h.degree_add_degree_eq hxy hxy').trans heq

/-- A preconnected graph is bipartite semiregular exactly when it is bipartite and every edge
`xy` has `d(x) + d(y) = maxEdgeDegreeSum`. -/
theorem Preconnected.isBipartiteSemiregular_iff (hG : G.Preconnected) :
    G.IsBipartiteSemiregular ↔
      G.IsBipartite ∧ ∀ x y, G.Adj x y → G.degree x + G.degree y = G.maxEdgeDegreeSum := by
  refine ⟨fun h ↦ ⟨h.isBipartite, fun _ _ ↦ h.degree_add_degree_eq_maxEdgeDegreeSum⟩, ?_⟩
  rintro ⟨⟨c⟩, hs⟩
  let c' := G.recolorOfEquiv finTwoEquiv c
  refine ⟨c', fun x z hxz ↦ ?_⟩
  -- Along a walk from `x`, a vertex of the colour of `x` has the degree of `x`, and a vertex of
  -- the other colour has degree `maxEdgeDegreeSum - d(x)`.
  refine (((hG x z).imp_of_adj (p := fun z ↦ (c' z = c' x → G.degree z = G.degree x) ∧
    (c' z ≠ c' x → G.degree z + G.degree x = G.maxEdgeDegreeSum)) (fun a b hab ⟨ha, ha'⟩ ↦ ?_)
    ⟨fun _ ↦ rfl, fun h ↦ (h rfl).elim⟩).1 hxz.symm).symm
  have hne := c'.valid hab
  have hsum := hs a b hab
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · have := ha' (hb ▸ hne)
    omega
  · have := ha (eq_of_ne_of_ne hne hb)
    omega

/-- A regular bipartite graph is bipartite semiregular. -/
theorem IsRegularOfDegree.isBipartiteSemiregular {k : ℕ} (hr : G.IsRegularOfDegree k)
    (hb : G.IsBipartite) : G.IsBipartiteSemiregular :=
  let ⟨c⟩ := hb
  ⟨G.recolorOfEquiv finTwoEquiv c, fun x y _ ↦ (hr.degree_eq x).trans (hr.degree_eq y).symm⟩

/-- Bipartite semiregularity transfers along a graph isomorphism. -/
private theorem IsBipartiteSemiregular.of_iso {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (h : G.IsBipartiteSemiregular) (f : G ≃g H) :
    H.IsBipartiteSemiregular :=
  let ⟨c, hc⟩ := h
  ⟨c.comp f.symm.toHom, fun x y hxy ↦ by
    rw [← f.symm.degree_eq x, ← f.symm.degree_eq y]
    exact hc _ _ hxy⟩

/-- Bipartite semiregularity is invariant under graph isomorphism. -/
theorem Iso.isBipartiteSemiregular_iff {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (f : G ≃g H) : G.IsBipartiteSemiregular ↔ H.IsBipartiteSemiregular :=
  ⟨(·.of_iso f), (·.of_iso f.symm)⟩

end SimpleGraph
