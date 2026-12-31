/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Fixed vertices and inverted edges of tree automorphisms

An automorphism of a tree that preserves a nonempty finite set of vertices fixes a vertex or
inverts an edge, that is, swaps its two ends. The two cases exclude each other, and an automorphism
that inverts an edge inverts only that one.

The finite set is used through the largest distance from a vertex to its points. A vertex `v` where
this is smallest is either fixed or moved to a neighbour: otherwise the first vertex on the way from
`v` to its image would be closer to all the points of the set.

## Main results

* `SimpleGraph.IsAcyclic.dist_eq_add_of_adj`: a geodesic of a forest which leaves `v` away from `s`
  goes on moving away from `s`.
* `SimpleGraph.IsTree.exists_apply_eq_or_exists_adj_swap`: an automorphism preserving a nonempty
  finite set of vertices fixes a vertex or inverts an edge.
* `SimpleGraph.IsTree.apply_ne_self_of_adj_apply`: an automorphism that moves a vertex to a
  neighbour fixes no vertex.
* `SimpleGraph.IsTree.eq_and_eq_or_of_adj_swap`: an automorphism inverts at most one edge.

## References

* J.-P. Serre, *Trees*, Chapter I, §§4.3 and 6.4.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- In a forest, let `p` be a neighbour of `v` further from `s` than `v` is, and closer to `w`. Then
the geodesic from `s` to `w` passes through `v`. -/
theorem IsAcyclic.dist_eq_add_of_adj (hG : G.IsAcyclic) {s v p w : V} (hvp : G.Adj v p)
    (hs : G.dist s p = G.dist s v + 1)
    (hw : G.dist v w = G.dist p w + 1) : G.dist s w = G.dist s v + G.dist v w := by
  have hpw : G.Reachable p w := hvp.reachable.symm.trans (by
    by_contra h
    rw [dist_eq_zero_of_not_reachable h] at hw
    omega)
  induction hn : G.dist p w generalizing v p with
  | zero =>
    obtain rfl := hpw.dist_eq_zero_iff.1 hn
    omega
  | succ n ih =>
    have hne : p ≠ w := by
      rintro rfl
      simp at hn
    obtain ⟨q, ⟨hpq, hq⟩, -⟩ := hG.existsUnique_adj_dist_lt hpw.symm hne
    rw [dist_comm, dist_comm (u := w)] at hq
    have hqp := hG.dist_eq_dist_add_one_of_adj_of_reachable w hpq hpw.symm
    rw [dist_comm, dist_comm (u := w) (v := q)] at hqp
    have hvq : v ≠ q := by
      rintro rfl
      omega
    -- The distance to `s` is convex along `v, p, q`, and changes by at most one at each step.
    have hconv := hG.two_mul_dist_le hvp.symm hpq hvq s
    have hstep := hpq.diff_dist_adj (u := s)
    have := ih hpq (by omega) (by omega) (hpq.reachable.symm.trans hpw) (by omega)
    omega

/-- **An automorphism of a tree which preserves a nonempty finite set of vertices fixes a vertex or
inverts an edge.** -/
theorem IsTree.exists_apply_eq_or_exists_adj_swap (hG : G.IsTree) (φ : G ≃g G) {S : Set V}
    (hS : S.Finite) (hS₀ : S.Nonempty) (hφ : S.MapsTo φ S) :
    (∃ v, φ v = v) ∨ ∃ v w, G.Adj v w ∧ φ v = w ∧ φ w = v := by
  classical
  by_contra! h
  obtain ⟨hfix, hswap⟩ := h
  have hsurj : S.SurjOn φ S := ((hS.injOn_iff_bijOn_of_mapsTo hφ).1 φ.injective.injOn).surjOn
  let e (v : V) : ℕ := hS.toFinset.sup (G.dist · v)
  have hle {v s : V} (hs : s ∈ S) : G.dist s v ≤ e v :=
    Finset.le_sup (f := (G.dist · v)) (hS.mem_toFinset.2 hs)
  have he (v : V) : e (φ v) ≤ e v := Finset.sup_le fun s hs ↦ by
    obtain ⟨t, ht, rfl⟩ := hsurj (hS.mem_toFinset.1 hs)
    exact (φ.dist_eq t v).trans_le (hle ht)
  have : Nonempty V := ⟨hS₀.some⟩
  obtain ⟨v, hv⟩ : ∃ v, ∀ w, e v ≤ e w := ⟨Function.argmin e, fun w ↦ Function.argmin_le e w⟩
  -- Two distinct vertices where `e` is smallest are adjacent.
  have key {v w : V} (hv : ∀ u, e v ≤ e u) (hw : e w ≤ e v) (hvw : v ≠ w) : G.Adj v w := by
    obtain ⟨p, ⟨hvp, hp⟩, -⟩ := hG.isAcyclic.existsUnique_adj_dist_lt (hG.connected w v) hvw
    have hp' := hG.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable w hvp (hG.connected _ _)
    rw [G.dist_comm (u := w), G.dist_comm (u := w)] at hp hp'
    by_contra hadj
    have h1 : G.dist v w ≠ 1 := mt dist_eq_one_iff_adj.1 hadj
    have hpos : 0 < e v := by
      by_contra! h0
      have hd {s : V} (hs : s ∈ S) : s = v :=
        (hG.connected s v).dist_eq_zero_iff.1 (by have := hle (v := v) hs; omega)
      have hvS : v ∈ S := hd hS₀.some_mem ▸ hS₀.some_mem
      exact hfix v (hd (hφ hvS))
    -- Otherwise the first vertex `p` on the way from `v` to `w` is closer to all of `S`.
    refine (hv p).not_gt ((Finset.sup_lt_iff hpos).2 fun s hs ↦ ?_)
    rw [hS.mem_toFinset] at hs
    rcases hG.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable s hvp (hG.connected _ _)
      with hsp | hsp
    · have := hle (v := v) hs
      omega
    · have := hG.isAcyclic.dist_eq_add_of_adj (w := w) hvp hsp (by omega)
      have := (hle (v := w) hs).trans hw
      omega
  -- So `v`, `φ v` and `φ (φ v)` would form a triangle.
  have h1 := key hv (he v) (hfix v).symm
  exact hG.isAcyclic.not_adj_of_adj_of_adj h1 (φ.map_adj_iff.2 h1)
    (key hv ((he _).trans (he v)) (hswap _ _ h1 rfl).symm)

/-- An automorphism of a tree which moves some vertex to a neighbour fixes no vertex. -/
theorem IsTree.apply_ne_self_of_adj_apply (hG : G.IsTree) (φ : G ≃g G) {a : V} (ha : G.Adj a (φ a))
    (v : V) : φ v ≠ v := fun hv ↦
  hG.dist_ne_of_adj v ha <| by simpa [hv] using (φ.dist_eq v a).symm

/-- **An automorphism of a tree inverts at most one edge.** More precisely, if it inverts the edge
`{x, y}`, it moves no vertex other than `x` and `y` to a neighbour. -/
theorem IsTree.eq_and_eq_or_of_adj_swap (hG : G.IsTree) (φ : G ≃g G) {a b x y : V}
    (hab : G.Adj a b) (ha : φ a = b) (hxy : G.Adj x y) (hx : φ x = y)
    (hy : φ y = x) : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  -- It is enough to treat the case where `x` is closer to `a` than `y` is.
  wlog hlt : G.dist a x < G.dist a y generalizing x y
  · exact (this hxy.symm hy hx ((hG.dist_ne_of_adj a hxy).lt_or_gt.resolve_left hlt)).symm.imp
      And.symm And.symm
  have h1 : G.dist b y = G.dist a x := by rw [← ha, ← hx, φ.dist_eq]
  have h2 : G.dist b x = G.dist a y := by rw [← ha, ← hy, φ.dist_eq]
  have hxa : x = a := by
    by_contra hxa
    -- The neighbour of `x` closer to `a` is also closer to `b`, so it is `y`.
    obtain ⟨p, ⟨hxp, hp⟩, -⟩ := hG.isAcyclic.existsUnique_adj_dist_lt (hG.connected a x) hxa
    have hbp : G.dist b p ≤ G.dist b a + G.dist a p := hG.connected.dist_triangle
    rw [dist_eq_one_iff_adj.2 hab.symm] at hbp
    have hxb : x ≠ b := by
      rintro rfl
      simp at h2
      omega
    have := (hG.isAcyclic.existsUnique_adj_dist_lt (hG.connected b x) hxb).unique
      ⟨hxp, by omega⟩ ⟨hxy, by omega⟩
    subst this
    omega
  subst hxa
  exact .inl ⟨rfl, hx.symm.trans ha⟩

end SimpleGraph
