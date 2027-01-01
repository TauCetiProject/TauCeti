/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Dynamics.PeriodicPts.Defs
import TauCeti.Combinatorics.Graph.Serre.OfSimpleGraph
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.GroupTheory.GTree.Axis
import TauCeti.GroupTheory.GTree.BarycentricSubdivision

/-!
# Fixed vertices and inverted edges of tree automorphisms

An automorphism of a tree that preserves a nonempty finite set of vertices fixes a vertex or
inverts an edge, that is, swaps its two ends. The two cases exclude each other, and an automorphism
that inverts an edge inverts only that one.

A power of the automorphism fixes a point of the finite set. An automorphism of a tree with a power
that fixes a vertex is elliptic on the barycentric subdivision of the tree
(`TauCeti.GTree.isElliptic_pow_iff`), and this means that it fixes a vertex or inverts an edge
(`TauCeti.GTree.isElliptic_ofBarycentricSubdivision_iff`).

## Main results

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

open TauCeti

variable {V : Type*} {G : SimpleGraph V}

/-- **An automorphism of a tree which preserves a nonempty finite set of vertices fixes a vertex or
inverts an edge.** -/
theorem IsTree.exists_apply_eq_or_exists_adj_swap (hG : G.IsTree) (φ : G ≃g G) {S : Set V}
    (hS : S.Finite) (hS₀ : S.Nonempty) (hφ : S.MapsTo φ S) :
    (∃ v, φ v = v) ∨ ∃ v w, G.Adj v w ∧ φ v = w ∧ φ w = v := by
  obtain ⟨s, hs⟩ := hS₀
  have := hS.to_subtype
  obtain ⟨n, hn, hper⟩ := (hφ.restrict_inj.2 φ.injective.injOn).mem_periodicPts ⟨s, hs⟩
  have hfix : (φ ^ n) s = s := by
    have h := congrArg Subtype.val hper.eq
    rwa [hφ.iterate_restrict, Set.MapsTo.val_restrict_apply,
      ← hom_coe_pow (fun ψ : G ≃g G ↦ ⇑ψ) RelIso.coe_one RelIso.coe_mul] at h
  -- Apply Serre's classification to the action on the barycentric subdivision of the tree.
  let T := GTree.ofBarycentricSubdivision (G.isTree_toSerreGraph_iff.2 hG) G.toSerreGraphAut
  have hsmul (ψ : G ≃g G) (v : G.toSerreGraph.V) : G.toSerreGraphAut ψ • v = ψ v := by
    rw [SerreGraph.Aut.smul_vertex_def, toSerreGraphAut_equivV]
    exact congrFun (RelIso.coe_fn_toEquiv ψ) v
  have hell : T.IsElliptic (φ ^ n) := (GTree.isElliptic_ofBarycentricSubdivision_iff _ _).2
    (.inl ⟨s, (hsmul _ s).trans hfix⟩)
  refine ((GTree.isElliptic_ofBarycentricSubdivision_iff _ _).1
    ((GTree.isElliptic_pow_iff.1 hell).resolve_right hn.ne')).imp ?_ ?_
  · exact fun ⟨v, hv⟩ ↦ ⟨v, (hsmul φ v).symm.trans hv⟩
  · rintro ⟨e, he⟩
    rw [SerreGraph.Aut.smul_dart_def, toSerreGraphAut_equivE_apply, toSerreGraph_rev] at he
    have h : φ e.fst = e.snd ∧ φ e.snd = e.fst := by
      simpa [Prod.ext_iff] using congrArg Dart.toProd he
    exact ⟨e.fst, e.snd, e.adj, h⟩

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
      rw [dist_self] at h2
      omega
    have := (hG.isAcyclic.existsUnique_adj_dist_lt (hG.connected b x) hxb).unique
      ⟨hxp, by omega⟩ ⟨hxy, by omega⟩
    subst this
    omega
  subst hxa
  exact .inl ⟨rfl, hx.symm.trans ha⟩

end SimpleGraph
