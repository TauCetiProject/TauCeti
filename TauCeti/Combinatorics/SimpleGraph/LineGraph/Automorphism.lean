/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LineGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Order.Group.End
import Mathlib.Tactic.FinCases

/-!
# Automorphisms of line graphs

Every automorphism `φ` of a graph `G` induces an automorphism of its line graph `L(G)`, sending
the edge `e` to `Sym2.map φ e`. Bundled, this is the group homomorphism
`SimpleGraph.lineGraphAutHom G : (G ≃g G) →* (G.lineGraph ≃g G.lineGraph)`. Whitney's automorphism
theorem says that for a finite connected graph other than `K₂`, `K₄`, the diamond and the paw this
homomorphism is an isomorphism.

This file proves the injective half: for a connected graph not isomorphic to `K₂`, an automorphism
fixing every edge fixes every vertex (`SimpleGraph.injective_lineGraphAutHom`). A vertex with two
distinct neighbours `u`, `w` is the only common point of the edges to `u` and to `w`, so it is
fixed; a vertex of degree one is the other endpoint of an edge whose far endpoint has a second
neighbour, unless the graph is `K₂`. For `K₂` the map is not injective: the swap of the two
vertices fixes the only edge.

## Main definitions

* `SimpleGraph.lineGraphAutHom G`: the homomorphism `Aut G → Aut L(G)` given by
  `SimpleGraph.Iso.lineGraph`.

## Main results

* `SimpleGraph.coe_lineGraphAutHom_apply_apply`: the image of `φ` sends the edge `e` to
  `Sym2.map φ e`.
* `SimpleGraph.lineGraphAutHom_eq_one_iff`: the kernel consists of the automorphisms fixing every
  edge.
* `SimpleGraph.injective_lineGraphAutHom`: for a connected graph not isomorphic to `K₂` the
  homomorphism is injective.
* `SimpleGraph.not_injective_lineGraphAutHom_top_fin_two`: for `K₂` it is not.

## References

* U. Knauer and K. Knauer, *Algebraic Graph Theory*, 2nd ed., De Gruyter Studies in Mathematics
  41, De Gruyter, 2019, Section 7.1, Corollary 7.1.5 and Theorem 7.1.6, p. 138.
-/

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The homomorphism from the automorphism group of `G` to that of its line graph, sending an
automorphism `φ` to the automorphism `e ↦ Sym2.map φ e` of `L(G)`. -/
def lineGraphAutHom : (G ≃g G) →* (G.lineGraph ≃g G.lineGraph) where
  toFun φ := φ.lineGraph
  map_one' := by
    ext e
    simp
  map_mul' φ ψ := by
    ext e
    simp [Sym2.map_map]

variable {G}

/-- The image of `φ` under `SimpleGraph.lineGraphAutHom` is `SimpleGraph.Iso.lineGraph φ`. -/
@[simp]
theorem lineGraphAutHom_apply (φ : G ≃g G) : G.lineGraphAutHom φ = φ.lineGraph := (rfl)

/-- The automorphism of `L(G)` induced by `φ` sends the edge `e` to `Sym2.map φ e`. -/
theorem coe_lineGraphAutHom_apply_apply (φ : G ≃g G) (e : G.edgeSet) :
    (G.lineGraphAutHom φ e : Sym2 V) = (e : Sym2 V).map φ := by
  simp

/-- An automorphism induces the identity of the line graph exactly when it fixes every edge. -/
theorem lineGraphAutHom_eq_one_iff {φ : G ≃g G} :
    G.lineGraphAutHom φ = 1 ↔ ∀ e ∈ G.edgeSet, e.map φ = e := by
  refine ⟨fun h e he ↦ ?_, fun h ↦ ?_⟩
  · simpa using congrArg (fun ψ : G.lineGraph ≃g G.lineGraph ↦ (ψ ⟨e, he⟩ : Sym2 V)) h
  · ext e
    simp [h e e.property]

/-- An automorphism fixing every edge fixes every vertex with two distinct neighbours: the vertex
is the only common point of the two edges to them. -/
private theorem apply_eq_self_of_lineGraphAutHom_eq_one {φ : G ≃g G}
    (hφ : G.lineGraphAutHom φ = 1) {v u w : V} (hu : G.Adj v u) (hw : G.Adj v w) (huw : u ≠ w) :
    φ v = v := by
  have h := lineGraphAutHom_eq_one_iff.1 hφ
  have hu' := h _ (G.mem_edgeSet.2 hu)
  have hw' := h _ (G.mem_edgeSet.2 hw)
  simp only [Sym2.map_mk, Sym2.eq_iff] at hu' hw'
  grind

/-- If `x` has `u` as its only neighbour and `u` has `x` as its only neighbour in a connected
graph, then `G` is `K₂`. -/
private theorem nonempty_iso_top_fin_two (hG : G.Connected) {x u : V} (hxu : G.Adj x u)
    (hx : ∀ w, G.Adj x w → w = u) (hu : ∀ w, G.Adj u w → w = x) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
  classical
  -- Every vertex is `x` or `u`: a walk leaving `{x, u}` would cross an edge out of it.
  have hall : ∀ z, z = x ∨ z = u := by
    by_contra! hz
    obtain ⟨z, hzx, hzu⟩ := hz
    obtain ⟨p⟩ := hG.preconnected x z
    obtain ⟨d, -, hd, hd'⟩ := p.exists_boundary_dart {x, u} (by simp) (by simp [hzx, hzu])
    rcases hd with hd | hd
    · exact hd' (Or.inr (hx _ (hd ▸ d.adj)))
    · exact hd' (Or.inl (hu _ (hd ▸ d.adj)))
  refine ⟨
    { toFun z := if z = x then 0 else 1
      invFun i := if i = 0 then x else u
      left_inv z := by rcases hall z with rfl | rfl <;> simp [hxu.ne']
      right_inv i := by fin_cases i <;> simp [hxu.ne']
      map_rel_iff' := ?_ }⟩
  intro a b
  rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;>
    simp [hxu, hxu.symm, hxu.ne']

/-- For a connected graph not isomorphic to `K₂`, an automorphism is determined by the
automorphism it induces on the line graph. -/
theorem injective_lineGraphAutHom (hG : G.Connected)
    (h2 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 2)))) :
    Function.Injective G.lineGraphAutHom := by
  refine (injective_iff_map_eq_one _).2 fun φ hφ ↦ RelIso.ext fun x ↦ ?_
  simp only [RelIso.coe_one, id_eq]
  by_cases hV : ∀ y, y = x
  · exact hV _
  push Not at hV
  obtain ⟨y, hyx⟩ := hV
  -- `x` has a neighbour `u`, the second vertex of a walk from `x` to `y`.
  obtain ⟨p⟩ := hG.preconnected x y
  obtain ⟨d, -, hd, -⟩ := p.exists_boundary_dart {x} rfl hyx
  obtain ⟨u, hxu⟩ : ∃ u, G.Adj x u := ⟨d.snd, Set.mem_singleton_iff.1 hd ▸ d.adj⟩
  by_cases hx : ∃ w, G.Adj x w ∧ w ≠ u
  · obtain ⟨w, hxw, hwu⟩ := hx
    exact apply_eq_self_of_lineGraphAutHom_eq_one hφ hxu hxw hwu.symm
  push Not at hx
  by_cases hu : ∃ w, G.Adj u w ∧ w ≠ x
  · -- `u` has two neighbours `x` and `w`, so it is fixed, and then so is `x`.
    obtain ⟨w, huw, hwx⟩ := hu
    have hφu : φ u = u := apply_eq_self_of_lineGraphAutHom_eq_one hφ hxu.symm huw hwx.symm
    have h := lineGraphAutHom_eq_one_iff.1 hφ _ (G.mem_edgeSet.2 hxu)
    rwa [Sym2.map_mk, hφu, Sym2.congr_left] at h
  push Not at hu
  exact h2.elim (nonempty_iso_top_fin_two hG hxu hx hu).some

/-- The hypothesis excluding `K₂` in `SimpleGraph.injective_lineGraphAutHom` cannot be dropped:
the swap of the two vertices of `K₂` fixes its only edge. -/
theorem not_injective_lineGraphAutHom_top_fin_two :
    ¬ Function.Injective (⊤ : SimpleGraph (Fin 2)).lineGraphAutHom := by
  intro h
  have hswap : (⊤ : SimpleGraph (Fin 2)).lineGraphAutHom
      (Iso.completeGraph (Equiv.swap 0 1)) = 1 := by
    refine lineGraphAutHom_eq_one_iff.2 fun e he ↦ ?_
    induction e with
    | _ a b => fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap, Iso.completeGraph]
  have := congrArg (· 0) (h (hswap.trans (map_one _).symm))
  simp [Iso.completeGraph] at this

end SimpleGraph
