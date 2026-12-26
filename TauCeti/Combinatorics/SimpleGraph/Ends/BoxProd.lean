/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import TauCeti.Combinatorics.SimpleGraph.Ends.Basic

/-!
# The box product of two infinite connected graphs has one end

If `G` and `H` are infinite and connected, then the complement of every finite box `K × L` in the
box product `G □ H` is connected: outside the box one can always move in one of the two factors.
Since every finite set of vertices lies in a finite box, `G □ H` has exactly one end. For example,
the square lattice has one end, although each of its factors has two. The graphs need not be locally
finite.

## Main results

* `SimpleGraph.preconnected_induce_compl_prod`: the complement of a box in `G □ H` is connected.
* `SimpleGraph.card_end_boxProd_eq_one`: `G □ H` has exactly one end.
-/

public section

open Set

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- If `K` and `L` are proper subsets of the vertex sets of the connected graphs `G` and `H`, then
the complement of the box `K × L` in `G □ H` is connected. -/
theorem preconnected_induce_compl_prod (hG : G.Preconnected) (hH : H.Preconnected) {K : Set V}
    {L : Set W} (hK : Kᶜ.Nonempty) (hL : Lᶜ.Nonempty) :
    ((G □ H).induce (K ×ˢ L)ᶜ).Preconnected := by
  obtain ⟨a, ha⟩ := hK
  obtain ⟨b, hb⟩ := hL
  -- The rows over points outside `L` and the columns over points outside `K` avoid the box.
  have hrow {y : W} (hy : y ∉ L) (x x' : V) : ((G □ H).induce (K ×ˢ L)ᶜ).Reachable
      ⟨(x, y), fun h ↦ hy h.2⟩ ⟨(x', y), fun h ↦ hy h.2⟩ :=
    let f : G →g (G □ H).induce (K ×ˢ L)ᶜ :=
      ⟨fun v ↦ ⟨(v, y), fun h ↦ hy h.2⟩, fun h ↦ boxProd_adj_left.2 h⟩
    (hG x x').map f
  have hcol {x : V} (hx : x ∉ K) (y y' : W) : ((G □ H).induce (K ×ˢ L)ᶜ).Reachable
      ⟨(x, y), fun h ↦ hx h.1⟩ ⟨(x, y'), fun h ↦ hx h.1⟩ :=
    let f : H →g (G □ H).induce (K ×ˢ L)ᶜ :=
      ⟨fun w ↦ ⟨(x, w), fun h ↦ hx h.1⟩, fun h ↦ boxProd_adj_right.2 h⟩
    (hH y y').map f
  have key (p : ((K ×ˢ L)ᶜ : Set (V × W))) : ((G □ H).induce (K ×ˢ L)ᶜ).Reachable p
      ⟨(a, b), fun h ↦ ha h.1⟩ := by
    obtain ⟨⟨x, y⟩, h⟩ := p
    by_cases hx : x ∈ K
    · exact (hrow (fun hy ↦ h ⟨hx, hy⟩) x a).trans (hcol ha y b)
    · exact (hcol hx y b).trans (hrow hb x a)
  exact fun p q ↦ (key p).trans (key q).symm

/-- **The box product of two infinite connected graphs has exactly one end.** -/
theorem card_end_boxProd_eq_one [Infinite V] [Infinite W] (hG : G.Preconnected)
    (hH : H.Preconnected) : ENat.card (G □ H).end = 1 := by
  classical
  refine card_end_eq_one_of_preconnected_induce_compl
    (F := fun B : Finset V × Finset W ↦ (B.1 : Set V) ×ˢ (B.2 : Set W))
    (fun B ↦ B.1.finite_toSet.prod B.2.finite_toSet)
    (fun K ↦ ⟨(K.image Prod.fst, K.image Prod.snd), fun p hp ↦
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩⟩)
    fun B ↦ preconnected_induce_compl_prod hG hH
      B.1.finite_toSet.infinite_compl.nonempty B.2.finite_toSet.infinite_compl.nonempty

end SimpleGraph
