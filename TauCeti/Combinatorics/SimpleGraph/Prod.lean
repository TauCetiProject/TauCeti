/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# The box product of two graphs

## Decidable adjacency

Mathlib's box product `G □ H` (`SimpleGraph.boxProd`) comes without a `DecidableRel` instance for
its adjacency. This file provides one, so that adjacency matrices, degrees and counts of common
neighbours of a box product of finite graphs, such as the lattice graph `K_m □ K_m`, can be
formed.

## Complements of boxes

If `G` and `H` are connected and `K`, `L` are proper subsets of their vertex sets, then `G □ H`
stays connected when the box `K × L` is removed
(`SimpleGraph.Preconnected.boxProd_induce_compl_prod`).
-/

public section

namespace SimpleGraph

variable {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β)

/-- Adjacency in `G □ H` is decidable when adjacency and equality are decidable in both
factors. -/
instance instDecidableRelBoxProd [DecidableEq α] [DecidableEq β] [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    DecidableRel (G □ H).Adj :=
  fun _ _ ↦ decidable_of_iff' _ boxProd_adj

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- If `K` and `L` are proper subsets of the vertex sets of the connected graphs `G` and `H`, then
the complement of the box `K × L` in `G □ H` is connected: outside the box one can always move in
one of the two factors. -/
theorem Preconnected.boxProd_induce_compl_prod (hG : G.Preconnected) (hH : H.Preconnected)
    {K : Set V} {L : Set W} (hK : Kᶜ.Nonempty) (hL : Lᶜ.Nonempty) :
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

end SimpleGraph
