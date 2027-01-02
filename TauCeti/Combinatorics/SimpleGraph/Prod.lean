/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Data.Finset.ProdSlice

/-!
# The box product of two graphs

## Decidable adjacency

Mathlib's box product `G □ H` (`SimpleGraph.boxProd`) comes without a `DecidableRel` instance for
its adjacency. This file provides one, so that adjacency matrices, degrees and counts of common
neighbours of a box product of finite graphs, such as the lattice graph `K_m □ K_m`, can be
formed.

## Regularity and diameter

Degrees and distances add up in a box product (Mathlib's `SimpleGraph.degree_boxProd` and
`SimpleGraph.edist_boxProd`). Consequently the box product of a `d`-regular and an `e`-regular
graph is `(d + e)`-regular, and the extended diameter of a box product of graphs on nonempty vertex
types is the sum of the extended diameters; for finite diameters the same holds for `diam`. For
instance the prism `C_n □ K₂` over the `n`-cycle is `3`-regular of diameter `⌊n / 2⌋ + 1`.

### Main results

* `SimpleGraph.IsRegularOfDegree.boxProd`: the box product of a `d`-regular and an `e`-regular
  graph is `(d + e)`-regular.
* `SimpleGraph.ediam_boxProd`, `SimpleGraph.diam_boxProd`: the (extended) diameter of a box product
  is the sum of the (extended) diameters of the factors.

## Complements of boxes

If `G` and `H` are connected and `K`, `L` are proper subsets of their vertex sets, then `G □ H`
stays connected when the box `K × L` is removed
(`SimpleGraph.Preconnected.boxProd_induce_compl_prod`).

## Independence number

An independent set of `G □ H` meets each of the copies `{x} × H` in an independent set of `H`, so
`α(G □ H) ≤ |V(G)| α(H)` (`SimpleGraph.indepNum_boxProd_le`).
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

variable {G H}

/-- The box product of a `d`-regular and an `e`-regular graph is `(d + e)`-regular. The statement
takes an arbitrary local finiteness instance for `G □ H`, so that it applies to whichever instance a
use site has. -/
theorem IsRegularOfDegree.boxProd [G.LocallyFinite] [H.LocallyFinite] [(G □ H).LocallyFinite]
    {d e : ℕ} (hG : G.IsRegularOfDegree d) (hH : H.IsRegularOfDegree e) :
    (G □ H).IsRegularOfDegree (d + e) := fun x ↦ by
  rw [degree_boxProd, hG x.1, hH x.2]

/-- The extended diameter of a box product of graphs on nonempty vertex types is the sum of the
extended diameters of the factors. -/
@[simp]
theorem ediam_boxProd [Nonempty α] [Nonempty β] : (G □ H).ediam = G.ediam + H.ediam := by
  refine le_antisymm (ediam_le_of_edist_le fun x y ↦ ?_) ?_
  · rw [edist_boxProd]
    exact add_le_add edist_le_ediam edist_le_ediam
  · rw [ediam_def (G := G), ediam_def (G := H)]
    refine ENat.iSup_add_iSup_le fun p q ↦ ?_
    simpa using (G □ H).edist_le_ediam (u := (p.1, q.1)) (v := (p.2, q.2))

/-- The diameter of a box product of graphs of finite extended diameter on nonempty vertex types
is the sum of the diameters of the factors. Without finiteness the statement fails: the diameter
of a disconnected graph is the junk value `0`. -/
theorem diam_boxProd [Nonempty α] [Nonempty β] (hG : G.ediam ≠ ⊤) (hH : H.ediam ≠ ⊤) :
    (G □ H).diam = G.diam + H.diam := by
  rw [diam, ediam_boxProd, ENat.toNat_add hG hH, diam, diam]

/-- If `K` and `L` are proper subsets of the vertex sets of the connected graphs `G` and `H`, then
the complement of the box `K × L` in `G □ H` is connected: outside the box one can always move in
one of the two factors. -/
theorem Preconnected.boxProd_induce_compl_prod (hG : G.Preconnected) (hH : H.Preconnected)
    {K : Set α} {L : Set β} (hK : Kᶜ.Nonempty) (hL : Lᶜ.Nonempty) :
    ((G □ H).induce (K ×ˢ L)ᶜ).Preconnected := by
  obtain ⟨a, ha⟩ := hK
  obtain ⟨b, hb⟩ := hL
  -- The rows over points outside `L` and the columns over points outside `K` avoid the box.
  have hrow {y : β} (hy : y ∉ L) (x x' : α) : ((G □ H).induce (K ×ˢ L)ᶜ).Reachable
      ⟨(x, y), fun h ↦ hy h.2⟩ ⟨(x', y), fun h ↦ hy h.2⟩ :=
    let f : G →g (G □ H).induce (K ×ˢ L)ᶜ :=
      ⟨fun v ↦ ⟨(v, y), fun h ↦ hy h.2⟩, fun h ↦ boxProd_adj_left.2 h⟩
    (hG x x').map f
  have hcol {x : α} (hx : x ∉ K) (y y' : β) : ((G □ H).induce (K ×ˢ L)ᶜ).Reachable
      ⟨(x, y), fun h ↦ hx h.1⟩ ⟨(x, y'), fun h ↦ hx h.1⟩ :=
    let f : H →g (G □ H).induce (K ×ˢ L)ᶜ :=
      ⟨fun w ↦ ⟨(x, w), fun h ↦ hx h.1⟩, fun h ↦ boxProd_adj_right.2 h⟩
    (hH y y').map f
  have key (p : ((K ×ˢ L)ᶜ : Set (α × β))) : ((G □ H).induce (K ×ˢ L)ᶜ).Reachable p
      ⟨(a, b), fun h ↦ ha h.1⟩ := by
    obtain ⟨⟨x, y⟩, h⟩ := p
    by_cases hx : x ∈ K
    · exact (hrow (fun hy ↦ h ⟨hx, hy⟩) x a).trans (hcol ha y b)
    · exact (hcol hx y b).trans (hrow hb x a)
  exact fun p q ↦ (key p).trans (key q).symm

/-- The independence number of a box product is at most the number of vertices of the first factor
times the independence number of the second, since an independent set of `G □ H` meets each copy of
`H` in an independent set. -/
theorem indepNum_boxProd_le [Finite α] (G : SimpleGraph α) (H : SimpleGraph β) :
    (G □ H).indepNum ≤ Nat.card α * H.indepNum := by
  classical
  have := Fintype.ofFinite α
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a⟩⟩
  · simp
  by_cases hb : BddAbove {n | ∃ t, H.IsNIndepSet n t}
  · obtain ⟨s, hs⟩ := (G □ H).exists_isNIndepSet_indepNum
    rw [← hs.card_eq, ← Finset.sum_card_prodSlice, Nat.card_eq_fintype_card]
    refine Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ le_csSup hb ⟨s.prodSlice i, ?_, rfl⟩
    rw [Finset.coe_prodSlice]
    exact (boxProdRight G H i).toHom.isIndepSet_preimage hs.isIndepSet
  · -- If `H` has arbitrarily large finite independent sets, then so has its copy at `a`, and both
    -- independence numbers are `0` by convention.
    refine (Nat.sSup_of_not_bddAbove fun h ↦ hb (h.mono ?_)).le.trans (Nat.zero_le _)
    rintro n ⟨t, ht, rfl⟩
    refine ⟨t.map (boxProdRight G H a).toEmbedding, ?_, Finset.card_map _⟩
    rw [Finset.coe_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy hadj
    exact ht hx hy (ne_of_apply_ne _ hxy) ((boxProdRight G H a).map_adj_iff.1 hadj)

end SimpleGraph
