/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.Basic
public import TauCeti.Combinatorics.SimpleGraph.Matching.TutteBerge

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.FactorCritical
import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.PerfectMatching

/-!
# The components of `G − A(G)` in the Gallai–Edmonds decomposition

Deleting the Gallai–Edmonds set `A(G)` from a finite graph `G` leaves the sets `D(G)` and `C(G)`,
with no edge between them. This file shows that the parity of a component of `G − A(G)` tells
which of the two sets it lies in: the components of odd size are exactly the components of the
subgraph induced on `D(G)`, and those of even size are exactly the components of the subgraph
induced on `C(G)`. So the decomposition can be read off from `A(G)` alone, and the odd components
counted by the Tutte–Berge formula at `A(G)` are the components of the subgraph on `D(G)`.

No edge joins `D(G)` to `C(G)`, so a component of `G − A(G)` lies in one of them. In `D(G)` it is
factor-critical, hence odd; in `C(G)` a matching with vertex set `C(G)` matches it internally,
hence it is even.

The graph `G − A(G)` is written `G.induce G.gallaiEdmondsAᶜ`. Its components and those of the
subgraphs induced on `D(G)` and `C(G)` live on different vertex types, so they are compared
through their vertex sets in `V`.

## Main results

* `SimpleGraph.ConnectedComponent.odd_ncard_supp_iff_subset_gallaiEdmondsD` and
  `SimpleGraph.ConnectedComponent.even_ncard_supp_iff_subset_gallaiEdmondsC`: a component of
  `G − A(G)` is odd if and only if it lies in `D(G)`, and even if and only if it lies in `C(G)`.
* `SimpleGraph.image_oddComponents_induce_compl_gallaiEdmondsA`: the odd components of `G − A(G)`
  are the components of the subgraph induced on `D(G)`.
* `SimpleGraph.image_even_ncard_supp_induce_compl_gallaiEdmondsA`: the even components of
  `G − A(G)` are the components of the subgraph induced on `C(G)`.
* `SimpleGraph.numOddComponents_gallaiEdmondsA`: `o(G − A(G))` is the number of components of the
  subgraph induced on `D(G)`.

## References

* T. Gallai, *Maximale Systeme unabhängiger Kanten*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 9
  (1964), 401–413.
* J. Edmonds, *Paths, trees, and flowers*, Canad. J. Math. 17 (1965), 449–467.
* M. X. Goemans, *Advanced Combinatorial Optimization*, MIT course 18.438, Lecture 3 (2009),
  Theorem 2 (ii)–(iv), p. 3-2.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### The parity of a component of `G − A(G)` -/

namespace ConnectedComponent

/-- A component of `G − A(G)` lies in `D(G)` or in `C(G)`. -/
theorem image_val_supp_subset_gallaiEdmondsD_or_subset_gallaiEdmondsC
    (c : (G.induce G.gallaiEdmondsAᶜ).ConnectedComponent) :
    Subtype.val '' c.supp ⊆ G.gallaiEdmondsD ∨ Subtype.val '' c.supp ⊆ G.gallaiEdmondsC := by
  obtain ⟨v, rfl⟩ := c.exists_rep
  by_cases hv : (v : V) ∈ G.gallaiEdmondsD
  · refine .inl (image_subset_iff.mpr fun x hx ↦ ?_)
    exact (mem_supp_connectedComponentMk_iff.mp hx).imp_of_adj
      (p := fun x : ↥(G.gallaiEdmondsAᶜ) ↦ (x : V) ∈ G.gallaiEdmondsD)
      (fun _ y hxy hx ↦ mem_gallaiEdmondsD_of_adj hx y.property hxy) hv
  · refine .inr (image_subset_iff.mpr fun x hx ↦ ?_)
    exact (mem_supp_connectedComponentMk_iff.mp hx).imp_of_adj
      (p := fun x : ↥(G.gallaiEdmondsAᶜ) ↦ (x : V) ∈ G.gallaiEdmondsC)
      (fun _ y hxy hx ↦ mem_gallaiEdmondsC_of_adj hx y.property hxy)
      (mem_gallaiEdmondsC_iff.mpr ⟨hv, v.property⟩)

variable [Finite V]

private lemma odd_ncard_supp_of_subset_gallaiEdmondsD
    {c : (G.induce G.gallaiEdmondsAᶜ).ConnectedComponent}
    (hc : Subtype.val '' c.supp ⊆ G.gallaiEdmondsD) : Odd c.supp.ncard := by
  obtain ⟨d, hd⟩ : Subtype.val '' c.supp ∈
      range fun d : (G.induce G.gallaiEdmondsD).ConnectedComponent ↦ Subtype.val '' d.supp := by
    rw [range_image_val_supp_induce disjoint_gallaiEdmondsD_gallaiEdmondsA.subset_compl_right
      fun _ _ hu hv huv ↦ mem_gallaiEdmondsD_of_adj hu hv huv]
    exact ⟨c, hc, rfl⟩
  rw [← ncard_image_of_injective _ Subtype.val_injective, ← hd]
  exact d.isFactorCriticalOn_image_val_supp_gallaiEdmondsD.odd_ncard (toFinite _)

private lemma even_ncard_supp_of_subset_gallaiEdmondsC
    {c : (G.induce G.gallaiEdmondsAᶜ).ConnectedComponent}
    (hc : Subtype.val '' c.supp ⊆ G.gallaiEdmondsC) : Even c.supp.ncard := by
  obtain ⟨M, hM, hMC⟩ := G.exists_isMatching_verts_eq_gallaiEdmondsC
  rw [← ncard_image_of_injective _ Subtype.val_injective]
  refine hM.even_ncard_of_forall_adj_mem (hc.trans hMC.superset) fun _ y hx hxy ↦
    mem_image_val_supp_of_adj hx hxy.adj_sub ?_
  exact (mem_gallaiEdmondsC_iff.mp (hMC ▸ hxy.snd_mem)).2

/-- On a finite vertex type, a component of `G − A(G)` has odd size if and only if it lies in
`D(G)`. -/
theorem odd_ncard_supp_iff_subset_gallaiEdmondsD
    (c : (G.induce G.gallaiEdmondsAᶜ).ConnectedComponent) :
    Odd c.supp.ncard ↔ Subtype.val '' c.supp ⊆ G.gallaiEdmondsD :=
  ⟨fun h ↦ c.image_val_supp_subset_gallaiEdmondsD_or_subset_gallaiEdmondsC.resolve_right
    fun hC ↦ Nat.not_even_iff_odd.mpr h (even_ncard_supp_of_subset_gallaiEdmondsC hC),
    odd_ncard_supp_of_subset_gallaiEdmondsD⟩

/-- On a finite vertex type, a component of `G − A(G)` has even size if and only if it lies in
`C(G)`. -/
theorem even_ncard_supp_iff_subset_gallaiEdmondsC
    (c : (G.induce G.gallaiEdmondsAᶜ).ConnectedComponent) :
    Even c.supp.ncard ↔ Subtype.val '' c.supp ⊆ G.gallaiEdmondsC :=
  ⟨fun h ↦ c.image_val_supp_subset_gallaiEdmondsD_or_subset_gallaiEdmondsC.resolve_left
    fun hD ↦ Nat.not_odd_iff_even.mpr h (odd_ncard_supp_of_subset_gallaiEdmondsD hD),
    even_ncard_supp_of_subset_gallaiEdmondsC⟩

end ConnectedComponent

/-! ### The odd and the even components of `G − A(G)` -/

variable [Finite V]

/-- **The odd components of `G − A(G)`.** On a finite vertex type, the components of odd size of
`G − A(G)` are exactly the components of the subgraph induced on `D(G)`: the two families have the
same vertex sets in `V`. -/
theorem image_oddComponents_induce_compl_gallaiEdmondsA (G : SimpleGraph V) :
    (fun c : (G.induce G.gallaiEdmondsAᶜ).ConnectedComponent ↦ Subtype.val '' c.supp) ''
        (G.induce G.gallaiEdmondsAᶜ).oddComponents =
      range fun c : (G.induce G.gallaiEdmondsD).ConnectedComponent ↦ Subtype.val '' c.supp := by
  rw [ConnectedComponent.range_image_val_supp_induce
    disjoint_gallaiEdmondsD_gallaiEdmondsA.subset_compl_right
    fun _ _ hu hv huv ↦ mem_gallaiEdmondsD_of_adj hu hv huv]
  simp only [oddComponents, ConnectedComponent.odd_ncard_supp_iff_subset_gallaiEdmondsD]

/-- **The even components of `G − A(G)`.** On a finite vertex type, the components of even size of
`G − A(G)` are exactly the components of the subgraph induced on `C(G)`: the two families have the
same vertex sets in `V`. -/
theorem image_even_ncard_supp_induce_compl_gallaiEdmondsA (G : SimpleGraph V) :
    (fun c : (G.induce G.gallaiEdmondsAᶜ).ConnectedComponent ↦ Subtype.val '' c.supp) ''
        {c | Even c.supp.ncard} =
      range fun c : (G.induce G.gallaiEdmondsC).ConnectedComponent ↦ Subtype.val '' c.supp := by
  rw [ConnectedComponent.range_image_val_supp_induce
    disjoint_gallaiEdmondsA_gallaiEdmondsC.symm.subset_compl_right
    fun _ _ hu hv huv ↦ mem_gallaiEdmondsC_of_adj hu hv huv]
  simp only [ConnectedComponent.even_ncard_supp_iff_subset_gallaiEdmondsC]

/-- On a finite vertex type, the number `o(G − A(G))` of odd components left when `A(G)` is deleted
is the number of components of the subgraph induced on `D(G)`. -/
theorem numOddComponents_gallaiEdmondsA (G : SimpleGraph V) :
    G.numOddComponents G.gallaiEdmondsA =
      Nat.card (G.induce G.gallaiEdmondsD).ConnectedComponent := by
  have hinj (s : Set V) : Function.Injective
      fun c : (G.induce s).ConnectedComponent ↦ Subtype.val '' c.supp :=
    Subtype.val_injective.image_injective.comp ConnectedComponent.supp_injective
  rw [← ncard_range_of_injective (hinj _), ← image_oddComponents_induce_compl_gallaiEdmondsA,
    ncard_image_of_injective _ (hinj _), ← numOddComponents_compl, compl_compl]

end SimpleGraph
