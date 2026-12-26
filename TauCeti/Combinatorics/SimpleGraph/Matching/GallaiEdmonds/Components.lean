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
# The components of `G − A(G)`

Deleting the Gallai–Edmonds set `A(G)` from a finite graph `G` separates `D(G)` from `C(G)`: an
edge leaving `D(G)` or `C(G)` ends in `A(G)`. So each component of `G − A(G)` lies in `D(G)` or in
`C(G)`, and is a component of the subgraph induced on that set. The components of the subgraph on
`D(G)` are factor-critical, hence odd, and those of the subgraph on `C(G)` are even, since that
subgraph has a perfect matching. Hence the odd components of `G − A(G)` are exactly the components
of the subgraph on `D(G)`, and the even ones are exactly the components of the subgraph on
`C(G)`. Components living on different vertex types are compared through their vertex sets in `V`.

In particular `o(G − A(G))` is the number of components of the subgraph on `D(G)`. With the
Tutte–Berge equality at `A(G)`, this is the count behind the description of the maximum matchings
by the decomposition, `SimpleGraph.Subgraph.IsMaximumMatching.gallaiEdmonds`.

## Main results

* `SimpleGraph.ConnectedComponent.even_ncard_supp_gallaiEdmondsC`: every component of the subgraph
  induced on `C(G)` has an even number of vertices.
* `SimpleGraph.image_supp_oddComponents_deleteVerts_gallaiEdmondsA`: the odd components of
  `G − A(G)` have the vertex sets of the components of the subgraph induced on `D(G)`.
* `SimpleGraph.image_supp_compl_oddComponents_deleteVerts_gallaiEdmondsA`: the even components of
  `G − A(G)` have the vertex sets of the components of the subgraph induced on `C(G)`.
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

/-- On a finite vertex type, every component of the subgraph induced on `C(G)` has an even number
of vertices, since that subgraph has a perfect matching. -/
theorem ConnectedComponent.even_ncard_supp_gallaiEdmondsC [Finite V]
    (c : (G.induce G.gallaiEdmondsC).ConnectedComponent) : Even c.supp.ncard := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨M, hM⟩ := G.exists_isPerfectMatching_induce_gallaiEdmondsC
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact c.even_card_of_isPerfectMatching hM

/-! ### Components of `G − A(G)` through a vertex -/

section Mk

/-- `G − A(G)` is the subgraph induced on the vertices outside `A(G)`. -/
private lemma coe_deleteVerts_gallaiEdmondsA_eq_induce :
    ((⊤ : G.Subgraph).deleteVerts G.gallaiEdmondsA).coe =
      G.induce ((⊤ : G.Subgraph).deleteVerts G.gallaiEdmondsA).verts :=
  (induce_eq_coe_induce_top _).symm

private lemma gallaiEdmondsD_subset_verts_deleteVerts :
    G.gallaiEdmondsD ⊆ ((⊤ : G.Subgraph).deleteVerts G.gallaiEdmondsA).verts :=
  fun _ hx ↦ ⟨mem_univ _, Set.disjoint_left.mp disjoint_gallaiEdmondsD_gallaiEdmondsA hx⟩

private lemma gallaiEdmondsC_subset_verts_deleteVerts :
    G.gallaiEdmondsC ⊆ ((⊤ : G.Subgraph).deleteVerts G.gallaiEdmondsA).verts :=
  fun _ hx ↦ ⟨mem_univ _, Set.disjoint_right.mp disjoint_gallaiEdmondsA_gallaiEdmondsC hx⟩

variable (x : ((⊤ : G.Subgraph).deleteVerts G.gallaiEdmondsA).verts)

/-- The component in `G − A(G)` of a vertex of `D(G)` has the vertices of its component in the
subgraph induced on `D(G)`. -/
private lemma image_val_supp_mk_of_mem_gallaiEdmondsD (hx : (x : V) ∈ G.gallaiEdmondsD) :
    Subtype.val ''
        (((⊤ : G.Subgraph).deleteVerts G.gallaiEdmondsA).coe.connectedComponentMk x).supp =
      Subtype.val '' ((G.induce G.gallaiEdmondsD).connectedComponentMk ⟨(x : V), hx⟩).supp := by
  rw [coe_deleteVerts_gallaiEdmondsA_eq_induce]
  exact ConnectedComponent.image_val_supp_connectedComponentMk_induce_inclusion
    gallaiEdmondsD_subset_verts_deleteVerts
    (fun _ _ hy hz hyz ↦ mem_gallaiEdmondsD_of_adj hy hyz hz.2) ⟨(x : V), hx⟩

/-- The component in `G − A(G)` of a vertex of `C(G)` has the vertices of its component in the
subgraph induced on `C(G)`. -/
private lemma image_val_supp_mk_of_mem_gallaiEdmondsC (hx : (x : V) ∈ G.gallaiEdmondsC) :
    Subtype.val ''
        (((⊤ : G.Subgraph).deleteVerts G.gallaiEdmondsA).coe.connectedComponentMk x).supp =
      Subtype.val '' ((G.induce G.gallaiEdmondsC).connectedComponentMk ⟨(x : V), hx⟩).supp := by
  rw [coe_deleteVerts_gallaiEdmondsA_eq_induce]
  exact ConnectedComponent.image_val_supp_connectedComponentMk_induce_inclusion
    gallaiEdmondsC_subset_verts_deleteVerts
    (fun _ _ hy hz hyz ↦ mem_gallaiEdmondsC_of_adj hy hyz hz.2) ⟨(x : V), hx⟩

/-- A vertex of `G − A(G)` outside `D(G)` lies in `C(G)`. -/
private lemma mem_gallaiEdmondsC_of_notMem_gallaiEdmondsD (hx : (x : V) ∉ G.gallaiEdmondsD) :
    (x : V) ∈ G.gallaiEdmondsC :=
  mem_gallaiEdmondsC_iff.mpr ⟨hx, x.property.2⟩

/-- The component in `G − A(G)` of a vertex of `D(G)` is odd. -/
private lemma odd_ncard_supp_mk_of_mem_gallaiEdmondsD [Finite V]
    (hx : (x : V) ∈ G.gallaiEdmondsD) :
    Odd (((⊤ : G.Subgraph).deleteVerts G.gallaiEdmondsA).coe.connectedComponentMk
      x).supp.ncard := by
  have h := ((G.induce G.gallaiEdmondsD).connectedComponentMk
    ⟨(x : V), hx⟩).isFactorCriticalOn_image_val_supp_gallaiEdmondsD.odd_ncard (toFinite _)
  rwa [← image_val_supp_mk_of_mem_gallaiEdmondsD x hx,
    ncard_image_of_injective _ Subtype.val_injective] at h

/-- The component in `G − A(G)` of a vertex of `C(G)` is even. -/
private lemma even_ncard_supp_mk_of_mem_gallaiEdmondsC [Finite V]
    (hx : (x : V) ∈ G.gallaiEdmondsC) :
    Even (((⊤ : G.Subgraph).deleteVerts G.gallaiEdmondsA).coe.connectedComponentMk
      x).supp.ncard := by
  have h := ((G.induce G.gallaiEdmondsC).connectedComponentMk
    ⟨(x : V), hx⟩).even_ncard_supp_gallaiEdmondsC
  rwa [← ncard_image_of_injective _ Subtype.val_injective,
    ← image_val_supp_mk_of_mem_gallaiEdmondsC x hx,
    ncard_image_of_injective _ Subtype.val_injective] at h

end Mk

/-! ### Odd and even components of `G − A(G)` -/

variable [Finite V]

/-- **The odd components of `G − A(G)`.** On a finite vertex type, the odd components of the graph
left when `A(G)` is deleted are exactly the components of the subgraph induced on `D(G)`: the two
families of vertex sets coincide. -/
theorem image_supp_oddComponents_deleteVerts_gallaiEdmondsA :
    (fun c ↦ Subtype.val '' c.supp) ''
        ((⊤ : G.Subgraph).deleteVerts G.gallaiEdmondsA).coe.oddComponents =
      range fun c : (G.induce G.gallaiEdmondsD).ConnectedComponent ↦ Subtype.val '' c.supp := by
  ext S
  constructor
  · rintro ⟨c, hc, rfl⟩
    induction c using ConnectedComponent.ind with | h x => ?_
    by_cases hxD : (x : V) ∈ G.gallaiEdmondsD
    · exact ⟨_, (image_val_supp_mk_of_mem_gallaiEdmondsD x hxD).symm⟩
    -- Otherwise the component lies in `C(G)`, so it is even.
    exact absurd hc (Nat.not_odd_iff_even.mpr <| even_ncard_supp_mk_of_mem_gallaiEdmondsC x
      (mem_gallaiEdmondsC_of_notMem_gallaiEdmondsD x hxD))
  · rintro ⟨c, rfl⟩
    induction c using ConnectedComponent.ind with | h x => ?_
    let y : ((⊤ : G.Subgraph).deleteVerts G.gallaiEdmondsA).verts :=
      ⟨x, gallaiEdmondsD_subset_verts_deleteVerts x.property⟩
    exact ⟨_, odd_ncard_supp_mk_of_mem_gallaiEdmondsD y x.property,
      image_val_supp_mk_of_mem_gallaiEdmondsD y x.property⟩

/-- **The even components of `G − A(G)`.** On a finite vertex type, the components of the graph
left when `A(G)` is deleted that are not odd are exactly the components of the subgraph induced on
`C(G)`: the two families of vertex sets coincide. -/
theorem image_supp_compl_oddComponents_deleteVerts_gallaiEdmondsA :
    (fun c ↦ Subtype.val '' c.supp) ''
        ((⊤ : G.Subgraph).deleteVerts G.gallaiEdmondsA).coe.oddComponentsᶜ =
      range fun c : (G.induce G.gallaiEdmondsC).ConnectedComponent ↦ Subtype.val '' c.supp := by
  ext S
  constructor
  · rintro ⟨c, hc, rfl⟩
    induction c using ConnectedComponent.ind with | h x => ?_
    by_cases hxD : (x : V) ∈ G.gallaiEdmondsD
    -- A component meeting `D(G)` is odd.
    · exact absurd (odd_ncard_supp_mk_of_mem_gallaiEdmondsD x hxD) hc
    exact ⟨_, (image_val_supp_mk_of_mem_gallaiEdmondsC x
      (mem_gallaiEdmondsC_of_notMem_gallaiEdmondsD x hxD)).symm⟩
  · rintro ⟨c, rfl⟩
    induction c using ConnectedComponent.ind with | h x => ?_
    let y : ((⊤ : G.Subgraph).deleteVerts G.gallaiEdmondsA).verts :=
      ⟨x, gallaiEdmondsC_subset_verts_deleteVerts x.property⟩
    exact ⟨_, Nat.not_odd_iff_even.mpr (even_ncard_supp_mk_of_mem_gallaiEdmondsC y x.property),
      image_val_supp_mk_of_mem_gallaiEdmondsC y x.property⟩

/-- On a finite vertex type, the number `o(G − A(G))` of odd components left when `A(G)` is
deleted is the number of components of the subgraph induced on `D(G)`. -/
theorem numOddComponents_gallaiEdmondsA (G : SimpleGraph V) :
    G.numOddComponents G.gallaiEdmondsA =
      Nat.card (G.induce G.gallaiEdmondsD).ConnectedComponent := by
  have hinj {s : Set V} (H : SimpleGraph s) :
      Function.Injective fun c : H.ConnectedComponent ↦ Subtype.val '' c.supp :=
    (image_injective.mpr Subtype.val_injective).comp ConnectedComponent.supp_injective
  rw [numOddComponents_def, ← ncard_image_of_injective _ (hinj _),
    image_supp_oddComponents_deleteVerts_gallaiEdmondsA, ncard_range_of_injective (hinj _)]

end SimpleGraph
