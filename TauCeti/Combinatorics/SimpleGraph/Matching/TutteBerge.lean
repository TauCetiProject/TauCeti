/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Tutte
public import TauCeti.Combinatorics.SimpleGraph.Matching.Basic

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Lattice
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Finite
import TauCeti.Combinatorics.SimpleGraph.Join

/-!
# The Tutte–Berge formula

For a set `U` of vertices of a simple graph `G`, write `o(G − U)` for the number of connected
components of odd size of the graph left when `U` is deleted, counted as in Mathlib's
`SimpleGraph.IsTutteViolator`. Each such component must either send a matching edge into `U` or
contain an unmatched vertex, so every matching leaves at least `o(G − U) − |U|` vertices unmatched.
The Tutte–Berge formula says that this bound is attained: on a finite vertex type with `n`
vertices, the matching number `ν(G)` satisfies `2 ν(G) + o(G − U) ≤ n + |U|` for every `U`, with
equality for some `U`. Mathlib's Tutte theorem `SimpleGraph.tutte` is the case `2 ν(G) = n`.

Both halves are deduced from Mathlib's Tutte theorem applied to the join
(`SimpleGraph.join`) of `G` with a complete graph on a finite type `W` of new vertices, each
adjacent to every other vertex. Deleting all new vertices and a set `U` of old ones from the join
leaves `G − U`.

* A matching `M` of `G` extends to a perfect matching of the join with a complete graph on the
  vertices that `M` misses, so the necessity half of Tutte's theorem bounds `o(G − U)`.
* If `d` is the largest value of `o(G − U) − |U|`, the join with a complete graph on `d` vertices
  satisfies Tutte's condition: deleting a set that misses a new vertex leaves a connected graph.
  A perfect matching of it restricts to a matching of `G` missing at most `d` vertices.

## Main definitions

* `SimpleGraph.numOddComponents G U`: the number `o(G − U)` of odd components of `G − U`.

## Main results

* `SimpleGraph.even_card_add_ncard_add_numOddComponents`: `n + |U| + o(G − U)` is even.
* `SimpleGraph.exists_finset_oddComponents`: the vertex sets of the odd components of `G − U`
  are `o(G − U)` pairwise disjoint finsets of odd size, and an edge leaving one of them ends in
  `U`.
* `SimpleGraph.numOddComponents_deleteIncidenceSet_sdiff_singleton`: putting a deleted vertex back
  without its edges adds one odd component.
* `SimpleGraph.Subgraph.IsMatching.ncard_verts_add_numOddComponents_le`: a matching `M` of a finite
  graph satisfies `|V(M)| + o(G − U) ≤ n + |U|`.
* `SimpleGraph.two_mul_matchingNum_add_numOddComponents_le`: `2 ν(G) + o(G − U) ≤ n + |U|` in `ℕ∞`.
* `SimpleGraph.exists_two_mul_matchingNum_add_numOddComponents_eq`: the **Tutte–Berge formula**,
  some `U` attains `2 ν(G) + o(G − U) = n + |U|`.

## References

* C. Berge, *Sur le couplage maximum d'un graphe*, C. R. Acad. Sci. Paris 247 (1958).
* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes (2017), Theorem 5.1 and
  its proof, p. 78, which derives the formula from Tutte's theorem by adding new vertices adjacent
  to all vertices.
-/

public section

open Function Set

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V}

/-! ### Odd components after deleting vertices -/

/-- The number of connected components of odd size left when the vertices of `U` are deleted from
`G`, counted as in `SimpleGraph.IsTutteViolator`. -/
noncomputable def numOddComponents (G : SimpleGraph V) (U : Set V) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard

/-- Unfolding lemma for `SimpleGraph.numOddComponents`. -/
theorem numOddComponents_def (G : SimpleGraph V) (U : Set V) :
    G.numOddComponents U = ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard :=
  (rfl)

/-- A set `U` is a Tutte violator exactly when `G − U` has more than `|U|` odd components. -/
theorem isTutteViolator_iff_ncard_lt_numOddComponents {U : Set V} :
    G.IsTutteViolator U ↔ U.ncard < G.numOddComponents U :=
  Iff.rfl

/-- Deleting no vertex leaves the odd components of `G` itself. -/
@[simp]
theorem numOddComponents_empty : G.numOddComponents ∅ = G.oddComponents.ncard := by
  rw [numOddComponents_def, Subgraph.deleteVerts_empty]
  exact Subgraph.topIso.ncard_oddComponents_eq

/-- Deleting every vertex leaves no component. -/
@[simp]
theorem numOddComponents_univ : G.numOddComponents univ = 0 := by
  have : IsEmpty ((⊤ : G.Subgraph).deleteVerts univ).verts := by simp
  simp [numOddComponents_def, Set.eq_empty_of_isEmpty]

/-- The number of odd components of `G − U` has the parity of `n + |U|`. -/
theorem even_card_add_ncard_add_numOddComponents [Finite V] (U : Set V) :
    Even (Nat.card V + U.ncard + G.numOddComponents U) := by
  have h := odd_ncard_oddComponents ((⊤ : G.Subgraph).deleteVerts U).coe
  rw [← numOddComponents_def, Nat.card_coe_set_eq, Subgraph.deleteVerts_verts,
    Subgraph.verts_top, ← compl_eq_univ_sdiff] at h
  rw [← ncard_add_ncard_compl U]
  grind

/-- Every edge of `G` leaving a connected component of `G − U` ends in `U`. -/
private theorem mem_of_mem_image_val_supp_of_adj {U : Set V}
    {c : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent} {x y : V}
    (hx : x ∈ Subtype.val '' c.supp) (hy : y ∉ Subtype.val '' c.supp) (hxy : G.Adj x y) :
    y ∈ U := by
  by_contra hyU
  obtain ⟨⟨x', hx'H⟩, hx'c, rfl⟩ := hx
  have hx'U : x' ∉ U := by
    simpa only [Subgraph.deleteVerts_verts, Subgraph.verts_top, mem_sdiff, mem_univ, true_and]
      using hx'H
  have hyH : y ∈ ((⊤ : G.Subgraph).deleteVerts U).verts := by
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, mem_sdiff, mem_univ, true_and]
    exact hyU
  have hadj : ((⊤ : G.Subgraph).deleteVerts U).coe.Adj ⟨x', hx'H⟩ ⟨y, hyH⟩ := by
    rw [Subgraph.coe_adj, Subgraph.deleteVerts_adj]
    exact ⟨by simp, hx'U, by simp, hyU, Subgraph.top_adj.2 hxy⟩
  have hyc : ⟨y, hyH⟩ ∈ c.supp := by
    rw [ConnectedComponent.mem_supp_iff, ← ConnectedComponent.eq.2 hadj.reachable,
      ← ConnectedComponent.mem_supp_iff]
    exact hx'c
  exact hy ⟨⟨y, hyH⟩, hyc, rfl⟩

/-- The vertex sets of the odd components of `G − U`: there are `o(G − U)` of them, they are
pairwise disjoint and of odd size, and every edge of `G` leaving one of them ends in `U`. -/
theorem exists_finset_oddComponents (G : SimpleGraph V) (U : Set V) :
    ∃ O : Finset (Finset V), O.card = G.numOddComponents U ∧
      (O : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ S ∈ O, Odd S.card ∧ ∀ x y, x ∈ S → y ∉ S → G.Adj x y → y ∈ U := by
  classical
  set H := (⊤ : G.Subgraph).deleteVerts U
  by_cases hfin : H.coe.oddComponents.Finite
  · have hsuppFin (c : H.coe.ConnectedComponent) (hc : c ∈ H.coe.oddComponents) :
        (Subtype.val '' c.supp).Finite :=
      (Set.finite_of_ncard_ne_zero hc.pos.ne').image Subtype.val
    let S : H.coe.ConnectedComponent → Finset V := fun c ↦
      if hc : c ∈ H.coe.oddComponents then (hsuppFin c hc).toFinset else ∅
    have hmemS {c : H.coe.ConnectedComponent} (hc : c ∈ H.coe.oddComponents) {v : V} :
        v ∈ S c ↔ v ∈ Subtype.val '' c.supp := by
      dsimp only [S]
      rw [dite_eq_left hc, Set.Finite.mem_toFinset]
    have hdisj {c d : H.coe.ConnectedComponent} (hc : c ∈ H.coe.oddComponents)
        (hd : d ∈ H.coe.oddComponents) (h : c ≠ d) : Disjoint (S c) (S d) :=
      Finset.disjoint_left.2 fun _ hxc hxd ↦
        h (ConnectedComponent.eq_of_mem_image_val_supp ((hmemS hc).1 hxc) ((hmemS hd).1 hxd))
    have hinj : Set.InjOn S hfin.toFinset := fun c hc d hd h ↦ by
      have hc' : c ∈ H.coe.oddComponents := hfin.mem_toFinset.1 hc
      have hd' : d ∈ H.coe.oddComponents := hfin.mem_toFinset.1 hd
      obtain ⟨v, hv⟩ := c.nonempty_supp
      have hvc : (v : V) ∈ S c := (hmemS hc').2 ⟨v, hv, rfl⟩
      exact ConnectedComponent.eq_of_mem_image_val_supp ((hmemS hc').1 hvc)
        ((hmemS hd').1 (h ▸ hvc))
    refine ⟨hfin.toFinset.image S, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hinj, numOddComponents_def,
        Set.ncard_eq_toFinset_card _ hfin]
    · rintro _ hA _ hB hAB
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hB
      exact hdisj (hfin.mem_toFinset.1 hc) (hfin.mem_toFinset.1 hd) fun h ↦ hAB (h ▸ rfl)
    rintro _ hA
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hA
    have hc' : c ∈ H.coe.oddComponents := hfin.mem_toFinset.1 hc
    refine ⟨?_, fun x y hx hy hxy ↦
      mem_of_mem_image_val_supp_of_adj ((hmemS hc').1 hx) (mt (hmemS hc').2 hy) hxy⟩
    have hcoe : (S c : Set V) = Subtype.val '' c.supp := by ext; simp [hmemS hc']
    rw [← Set.ncard_coe_finset, hcoe, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hc'
  · refine ⟨∅, ?_, by simp, by simp⟩
    rw [numOddComponents_def, Set.Infinite.ncard hfin, Finset.card_empty]

/-- Putting a deleted vertex `a ∈ U` back without its edges adds one odd component: the components
of `(G − a) − (U \ {a})`, where `G − a` keeps `a` as an isolated vertex, are those of `G − U`
together with `{a}`. -/
theorem numOddComponents_deleteIncidenceSet_sdiff_singleton [Finite V] {U : Set V} {a : V}
    (ha : a ∈ U) :
    (G.deleteIncidenceSet a).numOddComponents (U \ {a}) = G.numOddComponents U + 1 := by
  set X := ((⊤ : G.Subgraph).deleteVerts U).coe
  set X' := ((⊤ : (G.deleteIncidenceSet a).Subgraph).deleteVerts (U \ {a})).coe
  have hsub : ((⊤ : G.Subgraph).deleteVerts U).verts ⊆
      ((⊤ : (G.deleteIncidenceSet a).Subgraph).deleteVerts (U \ {a})).verts := by
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top]
    exact sdiff_subset_sdiff_right sdiff_subset
  have hne (x : ((⊤ : G.Subgraph).deleteVerts U).verts) : (x : V) ≠ a := by
    have := x.property
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, mem_sdiff, mem_univ,
      true_and] at this
    exact fun h ↦ this (h ▸ ha)
  -- `G − U` embeds into `(G − a) − (U \ {a})`, missing only the isolated vertex `a`.
  let f : X ↪g X' :=
    { toFun := inclusion hsub
      inj' := inclusion_injective hsub
      map_rel_iff' {x y} := by
        have hx : (x : V) ∉ U := by simpa using x.property
        have hy : (y : V) ∉ U := by simpa using y.property
        simp [X, X', deleteIncidenceSet_adj, hx, hy, hne x, hne y] }
  let w : ((⊤ : (G.deleteIncidenceSet a).Subgraph).deleteVerts (U \ {a})).verts :=
    ⟨a, by simp⟩
  have h := f.encard_oddComponents_add_one_eq (w := w)
    (fun x hx ↦ by simp [X', w, deleteIncidenceSet_adj] at hx)
    (fun x ↦ ⟨fun ⟨y, hy⟩ h ↦ hne y (by simpa [f, w] using congrArg Subtype.val (hy.trans h)),
      fun hx ↦
      ⟨⟨x, by
        have := x.property
        simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, mem_sdiff, mem_univ, true_and,
          mem_singleton_iff, not_and, not_not] at this ⊢
        exact fun h ↦ hx (Subtype.ext (this h))⟩, rfl⟩⟩)
  rw [numOddComponents_def, numOddComponents_def]
  rw [← (toFinite X.oddComponents).cast_ncard_eq, ← (toFinite X'.oddComponents).cast_ncard_eq]
    at h
  exact_mod_cast h.symm

/-! ### Joining a complete graph -/

/-- Deleting all new vertices and a set `U` of old ones from the join leaves `G − U`. -/
private lemma numOddComponents_join_top (U : Set V) :
    (G.join (⊤ : SimpleGraph W)).numOddComponents (.inl '' U ∪ range .inr) =
      G.numOddComponents U := by
  let φ : ((⊤ : G.Subgraph).deleteVerts U).verts →
      ((⊤ : (G.join (⊤ : SimpleGraph W)).Subgraph).deleteVerts (.inl '' U ∪ range .inr)).verts :=
    fun x ↦ ⟨.inl x, by simpa using x.property⟩
  have hφ : Bijective φ := by
    refine ⟨fun x y h ↦ Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_ | w, hp⟩
    · exact ⟨⟨_, by simpa using hp⟩, rfl⟩
    · simp at hp
  exact (Iso.ncard_oddComponents_eq ⟨Equiv.ofBijective φ hφ, by simp [φ]⟩).symm

/-- The set of all new vertices and a set `U` of old ones has `|U| + |W|` elements. -/
private lemma ncard_image_inl_union_range_inr [Finite V] [Finite W] (U : Set V) :
    (.inl '' U ∪ range (.inr : W → V ⊕ W)).ncard = U.ncard + Nat.card W := by
  rw [ncard_union_eq (isCompl_range_inl_range_inr.disjoint.mono_left (image_subset_range _ _)),
    ncard_image_of_injective _ Sum.inl_injective, ncard_range_of_injective Sum.inr_injective]

/-- Matching every vertex missed by a matching `M` of `G` to its own new vertex extends `M` to a
perfect matching of the join with a complete graph on the missed vertices. -/
private lemma exists_isPerfectMatching_join_top {M : G.Subgraph} (hM : M.IsMatching) :
    ∃ M' : (G.join (⊤ : SimpleGraph ↥(M.vertsᶜ))).Subgraph, M'.IsPerfectMatching := by
  let f : G →g G.join (⊤ : SimpleGraph ↥(M.vertsᶜ)) := ⟨.inl, fun h ↦ by simpa⟩
  let e : (.inl '' M.vertsᶜ : Set (V ⊕ ↥(M.vertsᶜ))) ≃
      range (.inr : ↥(M.vertsᶜ) → V ⊕ ↥(M.vertsᶜ)) :=
    (Equiv.Set.image _ _ Sum.inl_injective).symm.trans (Equiv.ofInjective _ Sum.inr_injective)
  have hdisj : Disjoint (.inl '' M.vertsᶜ : Set (V ⊕ ↥(M.vertsᶜ))) (range .inr) :=
    isCompl_range_inl_range_inr.disjoint.mono_left (image_subset_range _ _)
  obtain ⟨M₂, hM₂v, hM₂⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hdisj e
    fun v ↦ by
      obtain ⟨x, -, hx⟩ := v.property
      obtain ⟨w, hw⟩ := (e v).property
      rw [← hx, ← hw]
      exact join_adj_inl_inr (G := G) (H := ⊤)
  have hM₁ : (M.map f).IsMatching := hM.map f Sum.inl_injective
  refine ⟨M.map f ⊔ M₂, hM₁.sup hM₂ ?_, ?_⟩
  · rw [hM₁.support_eq_verts, hM₂.support_eq_verts, hM₂v, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ (⟨y, hy, hyx⟩ | ⟨w, hw⟩)
    · exact hy (Sum.inl_injective hyx ▸ hx)
    · exact Sum.inr_ne_inl hw
  · rw [Subgraph.isSpanning_iff, Subgraph.verts_sup, hM₂v, eq_univ_iff_forall]
    rintro (x | w)
    · by_cases hx : x ∈ M.verts
      · exact .inl ⟨x, hx, rfl⟩
      · exact .inr (.inl ⟨x, hx, rfl⟩)
    · exact .inr (.inr ⟨w, rfl⟩)

/-- A perfect matching of the join restricts to a matching of `G` that misses at most `|W|`
vertices. -/
private lemma exists_isMatching_of_isPerfectMatching_join_top [Finite W]
    {M' : (G.join (⊤ : SimpleGraph W)).Subgraph} (hM' : M'.IsPerfectMatching) :
    ∃ M : G.Subgraph, M.IsMatching ∧ Nat.card ↥(M.vertsᶜ) ≤ Nat.card W := by
  let M : G.Subgraph :=
    { verts := {x | ∃ y, M'.Adj (.inl x) (.inl y)}
      Adj x y := M'.Adj (.inl x) (.inl y)
      adj_sub h := by simpa using M'.adj_sub h
      edge_vert h := ⟨_, h⟩
      symm := ⟨fun _ _ h ↦ h.symm⟩ }
  refine ⟨M, fun x ⟨y, hy⟩ ↦ ⟨y, hy, fun z hz ↦ Sum.inl_injective (hM'.1.eq_of_adj_left hz hy)⟩,
    ?_⟩
  have h : ∀ x : ↥(M.vertsᶜ), ∃ w, M'.Adj (.inl x) (.inr w) := by
    rintro ⟨x, hx⟩
    obtain ⟨_ | w, hw, -⟩ := hM'.1 (hM'.2 (.inl x))
    · exact absurd ⟨_, hw⟩ hx
    · exact ⟨w, hw⟩
  choose g hg using h
  refine Nat.card_le_card_of_injective g fun x x' hxx' ↦ Subtype.ext (Sum.inl_injective (β := W) ?_)
  exact hM'.1.eq_of_adj_right (hg x) (hxx' ▸ hg x')

/-- If deleting any set `U` of vertices of `G` leaves at most `|U| + |W|` odd components and
`|V| + |W|` is even, then no set of vertices of the join is a Tutte violator. -/
private lemma not_isTutteViolator_join_top [Finite V] [Finite W]
    (hpar : Even (Nat.card V + Nat.card W))
    (hU : ∀ U : Set V, G.numOddComponents U ≤ U.ncard + Nat.card W) (S : Set (V ⊕ W)) :
    ¬(G.join (⊤ : SimpleGraph W)).IsTutteViolator S := by
  rw [isTutteViolator_iff_ncard_lt_numOddComponents, not_lt]
  by_cases h : range .inr ⊆ S
  · have hS : S = .inl '' (.inl ⁻¹' S) ∪ range .inr := by
      ext (x | w)
      · simp
      · simpa using h ⟨w, rfl⟩
    rw [hS, numOddComponents_join_top, ncard_image_inl_union_range_inr]
    exact hU _
  · obtain ⟨_, ⟨w, rfl⟩, hw⟩ := not_subset.1 h
    set H := ((⊤ : (G.join (⊤ : SimpleGraph W)).Subgraph).deleteVerts S).coe
    let c : ((⊤ : (G.join (⊤ : SimpleGraph W)).Subgraph).deleteVerts S).verts :=
      ⟨.inr w, by simpa using hw⟩
    have hc : ∀ a, H.Reachable a c := by
      rintro ⟨a, ha⟩
      by_cases hac : a = .inr w
      · subst hac
        rfl
      · refine Adj.reachable ?_
        simp only [H, c, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj]
        simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, mem_sdiff, mem_univ,
          true_and] at ha
        refine ⟨trivial, ha, trivial, hw, ?_⟩
        rcases a with x | w'
        · exact join_adj_inl_inr
        · simpa [eq_comm] using hac
    have hpre : H.Preconnected := fun a b ↦ (hc a).trans (hc b).symm
    have hle : (G.join (⊤ : SimpleGraph W)).numOddComponents S ≤ 1 := by
      have := hpre.subsingleton_connectedComponent
      rw [numOddComponents_def]
      exact ncard_le_one_of_subsingleton _
    have hev := (G.join (⊤ : SimpleGraph W)).even_card_add_ncard_add_numOddComponents S
    rw [Nat.card_sum] at hev
    rw [Nat.even_iff] at hev hpar
    omega

/-! ### The Tutte–Berge formula -/

/-- **Odd components force unmatched vertices.** For every matching `M` of a finite graph and every
set `U` of vertices, `|V(M)| + o(G − U) ≤ n + |U|`: at least `o(G − U) − |U|` vertices are left
unmatched. -/
theorem Subgraph.IsMatching.ncard_verts_add_numOddComponents_le [Finite V] {M : G.Subgraph}
    (hM : M.IsMatching) (U : Set V) :
    M.verts.ncard + G.numOddComponents U ≤ Nat.card V + U.ncard := by
  obtain ⟨M', hM'⟩ := exists_isPerfectMatching_join_top hM
  have h := not_isTutteViolator_of_isPerfectMatching hM' (.inl '' U ∪ range .inr)
  rw [isTutteViolator_iff_ncard_lt_numOddComponents, not_lt, numOddComponents_join_top,
    ncard_image_inl_union_range_inr, Nat.card_coe_set_eq] at h
  have := ncard_add_ncard_compl M.verts
  omega

/-- **The easy half of the Tutte–Berge formula.** For every set `U` of vertices,
`2 ν(G) + o(G − U) ≤ n + |U|`. On an infinite vertex type the right-hand side is `⊤`. -/
theorem two_mul_matchingNum_add_numOddComponents_le (U : Set V) :
    2 * G.matchingNum + G.numOddComponents U ≤ ENat.card V + U.encard := by
  cases finite_or_infinite V
  · obtain ⟨M, hM, hMeq⟩ := G.matchingNum_exists matchingNum_ne_top_of_finite
    rw [← hMeq, ← hM.encard_verts, ← (toFinite _).cast_ncard_eq, ← (toFinite U).cast_ncard_eq,
      ENat.card_eq_coe_natCard]
    exact_mod_cast hM.ncard_verts_add_numOddComponents_le U
  · simp [ENat.card_eq_top_of_infinite]

/-- **The Tutte–Berge formula.** On a finite vertex type some set `U` of vertices satisfies
`2 ν(G) + o(G − U) = n + |U|`, so that `ν(G)` is the least value of `(n + |U| − o(G − U)) / 2`. -/
theorem exists_two_mul_matchingNum_add_numOddComponents_eq [Finite V] :
    ∃ U : Set V, 2 * G.matchingNum + G.numOddComponents U = ENat.card V + U.encard := by
  -- A set `U` maximizing `o(G − U) − |U|`, written without subtraction.
  obtain ⟨U, hU⟩ := Finite.exists_max fun U : Set V ↦ G.numOddComponents U + Uᶜ.ncard
  have hn (U' : Set V) := ncard_add_ncard_compl U'
  set d := G.numOddComponents U - U.ncard
  have hd : U.ncard + d = G.numOddComponents U := by
    have := hn U
    have := hU ∅
    simp only [compl_empty, ncard_univ] at this
    omega
  have hle (U' : Set V) : G.numOddComponents U' ≤ U'.ncard + Nat.card (Fin d) := by
    have := hU U'
    have := hn U'
    have := hn U
    rw [Nat.card_fin]
    omega
  have hpar : Even (Nat.card V + Nat.card (Fin d)) := by
    have := G.even_card_add_ncard_add_numOddComponents U
    rw [Nat.card_fin, Nat.even_iff]
    rw [Nat.even_iff] at this
    omega
  obtain ⟨M', hM'⟩ := tutte.2 (not_isTutteViolator_join_top hpar hle)
  obtain ⟨M, hM, hMc⟩ := exists_isMatching_of_isPerfectMatching_join_top hM'
  refine ⟨U, le_antisymm (G.two_mul_matchingNum_add_numOddComponents_le U) ?_⟩
  rw [Nat.card_coe_set_eq, Nat.card_fin] at hMc
  have hcount : Nat.card V + U.ncard ≤ M.verts.ncard + G.numOddComponents U := by
    have := hn M.verts
    omega
  calc ENat.card V + U.encard = ((Nat.card V + U.ncard : ℕ) : ℕ∞) := by
        rw [ENat.card_eq_coe_natCard, ← (toFinite U).cast_ncard_eq, Nat.cast_add]
    _ ≤ ((M.verts.ncard + G.numOddComponents U : ℕ) : ℕ∞) := by exact_mod_cast hcount
    _ = M.verts.encard + G.numOddComponents U := by
        rw [Nat.cast_add, (toFinite _).cast_ncard_eq]
    _ ≤ 2 * G.matchingNum + G.numOddComponents U := by
        rw [hM.encard_verts]
        gcongr
        exact hM.encard_edgeSet_le_matchingNum

end SimpleGraph
