/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.Combinatorics.SimpleGraph.Copy
import TauCeti.Data.Set.Card

/-!
# Edge reconstruction and Kelly's lemma for edges

Two graphs `G` and `H` on the same vertex type are *edge-hypomorphic* when some bijection `θ` from
the edges of `G` onto the edges of `H` makes every edge-deleted subgraph `G.deleteEdges {e}`
isomorphic to `H.deleteEdges {θ e}`; that is, the multisets of isomorphism classes of their
edge-deleted subgraphs agree. A graph is *edge-reconstructible* when every graph edge-hypomorphic
to it is isomorphic to it. Deleting an edge keeps every vertex, so both graphs live on the same
vertex type and isolated vertices are seen by every edge-deleted subgraph.

A copy of a graph `F` in `G` has as many edges as `F`, and it survives in `G.deleteEdges {e}`
exactly when `e` is not one of them. Summing over the edges of `G`, the copies of `F` in the
edge-deleted subgraphs of `G` number `e(G) - e(F)` times the copies of `F` in `G`, for labelled
copies (injective homomorphisms, `SimpleGraph.labelledCopyCount`) and unlabelled ones (subgraphs
isomorphic to `F`, `SimpleGraph.copyCount`) alike. The identity needs no hypothesis: when
`e(F) ≥ e(G)` both sides vanish. It is the counting identity behind *Kelly's lemma for edges*:
edge-hypomorphic graphs have isomorphic edge-deleted subgraphs, matched by `θ`, so the sums agree
and they contain equally many copies of every graph with fewer edges.

Isomorphic graphs are edge-hypomorphic, so an edge-reconstructible graph is edge-hypomorphic to
exactly the graphs isomorphic to it. Edge-hypomorphic graphs have equally many edges. Any two
graphs on the same vertex type with one edge each are isomorphic, so graphs with at most one edge
are edge-reconstructible, and any two graphs with two edges each are edge-hypomorphic. In
particular the path `0 - 1 - 2` together with the isolated vertex `3`, and the two disjoint edges
`01` and `23`, are edge-hypomorphic graphs on `Fin 4` that are not isomorphic, so the first is not
edge-reconstructible.

## Main definitions

* `SimpleGraph.IsEdgeHypomorphic G H`: some bijection `θ` from the edges of `G` onto those of `H`
  makes `G.deleteEdges {e}` and `H.deleteEdges {θ e}` isomorphic for every edge `e` of `G`.
* `SimpleGraph.IsEdgeReconstructible G`: every graph edge-hypomorphic to `G` is isomorphic to `G`.

## Main results

* `SimpleGraph.Iso.isEdgeHypomorphic`: isomorphic graphs are edge-hypomorphic, and
  `SimpleGraph.IsEdgeReconstructible.isEdgeHypomorphic_iff`: a graph `H` is edge-hypomorphic to an
  edge-reconstructible graph `G` exactly when it is isomorphic to `G`.
* `SimpleGraph.sum_labelledCopyCount_deleteEdges` and `SimpleGraph.sum_copyCount_deleteEdges`:
  the sum over the edges `e` of `G` of the copies of `F` in `G.deleteEdges {e}` is
  `(e(G) - e(F))` times the copies of `F` in `G`.
* `SimpleGraph.IsEdgeHypomorphic.ncard_edgeSet_eq`: edge-hypomorphic graphs have equally many
  edges.
* `SimpleGraph.isEdgeReconstructible_bot` and
  `SimpleGraph.isEdgeReconstructible_of_ncard_edgeSet_eq_one`: graphs with no edge and with one
  edge are edge-reconstructible; `SimpleGraph.nonempty_iso_of_ncard_edgeSet_eq_one`: any two
  graphs with one edge each are isomorphic.
* `SimpleGraph.isEdgeHypomorphic_of_ncard_edgeSet_eq_two`: any two graphs with two edges each are
  edge-hypomorphic, and `SimpleGraph.not_isEdgeReconstructible_fromEdgeSet_fin_four`: the path on
  three vertices together with an isolated vertex is not edge-reconstructible.

## References

* J. A. Bondy, U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer, 2008,
  §2.7, Lemma 2.24 and Exercise 2.7.13(a).
-/

public section

open Finset

namespace SimpleGraph

variable {V W : Type*}

/-! ### Edge hypomorphism and edge reconstructibility -/

section Definitions

variable {G H K : SimpleGraph V}

/-- Two graphs `G` and `H` on the same vertex type are *edge-hypomorphic* when some map
`θ : Sym2 V → Sym2 V` is a bijection from the edges of `G` onto the edges of `H` such that, for
every edge `e` of `G`, deleting `e` from `G` and `θ e` from `H` leaves isomorphic graphs. -/
def IsEdgeHypomorphic (G H : SimpleGraph V) : Prop :=
  ∃ θ : Sym2 V → Sym2 V, Set.BijOn θ G.edgeSet H.edgeSet ∧
    ∀ e ∈ G.edgeSet, Nonempty (G.deleteEdges {e} ≃g H.deleteEdges {θ e})

/-- A graph is *edge-reconstructible* when every graph on the same vertex type that is
edge-hypomorphic to it is isomorphic to it. -/
def IsEdgeReconstructible (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, G.IsEdgeHypomorphic H → Nonempty (G ≃g H)

theorem isEdgeHypomorphic_iff : G.IsEdgeHypomorphic H ↔
    ∃ θ : Sym2 V → Sym2 V, Set.BijOn θ G.edgeSet H.edgeSet ∧
      ∀ e ∈ G.edgeSet, Nonempty (G.deleteEdges {e} ≃g H.deleteEdges {θ e}) :=
  Iff.rfl

theorem isEdgeReconstructible_iff :
    G.IsEdgeReconstructible ↔ ∀ H : SimpleGraph V, G.IsEdgeHypomorphic H → Nonempty (G ≃g H) :=
  Iff.rfl

/-- An edge-reconstructible graph is isomorphic to every graph edge-hypomorphic to it. -/
theorem IsEdgeReconstructible.nonempty_iso (hG : G.IsEdgeReconstructible)
    (h : G.IsEdgeHypomorphic H) : Nonempty (G ≃g H) :=
  hG H h

@[refl]
theorem IsEdgeHypomorphic.refl (G : SimpleGraph V) : G.IsEdgeHypomorphic G :=
  ⟨id, Set.bijOn_id _, fun _ _ => ⟨Iso.refl⟩⟩

theorem IsEdgeHypomorphic.rfl : G.IsEdgeHypomorphic G :=
  IsEdgeHypomorphic.refl G

theorem IsEdgeHypomorphic.symm (h : G.IsEdgeHypomorphic H) : H.IsEdgeHypomorphic G := by
  classical
  obtain ⟨θ, hθ, hiso⟩ := h
  let ψ : Sym2 V → Sym2 V := fun e' =>
    if he' : e' ∈ H.edgeSet then (hθ.equiv _).symm ⟨e', he'⟩ else e'
  have hψ (e' : Sym2 V) (he' : e' ∈ H.edgeSet) :
      ψ e' ∈ G.edgeSet ∧ θ (ψ e') = e' := by
    simp only [ψ, he', ↓reduceDIte]
    exact ⟨Subtype.prop _, congrArg Subtype.val ((hθ.equiv _).apply_symm_apply ⟨e', he'⟩)⟩
  refine ⟨ψ, ?_, fun e' he' => ?_⟩
  · refine ⟨fun e' he' => (hψ e' he').1, fun a ha b hb hab => ?_, fun e he => ?_⟩
    · rw [← (hψ a ha).2, ← (hψ b hb).2, hab]
    · refine ⟨θ e, hθ.mapsTo he, hθ.injOn (hψ _ (hθ.mapsTo he)).1 he (hψ _ (hθ.mapsTo he)).2⟩
  · obtain ⟨hmem, hθψ⟩ := hψ e' he'
    obtain ⟨i⟩ := hiso _ hmem
    rw [hθψ] at i
    exact ⟨i.symm⟩

theorem isEdgeHypomorphic_comm : G.IsEdgeHypomorphic H ↔ H.IsEdgeHypomorphic G :=
  ⟨IsEdgeHypomorphic.symm, IsEdgeHypomorphic.symm⟩

theorem IsEdgeHypomorphic.trans (hGH : G.IsEdgeHypomorphic H) (hHK : H.IsEdgeHypomorphic K) :
    G.IsEdgeHypomorphic K := by
  obtain ⟨θ, hθ, hGH⟩ := hGH
  obtain ⟨ψ, hψ, hHK⟩ := hHK
  refine ⟨ψ ∘ θ, hψ.comp hθ, fun e he => ?_⟩
  obtain ⟨i⟩ := hGH e he
  obtain ⟨j⟩ := hHK (θ e) (hθ.mapsTo he)
  exact ⟨i.trans j⟩

/-- Isomorphic graphs are edge-hypomorphic: an isomorphism `i` carries each edge `e` to the edge
`Sym2.map i e`, and restricts to an isomorphism between the graphs with these edges deleted. -/
theorem Iso.isEdgeHypomorphic (i : G ≃g H) : G.IsEdgeHypomorphic H := by
  refine ⟨Sym2.map i, ⟨fun e he => i.map_mem_edgeSet_iff.2 he,
    (Sym2.map.injective i.injective).injOn, fun e he => ⟨Sym2.map i.symm e,
      i.symm.map_mem_edgeSet_iff.2 he, by simp [Sym2.map_map]⟩⟩, fun e _ => ⟨⟨i.toEquiv, ?_⟩⟩⟩
  intro a b
  simp only [deleteEdges_adj, Set.mem_singleton_iff, RelIso.coe_fn_toEquiv, i.map_adj_iff]
  rw [← Sym2.map_mk, (Sym2.map.injective i.injective).eq_iff]

/-- A graph is edge-hypomorphic to an edge-reconstructible graph `G` exactly when it is isomorphic
to `G`. -/
theorem IsEdgeReconstructible.isEdgeHypomorphic_iff (hG : G.IsEdgeReconstructible) :
    G.IsEdgeHypomorphic H ↔ Nonempty (G ≃g H) :=
  ⟨hG H, fun ⟨i⟩ => i.isEdgeHypomorphic⟩

/-- Edge-hypomorphic graphs have equally many edges. -/
theorem IsEdgeHypomorphic.ncard_edgeSet_eq (h : G.IsEdgeHypomorphic H) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  obtain ⟨θ, hθ, -⟩ := h
  exact hθ.ncard_eq

/-- The only graph edge-hypomorphic to the edgeless graph is the edgeless graph. -/
@[simp]
theorem isEdgeHypomorphic_bot_iff : (⊥ : SimpleGraph V).IsEdgeHypomorphic H ↔ H = ⊥ := by
  refine ⟨fun ⟨θ, hθ, _⟩ => ?_, fun h => h ▸ .rfl⟩
  rw [← edgeSet_eq_empty, ← hθ.image_eq, edgeSet_bot, Set.image_empty]

/-- The edgeless graph is edge-reconstructible. -/
theorem isEdgeReconstructible_bot : (⊥ : SimpleGraph V).IsEdgeReconstructible :=
  fun _ h => isEdgeHypomorphic_bot_iff.1 h ▸ ⟨Iso.refl⟩

end Definitions

/-! ### Graphs with one and with two edges -/

section FewEdges

variable {G H : SimpleGraph V}

/-- A graph whose only edge is `s(a, b)` is isomorphic to a graph whose only edge is `s(c, d)`. -/
private theorem nonempty_iso_of_edgeSet_eq_singleton {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hG : G.edgeSet = {s(a, b)}) (hH : H.edgeSet = {s(c, d)}) : Nonempty (G ≃g H) := by
  -- The symmetric group acts `2`-transitively, so some `σ` carries `a, b` to `c, d`.
  obtain ⟨σ, hσa, hσb⟩ : ∃ σ : Equiv.Perm V, σ a = c ∧ σ b = d := by
    simpa only [Equiv.Perm.smul_def] using
      MulAction.is_two_pretransitive_iff.1 (Equiv.Perm.isMultiplyPretransitive V 2) hab hcd
  refine ⟨⟨σ, fun {x y} => ?_⟩⟩
  rw [← mem_edgeSet, ← mem_edgeSet, hG, hH, Set.mem_singleton_iff, Set.mem_singleton_iff,
    ← hσa, ← hσb, ← Sym2.map_mk, ← Sym2.map_mk, (Sym2.map.injective σ.injective).eq_iff]

/-- Any two graphs on the same vertex type with exactly one edge each are isomorphic. -/
theorem nonempty_iso_of_ncard_edgeSet_eq_one (hG : G.edgeSet.ncard = 1)
    (hH : H.edgeSet.ncard = 1) : Nonempty (G ≃g H) := by
  obtain ⟨e, he⟩ := Set.ncard_eq_one.1 hG
  obtain ⟨e', he'⟩ := Set.ncard_eq_one.1 hH
  induction e with | _ a b => ?_
  induction e' with | _ c d => ?_
  have hab : G.Adj a b := by rw [← mem_edgeSet, he]; exact Set.mem_singleton _
  have hcd : H.Adj c d := by rw [← mem_edgeSet, he']; exact Set.mem_singleton _
  exact nonempty_iso_of_edgeSet_eq_singleton hab.ne hcd.ne he he'

/-- A graph with exactly one edge is edge-reconstructible: a graph edge-hypomorphic to it also has
exactly one edge. -/
theorem isEdgeReconstructible_of_ncard_edgeSet_eq_one (hG : G.edgeSet.ncard = 1) :
    G.IsEdgeReconstructible :=
  fun _ h => nonempty_iso_of_ncard_edgeSet_eq_one hG (h.ncard_edgeSet_eq ▸ hG)

/-- Deleting one of the two edges of a graph with exactly two edges leaves exactly one edge. -/
private theorem ncard_edgeSet_deleteEdges_singleton_of_ncard_eq_two (hG : G.edgeSet.ncard = 2)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : (G.deleteEdges {e}).edgeSet.ncard = 1 := by
  rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he, hG]

/-- Any two graphs on the same vertex type with exactly two edges each are edge-hypomorphic: each
edge-deleted subgraph has exactly one edge. -/
theorem isEdgeHypomorphic_of_ncard_edgeSet_eq_two (hG : G.edgeSet.ncard = 2)
    (hH : H.edgeSet.ncard = 2) : G.IsEdgeHypomorphic H := by
  classical
  obtain ⟨e₁, e₂, he, hGe⟩ := Set.ncard_eq_two.1 hG
  obtain ⟨f₁, f₂, hf, hHf⟩ := Set.ncard_eq_two.1 hH
  refine ⟨fun e => if e = e₁ then f₁ else f₂, ⟨?_, ?_, ?_⟩, fun e he' => ?_⟩
  · intro e he'
    rw [hGe] at he'
    rw [hHf]
    rcases he' with rfl | rfl
    · simp
    · simp [he.symm]
  · intro a ha b hb hab
    rw [hGe] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [he.symm, hf.symm]
  · intro f hf'
    rw [hHf] at hf'
    rcases hf' with rfl | rfl
    · exact ⟨e₁, by simp [hGe], by simp⟩
    · exact ⟨e₂, by simp [hGe], by simp [he.symm]⟩
  · have hθ : (if e = e₁ then f₁ else f₂) ∈ H.edgeSet := by
      split_ifs <;> simp [hHf]
    exact nonempty_iso_of_ncard_edgeSet_eq_one
      (ncard_edgeSet_deleteEdges_singleton_of_ncard_eq_two hG he')
      (ncard_edgeSet_deleteEdges_singleton_of_ncard_eq_two hH hθ)

/-- The path `0 - 1 - 2` together with the isolated vertex `3` is not edge-reconstructible: it is
edge-hypomorphic to the two disjoint edges `01` and `23`, which has no vertex of degree two. -/
theorem not_isEdgeReconstructible_fromEdgeSet_fin_four :
    ¬(fromEdgeSet {s(0, 1), s(1, 2)} : SimpleGraph (Fin 4)).IsEdgeReconstructible := by
  intro h
  -- A graph built from two distinct non-diagonal pairs has exactly two edges.
  have hcard {e f : Sym2 (Fin 4)} (he : ¬e.IsDiag) (hf : ¬f.IsDiag) (hef : e ≠ f) :
      (fromEdgeSet {e, f}).edgeSet.ncard = 2 := by
    rw [edgeSet_fromEdgeSet, _root_.sdiff_eq_self_iff_disjoint.2
      (Set.disjoint_right.2 fun x hx hx' => by rcases hx with rfl | rfl; exacts [he hx', hf hx']),
      Set.ncard_pair hef]
  set K : SimpleGraph (Fin 4) := fromEdgeSet {s(0, 1), s(2, 3)} with hK
  obtain ⟨σ⟩ := h K <| isEdgeHypomorphic_of_ncard_edgeSet_eq_two
    (hcard (by decide) (by decide) (by decide)) (hcard (by decide) (by decide) (by decide))
  have h01 : K.Adj (σ 0) (σ 1) := σ.map_adj_iff.2 (by simp [fromEdgeSet_adj])
  have h21 : K.Adj (σ 2) (σ 1) := σ.map_adj_iff.2 (by simp [fromEdgeSet_adj])
  -- Every vertex of the two disjoint edges has at most one neighbour, so `σ 0 = σ 2`.
  have hnbr : ∀ x y z : Fin 4, K.Adj x y → K.Adj z y → x = z := by
    simp only [hK, fromEdgeSet_adj]
    decide
  exact σ.injective.ne (by decide : (0 : Fin 4) ≠ 2) (hnbr _ _ _ h01 h21)

end FewEdges

/-! ### Kelly's lemma for edges -/

section Kelly

variable [Fintype V] (G : SimpleGraph V) (F : SimpleGraph W)

/-- The counting identity behind Kelly's lemma for edges, for labelled copies: summed over the
edges `e` of `G`, the labelled copies of `F` in the edge-deleted subgraphs `G.deleteEdges {e}`
number `e(G) - e(F)` times the labelled copies of `F` in `G`. A copy of `F` in `G` uses exactly
`e(F)` of the edges of `G`. -/
theorem sum_labelledCopyCount_deleteEdges [Fintype G.edgeSet] [Fintype W] :
    ∑ e ∈ G.edgeFinset, (G.deleteEdges {e}).labelledCopyCount F =
      (G.edgeSet.ncard - F.edgeSet.ncard) * G.labelledCopyCount F := by
  classical
  have hsub (f : F.Copy G) : Sym2.map f '' F.edgeSet ⊆ G.edgeFinset := by
    rw [coe_edgeFinset]
    rintro _ ⟨e, he, rfl⟩
    induction e with | _ a b => exact f.toHom.map_adj he
  have hcard (f : F.Copy G) : (Sym2.map f '' F.edgeSet).ncard = F.edgeSet.ncard :=
    Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)
  simp_rw [labelledCopyCount_deleteEdges, Set.disjoint_singleton_right]
  rw [sum_natCard_notMem_of_subset _ _ hsub hcard, ← Set.ncard_coe_finset, coe_edgeFinset,
    labelledCopyCount, Fintype.card_eq_nat_card]

/-- The counting identity behind Kelly's lemma for edges, for unlabelled copies: summed over the
edges `e` of `G`, the subgraphs of the edge-deleted subgraphs `G.deleteEdges {e}` isomorphic to `F`
number `e(G) - e(F)` times the subgraphs of `G` isomorphic to `F`. Such a subgraph of `G` has
exactly `e(F)` edges. -/
theorem sum_copyCount_deleteEdges [Fintype G.edgeSet] :
    ∑ e ∈ G.edgeFinset, (G.deleteEdges {e}).copyCount F =
      (G.edgeSet.ncard - F.edgeSet.ncard) * G.copyCount F := by
  have hsub (A : F.UnlabeledCopy G) : A.val.edgeSet ⊆ G.edgeFinset := by
    simpa using A.val.edgeSet_subset
  have hcard (A : F.UnlabeledCopy G) : A.val.edgeSet.ncard = F.edgeSet.ncard := by
    obtain ⟨i⟩ := A.property
    rw [← Subgraph.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
      (Sym2.map.injective Subtype.val_injective), Set.ncard_congr' i.mapEdgeSet.symm]
  simp_rw [copyCount_deleteEdges, Set.disjoint_singleton_right]
  rw [sum_natCard_notMem_of_subset _ _ hsub hcard, ← Set.ncard_coe_finset, coe_edgeFinset,
    copyCount, Fintype.card_eq_nat_card]

end Kelly

end SimpleGraph
