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
import TauCeti.Combinatorics.SimpleGraph.Subgraph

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

Edge-hypomorphic graphs have equally many edges. Any two graphs on the same vertex type with one
edge each are isomorphic, so graphs with at most one edge are edge-reconstructible, and any two
graphs with two edges each are edge-hypomorphic. In particular the path `0 - 1 - 2` together with
the isolated vertex `3`, and the two disjoint edges `01` and `23`, are edge-hypomorphic graphs on
`Fin 4` that are not isomorphic, so the first is not edge-reconstructible.

## Main definitions

* `SimpleGraph.IsEdgeHypomorphic G H`: some bijection `θ` from the edges of `G` onto those of `H`
  makes `G.deleteEdges {e}` and `H.deleteEdges {θ e}` isomorphic for every edge `e` of `G`.
* `SimpleGraph.IsEdgeReconstructible G`: every graph edge-hypomorphic to `G` is isomorphic to `G`.

## Main results

* `SimpleGraph.labelledCopyCount_deleteEdges` and `SimpleGraph.copyCount_deleteEdges`: the copies
  of `F` in `G.deleteEdges s` are the copies of `F` in `G` with no edge in `s`.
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
  have hab : G.Adj a b := by rw [← mem_edgeSet, he]; rfl
  have hcd : H.Adj c d := by rw [← mem_edgeSet, he']; rfl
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
  obtain ⟨σ⟩ := h (fromEdgeSet {s(0, 1), s(2, 3)}) <|
    isEdgeHypomorphic_of_ncard_edgeSet_eq_two
      (by rw [edgeSet_fromEdgeSet, _root_.sdiff_eq_self_iff_disjoint.2
        (by simp [Set.disjoint_right]), Set.ncard_pair (by decide)])
      (by rw [edgeSet_fromEdgeSet, _root_.sdiff_eq_self_iff_disjoint.2
        (by simp [Set.disjoint_right]), Set.ncard_pair (by decide)])
  have h01 : (fromEdgeSet {s(0, 1), s(2, 3)} : SimpleGraph (Fin 4)).Adj (σ 0) (σ 1) :=
    σ.map_adj_iff.2 (by simp [fromEdgeSet_adj])
  have h21 : (fromEdgeSet {s(0, 1), s(2, 3)} : SimpleGraph (Fin 4)).Adj (σ 2) (σ 1) :=
    σ.map_adj_iff.2 (by simp [fromEdgeSet_adj])
  -- Every vertex of the two disjoint edges has at most one neighbour, so `σ 0 = σ 2`.
  have hnbr : ∀ x y z : Fin 4, (fromEdgeSet {s(0, 1), s(2, 3)} : SimpleGraph (Fin 4)).Adj x y →
      (fromEdgeSet {s(0, 1), s(2, 3)} : SimpleGraph (Fin 4)).Adj z y → x = z := by
    simp only [fromEdgeSet_adj]
    decide
  exact σ.injective.ne (by decide : (0 : Fin 4) ≠ 2) (hnbr _ _ _ h01 h21)

end FewEdges

/-! ### Kelly's lemma for edges -/

section Kelly

/-- Double counting: when each of finitely many sets `T a` is contained in the finset `s` and has
`k` elements, the pairs of an element `b ∈ s` and an index `a` with `b ∉ T a` number
`(#s - k) * Nat.card α`. -/
private theorem sum_card_notMem_of_subset {α β : Type*} [Finite α] (s : Finset β)
    (T : α → Set β) (hTs : ∀ a, T a ⊆ s) {k : ℕ} (hT : ∀ a, (T a).ncard = k) :
    ∑ b ∈ s, Nat.card {a // b ∉ T a} = (#s - k) * Nat.card α := by
  classical
  have := Fintype.ofFinite α
  calc ∑ b ∈ s, Nat.card {a // b ∉ T a} = ∑ a, #{b ∈ s | b ∉ T a} := by
        simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
        exact sum_comm
    _ = ∑ _a : α, (#s - k) := by
        refine sum_congr rfl fun a _ => ?_
        rw [← hT a, filter_not, card_sdiff_of_subset (filter_subset _ _)]
        congr 1
        rw [← Set.ncard_coe_finset]
        congr 1
        ext b
        simpa using fun hb => hTs a hb
    _ = (#s - k) * Nat.card α := by
        simp [Nat.card_eq_fintype_card, mul_comm]

variable [Fintype V] (G : SimpleGraph V) (F : SimpleGraph W)

/-- The labelled copies of `F` in `G.deleteEdges s` are the labelled copies of `F` in `G` none
of whose edges lies in `s`. -/
theorem labelledCopyCount_deleteEdges [Fintype W] (s : Set (Sym2 V)) :
    (G.deleteEdges s).labelledCopyCount F =
      Nat.card {f : F.Copy G // Disjoint (Sym2.map f '' F.edgeSet) s} := by
  rw [labelledCopyCount, Fintype.card_eq_nat_card]
  refine Nat.card_congr
    { toFun := fun f => ⟨(Copy.ofLE _ _ (G.deleteEdges_le s)).comp f, ?_⟩
      invFun := fun f => ⟨⟨f.val, fun {a b} hab => (deleteEdges_adj ..).2 ⟨f.val.toHom.map_adj hab,
        fun hs => Set.disjoint_left.1 f.property ⟨s(a, b), hab, rfl⟩ hs⟩⟩, f.val.injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Set.disjoint_left]
  rintro _ ⟨e, he, rfl⟩
  induction e with | _ a b => exact ((deleteEdges_adj ..).1 (f.toHom.map_adj he)).2

/-- The unlabelled copies of `F` in `G.deleteEdges s` are counted by the subgraphs of `G`
isomorphic to `F` none of whose edges lies in `s`. -/
theorem copyCount_deleteEdges (s : Set (Sym2 V)) :
    (G.deleteEdges s).copyCount F =
      Nat.card {A : F.UnlabeledCopy G // Disjoint A.val.edgeSet s} := by
  rw [copyCount, Fintype.card_eq_nat_card]
  let ι := Copy.ofLE _ _ (G.deleteEdges_le s)
  have hiff (M : (G.deleteEdges s).Subgraph) :
      Nonempty (F ≃g M.coe) ↔ Nonempty (F ≃g (subgraphEquivOfLE (G.deleteEdges_le s) M).val.coe) :=
    ⟨fun ⟨i⟩ => ⟨i.trans (ι.isoSubgraphMap M)⟩, fun ⟨i⟩ => ⟨i.trans (ι.isoSubgraphMap M).symm⟩⟩
  have hsub (M : G.Subgraph) : M.edgeSet ⊆ (G.deleteEdges s).edgeSet ↔ Disjoint M.edgeSet s := by
    rw [edgeSet_deleteEdges, Set.subset_sdiff, and_iff_right M.edgeSet_subset]
  exact Nat.card_congr <| ((subgraphEquivOfLE _).subtypeEquiv hiff).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans <|
      (Equiv.subtypeEquivRight fun M => by rw [hsub, and_comm]).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm

/-- The counting identity behind Kelly's lemma for edges, for labelled copies: summed over the
edges `e` of `G`, the labelled copies of `F` in the edge-deleted subgraphs `G.deleteEdges {e}`
number `e(G) - e(F)` times the labelled copies of `F` in `G`. A copy of `F` in `G` uses exactly
`e(F)` of the edges of `G`. -/
theorem sum_labelledCopyCount_deleteEdges [Fintype G.edgeSet] [Fintype W] :
    ∑ e ∈ G.edgeFinset, (G.deleteEdges {e}).labelledCopyCount F =
      (G.edgeSet.ncard - F.edgeSet.ncard) * G.labelledCopyCount F := by
  classical
  simp_rw [labelledCopyCount_deleteEdges, Set.disjoint_singleton_right]
  rw [sum_card_notMem_of_subset _ (fun f : F.Copy G => Sym2.map f '' F.edgeSet)
    (fun f => ?_) fun f => Set.ncard_image_of_injective _ (Sym2.map.injective f.injective),
    ← Set.ncard_coe_finset, coe_edgeFinset, labelledCopyCount, Fintype.card_eq_nat_card]
  rw [coe_edgeFinset]
  rintro _ ⟨e, he, rfl⟩
  induction e with | _ a b => exact f.toHom.map_adj he

/-- The counting identity behind Kelly's lemma for edges, for unlabelled copies: summed over the
edges `e` of `G`, the subgraphs of the edge-deleted subgraphs `G.deleteEdges {e}` isomorphic to `F`
number `e(G) - e(F)` times the subgraphs of `G` isomorphic to `F`. Such a subgraph of `G` has
exactly `e(F)` edges. -/
theorem sum_copyCount_deleteEdges [Fintype G.edgeSet] :
    ∑ e ∈ G.edgeFinset, (G.deleteEdges {e}).copyCount F =
      (G.edgeSet.ncard - F.edgeSet.ncard) * G.copyCount F := by
  simp_rw [copyCount_deleteEdges, Set.disjoint_singleton_right]
  rw [sum_card_notMem_of_subset _ (fun A : F.UnlabeledCopy G => A.val.edgeSet)
    (fun A => by simpa using A.val.edgeSet_subset) fun A => ?_,
    ← Set.ncard_coe_finset, coe_edgeFinset, copyCount, Fintype.card_eq_nat_card]
  obtain ⟨i⟩ := A.property
  rw [← Subgraph.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective), Set.ncard_congr' i.mapEdgeSet.symm]

end Kelly

end SimpleGraph
