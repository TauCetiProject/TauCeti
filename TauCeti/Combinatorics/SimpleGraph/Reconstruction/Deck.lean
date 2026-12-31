/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.IsoSetoid
public import TauCeti.Combinatorics.SimpleGraph.Reconstruction.Edge
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.Data.Multiset.Fintype

/-!
# Multiplicities in the edge deck

The *edge deck* of a graph with finitely many edges is the multiset of isomorphism classes of
its edge-deleted subgraphs, with one card for each edge. Deleting an edge keeps the vertex type,
so the cards take values in the quotient by `SimpleGraph.isoSetoid`.

`SimpleGraph.isEdgeHypomorphic_iff_edgeDeck_eq` identifies equality of these multisets with the
usual matching of edges by a bijection. The implication from equality uses
`Function.exists_equiv_of_map_univ_eq` to match the occurrences of each isomorphism class.

The path on four vertices with an isolated vertex and the disjoint union of a path on three
vertices with an edge show why multiplicities matter. Both decks contain just two classes,
but the card with two disjoint edges occurs once in the first deck and twice in the second.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- The multiset of isomorphism classes obtained by deleting one edge at a time from `G`.
Isolated vertices remain in every card. -/
noncomputable def edgeDeck (G : SimpleGraph V) [Finite G.edgeSet] :
    Multiset (Quotient (isoSetoid V)) :=
  letI := Fintype.ofFinite G.edgeSet
  Finset.univ.val.map fun e : G.edgeSet => Quotient.mk (isoSetoid V) (G.deleteEdges {e.val})

/-- Enumerate the edge deck using any enumeration of the edges. -/
theorem edgeDeck_def (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeDeck = Finset.univ.val.map fun e : G.edgeSet =>
      Quotient.mk (isoSetoid V) (G.deleteEdges {e.val}) := by
  unfold edgeDeck
  rw [Subsingleton.elim (Fintype.ofFinite G.edgeSet) (inferInstance : Fintype G.edgeSet)]

/-- Enumerate the edge deck directly over the edge finset. -/
theorem edgeDeck_eq_map_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeDeck = G.edgeFinset.val.map fun e => Quotient.mk (isoSetoid V) (G.deleteEdges {e}) := by
  rw [edgeDeck_def, edgeFinset, Set.toFinset, Finset.map_val, Multiset.map_map]
  rfl

/-- The size of the edge deck is the number of edges. -/
@[simp]
theorem card_edgeDeck (G : SimpleGraph V) [Finite G.edgeSet] :
    G.edgeDeck.card = G.edgeSet.ncard := by
  let _ := Fintype.ofFinite G.edgeSet
  simp [edgeDeck_def]

section

variable {G H : SimpleGraph V} [Finite G.edgeSet] [Finite H.edgeSet]

/-- The edgeless graph is the only graph with an empty edge deck. -/
@[simp]
theorem edgeDeck_eq_zero_iff : G.edgeDeck = 0 ↔ G = ⊥ := by
  rw [← Multiset.card_eq_zero, card_edgeDeck, Set.ncard_eq_zero, edgeSet_eq_empty]

/-- The edgeless graph has no cards. -/
@[simp]
theorem edgeDeck_bot : (⊥ : SimpleGraph V).edgeDeck = 0 :=
  edgeDeck_eq_zero_iff.mpr rfl

/-- A graph represents a card exactly when it is isomorphic to some edge deletion. -/
@[simp]
theorem mem_edgeDeck {F : SimpleGraph V} :
    Quotient.mk (isoSetoid V) F ∈ G.edgeDeck ↔
      ∃ e ∈ G.edgeSet, Nonempty (G.deleteEdges {e} ≃g F) := by
  let _ := Fintype.ofFinite G.edgeSet
  simp [edgeDeck_def, Quotient.eq, isoSetoid_r, Subtype.exists]

/-- The multiplicity of the class of `F` counts the edges whose deletion leaves a graph
isomorphic to `F`. -/
@[simp]
theorem count_edgeDeck (G F : SimpleGraph V) [Finite G.edgeSet]
    [DecidableEq (Quotient (isoSetoid V))] :
    G.edgeDeck.count (Quotient.mk (isoSetoid V) F) =
      Nat.card {e : G.edgeSet // Nonempty (G.deleteEdges {e.val} ≃g F)} := by
  let _ := Fintype.ofFinite G.edgeSet
  rw [edgeDeck_def, ← Function.occCount_eq_count_map_univ, Function.occCount_def]
  simp only [Quotient.eq, isoSetoid_r]

/-- Two graphs with finitely many edges are edge-hypomorphic exactly when their edge decks
agree, including the multiplicity of each card. -/
theorem isEdgeHypomorphic_iff_edgeDeck_eq : G.IsEdgeHypomorphic H ↔ G.edgeDeck = H.edgeDeck := by
  let _ := Fintype.ofFinite G.edgeSet
  let _ := Fintype.ofFinite H.edgeSet
  rw [isEdgeHypomorphic_iff, edgeDeck_def, edgeDeck_def]
  constructor
  · rintro ⟨θ, hθ, h⟩
    refine Multiset.map_univ_val_eq_of_equiv (hθ.equiv θ) fun e => ?_
    -- The underlying map of the restricted equivalence is θ on edges.
    exact Quotient.sound (isoSetoid_r.mpr (h e e.property))
  · intro h
    obtain ⟨σ, hσ⟩ := Function.exists_equiv_of_map_univ_eq h
    -- Extend the matching of edge subtypes by the identity outside the edge set.
    let θ := Function.extend Subtype.val (Subtype.val ∘ σ) id
    have hθ : θ ∘ Subtype.val = Subtype.val ∘ σ := Function.extend_comp Subtype.val_injective _ _
    refine ⟨θ, ?_, fun e he => ?_⟩
    · have hb : Set.BijOn (θ ∘ Subtype.val) (Set.univ : Set G.edgeSet) H.edgeSet := by
        rw [hθ]
        apply Set.BijOn.comp _ σ.bijective.bijOn_univ
        simpa only [Subtype.coe_image_univ] using
          (Set.injOn_subtypeVal (s := (Set.univ : Set H.edgeSet))).bijOn_image
      simpa only [Subtype.coe_image_univ] using (Set.bijOn_comp_iff Set.injOn_subtypeVal).mp hb
    · have heq : θ e = (σ ⟨e, he⟩).val := congrFun hθ ⟨e, he⟩
      rw [heq]
      exact isoSetoid_r.mp (Quotient.exact (congrFun hσ ⟨e, he⟩).symm)

end

/-! ### Equal sets of cards with different multiplicities -/

/-- The path `3–0–1–2` with isolated vertex `4` and the disjoint paths `3–0–4` and `1–2`
have the same set of edge-deleted cards up to isomorphism. Their decks interchange the
multiplicities of the matching `M` and the two-edge path `P`, so the graphs are neither
edge-hypomorphic nor isomorphic. -/
theorem edgeDeck_fromEdgeSet_fin_five :
    let G : SimpleGraph (Fin 5) := fromEdgeSet {s(0, 1), s(0, 3), s(1, 2)}
    let H : SimpleGraph (Fin 5) := fromEdgeSet {s(0, 3), s(0, 4), s(1, 2)}
    let M : SimpleGraph (Fin 5) := fromEdgeSet {s(0, 3), s(1, 2)}
    let P : SimpleGraph (Fin 5) := fromEdgeSet {s(0, 1), s(0, 3)}
    let q := Quotient.mk (isoSetoid (Fin 5))
    G.edgeDeck = q M ::ₘ q P ::ₘ {q P} ∧ H.edgeDeck = q M ::ₘ q M ::ₘ {q P} ∧
      (∀ C, C ∈ G.edgeDeck ↔ C ∈ H.edgeDeck) ∧ ¬G.IsEdgeHypomorphic H ∧ IsEmpty (G ≃g H) := by
  intro G H M P q
  -- List the cards in edge order, using a chosen representative for each class.
  have cards (K : SimpleGraph (Fin 5)) (a b c : Sym2 (Fin 5)) {X Y Z : SimpleGraph (Fin 5)}
      (hK : K.edgeSet = {a, b, c}) (ha : a ∉ ({b, c} : Finset _)) (hb : b ≠ c)
      (i : K.deleteEdges {a} ≃g X) (j : K.deleteEdges {b} ≃g Y) (k : K.deleteEdges {c} ≃g Z) :
      K.edgeDeck = q X ::ₘ q Y ::ₘ {q Z} := by
    classical
    have h : K.edgeFinset = {a, b, c} := Finset.coe_injective (by simp [hK])
    rw [edgeDeck_eq_map_edgeFinset, h, Finset.insert_val_of_notMem ha,
      Finset.insert_val_of_notMem (by simpa using hb), Finset.singleton_val]
    simp only [Multiset.map_cons, Multiset.map_singleton, q,
      Quotient.sound (isoSetoid_r.mpr ⟨i⟩), Quotient.sound (isoSetoid_r.mpr ⟨j⟩),
      Quotient.sound (isoSetoid_r.mpr ⟨k⟩)]
  -- Only deletion of the middle edge of the long path gives two disjoint edges.
  have hG : G.edgeDeck = q M ::ₘ q P ::ₘ {q P} :=
    cards G s(0, 1) s(0, 3) s(1, 2)
      (edgeSet_fromEdgeSet_of_forall_not_isDiag (by rintro e (rfl | rfl | rfl) <;> decide))
      (by decide) (by decide) ⟨Equiv.refl _, by decide⟩
      ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3), by decide⟩ ⟨Equiv.refl _, by decide⟩
  -- Deleting either edge of the short path gives two disjoint edges.
  have hH : H.edgeDeck = q M ::ₘ q M ::ₘ {q P} :=
    cards H s(0, 3) s(0, 4) s(1, 2)
      (edgeSet_fromEdgeSet_of_forall_not_isDiag (by rintro e (rfl | rfl | rfl) <;> decide))
      (by decide) (by decide) ⟨Equiv.swap 3 4, by decide⟩
      ⟨Equiv.refl _, by decide⟩ ⟨Equiv.swap 1 4, by decide⟩
  have hne : ¬G.IsEdgeHypomorphic H := by
    rw [isEdgeHypomorphic_iff_edgeDeck_eq, hG, hH, Multiset.cons_inj_right, Multiset.cons_inj_left]
    intro heq
    obtain ⟨i⟩ := isoSetoid_r.mp (Quotient.exact heq)
    have hM : ∀ x y z, M.Adj x y → M.Adj x z → y = z := by decide
    exact i.injective.ne (by decide : (1 : Fin 5) ≠ 3)
      (hM (i 0) _ _ (i.map_adj_iff.mpr (by decide)) (i.map_adj_iff.mpr (by decide)))
  exact ⟨hG, hH, by simp [hG, hH], hne, ⟨fun i => hne i.isEdgeHypomorphic⟩⟩

end SimpleGraph
