/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Decomposition.HomogeneousPair.Basic

import TauCeti.Combinatorics.SimpleGraph.Clique.Induce
import TauCeti.Combinatorics.SimpleGraph.Perfect.CliqueBlowup
import TauCeti.Data.Finset.Equiv

/-!
# The homogeneous pair lemma

Chvátal and Sbihi's homogeneous pair lemma rules out a homogeneous pair in a minimal
imperfect graph. In particular a proper homogeneous pair cannot occur in a smallest
counterexample to the strong perfect graph theorem.

As in Chvátal and Sbihi, two weighted covers suffice. For the exterior we can use
three representatives already in the graph. After exchanging the parts and passing
to the complement if necessary, there are nonadjacent `u, v ∈ A` and a vertex
`b ∈ B` adjacent to `v` but not to `u`. Keep these three and the exterior. The
resulting graph is perfect since otherwise it would be the whole graph, with the
neighbourhood of `u` contained in that of `v`.

The colours given to `u, v` form a palette for `A`, and those given to `b` form one
for `B`. The weights ensure that each palette and their union are large enough.
On the inside, the two adjacent antitwins of the perfect extension reserve the
colours exclusive to the opposite part. This lets us match colours across the cut.

## References

* V. Chvátal and N. Sbihi, *Bull-free Berge graphs are perfect*, Graphs and
  Combinatorics 3 (1987), 127–139, The Homogeneous Pair Lemma.
-/

namespace SimpleGraph

open scoped Finset

variable {V : Type*} {G : SimpleGraph V} {A B : Set V} {u v b : V}

namespace IsHomogeneousPair

/-! ### Colouring the exterior -/

private theorem isPerfect_exterior (h : G.IsHomogeneousPair A B) (hG : G.IsMinimalImperfect)
    (hu : u ∈ A) (hv : v ∈ A) (hne : u ≠ v) (huv : ¬G.Adj u v) (hub : ¬G.Adj u b) :
    (G.induce (insert u (insert v (insert b (A ∪ B)ᶜ)))).IsPerfect := by
  apply hG.isPerfect_induce
  intro he
  apply hG.not_neighborSet_subset hne
  intro z hz
  rw [mem_neighborSet] at hz ⊢
  have hz' : z ∈ insert u (insert v (insert b (A ∪ B)ᶜ)) := he.symm ▸ Set.mem_univ z
  simp only [Set.mem_insert_iff, Set.mem_compl_iff] at hz'
  rcases hz' with rfl | rfl | rfl | hout
  · exact (hz.ne rfl).elim
  · exact (huv hz).elim
  · exact (hub hz).elim
  · exact ((h.left z hout u hu v hv).mp hz.symm).symm

-- A clique can use u alone, v alone, b alone, or the edge vb. The exterior
-- portion is complete to the whole part of each representative it uses.
private theorem exterior_bound [Finite V] (h : G.IsHomogeneousPair A B)
    (hu : u ∈ A) (hv : v ∈ A) (hb : b ∈ B) (hne : u ≠ v)
    (huv : ¬G.Adj u v) (hub : ¬G.Adj u b)
    (K : Finset V) (hK : G.IsClique K) [DecidableEq V] [DecidablePred (· ∉ A ∪ B)] :
    #(K.filter (· ∉ A ∪ B)) + (if u ∈ K then (G.induce A).cliqueNum else 0) +
      (if v ∈ K then (G.induce (A ∪ B)).cliqueNum - (G.induce B).cliqueNum else 0) +
      (if b ∈ K then (G.induce B).cliqueNum else 0) ≤ G.cliqueNum := by
  let E := K.filter (· ∉ A ∪ B)
  have hE : G.IsClique E := hK.subset (Finset.filter_subset _ _)
  have complete (S : Set V) (hs : S ⊆ A ∪ B)
      (uniform : ∀ z ∉ A ∪ B, ∀ a ∈ S, ∀ w ∈ S, G.Adj z a ↔ G.Adj z w)
      (a : V) (ha : a ∈ S) (hak : a ∈ K) : G.IsCompleteBetween E S := by
    intro z hz w hw
    obtain ⟨hzk, hzo⟩ := Finset.mem_filter.mp hz
    exact (uniform z hzo a ha w hw).mp
      (hK hzk hak (ne_of_mem_of_not_mem (hs ha) hzo).symm)
  have hA := complete A Set.subset_union_left h.left
  have hB := complete B Set.subset_union_right h.right b hb
  by_cases huk : u ∈ K
  · have hvk : v ∉ K := fun hvk ↦ huv (hK huk hvk hne)
    have hbk : b ∉ K := fun hbk ↦ hub (hK huk hbk (h.disjoint.ne_of_mem hu hb))
    simpa [huk, hvk, hbk] using hE.card_add_cliqueNum_induce_le (hA u hu huk)
  simp only [ite_eq_right huk, add_zero]
  by_cases hvk : v ∈ K
  · have ha := hA v hv hvk
    have leA := hE.card_add_cliqueNum_induce_le ha
    have sub := G.cliqueNum_induce_union_le A B
    by_cases hbk : b ∈ K
    · have leB := hE.card_add_cliqueNum_induce_le (hB hbk)
      have leU := hE.card_add_cliqueNum_induce_le (s := A ∪ B)
        fun _ hz _ hw ↦ hw.elim (fun he ↦ ha hz he) (fun he ↦ hB hbk hz he)
      dsimp only [E] at leU leB
      simp only [ite_eq_left hvk, ite_eq_left hbk]
      omega
    · simp only [ite_eq_left hvk, ite_eq_right hbk]
      dsimp only [E] at leA
      omega
  · by_cases hbk : b ∈ K
    · simpa [hvk, hbk] using hE.card_add_cliqueNum_induce_le (hB hbk)
    · simpa [hvk, hbk] using hE.card_le_cliqueNum

private theorem exterior_palettes (h : G.IsHomogeneousPair A B) (hG : G.IsMinimalImperfect)
    (hu : u ∈ A) (hv : v ∈ A) (hb : b ∈ B)
    (huv : ¬G.Adj u v) (hub : ¬G.Adj u b) (hvb : G.Adj v b) :
    ∃ (P : V → Set (Fin G.cliqueNum)) (I J : Set (Fin G.cliqueNum)),
      (G.induce A).cliqueNum ≤ I.ncard ∧ (G.induce B).cliqueNum ≤ J.ncard ∧
      (G.induce (A ∪ B)).cliqueNum ≤ (I ∪ J).ncard ∧
      (∀ z ∉ A ∪ B, (P z).Nonempty) ∧
      (∀ ⦃z w⦄, G.Adj z w → Disjoint (P z) (P w)) ∧
      (∀ z ∉ A ∪ B, ∀ a ∈ A, G.Adj z a → Disjoint (P z) I) ∧
      (∀ z ∉ A ∪ B, ∀ a ∈ B, G.Adj z a → Disjoint (P z) J) := by
  classical
  have := hG.finite
  have hne : u ≠ v := fun e ↦ hub (e.symm ▸ hvb)
  have hub' := h.disjoint.ne_of_mem hu hb
  have hp := h.isPerfect_exterior hG hu hv hne huv hub
  let w (z : V) := (if z ∉ A ∪ B then 1 else 0) +
    (if z = u then (G.induce A).cliqueNum else 0) +
    (if z = v then (G.induce (A ∪ B)).cliqueNum - (G.induce B).cliqueNum else 0) +
    (if z = b then (G.induce B).cliqueNum else 0)
  obtain ⟨P, hw, hd⟩ := hp.exists_multicoloring_induce (w := w) (k := G.cliqueNum) (by
    intro K _ hK
    simpa [w, Finset.sum_add_distrib] using h.exterior_bound hu hv hb hne huv hub K hK)
  have hPu : (P u).ncard = (G.induce A).cliqueNum := by
    simpa [w, hu, hne, hub'] using hw u (by simp)
  have hPv : (P v).ncard = (G.induce (A ∪ B)).cliqueNum - (G.induce B).cliqueNum := by
    simpa [w, hv, hne.symm, hvb.ne] using hw v (by simp)
  have hPb : (P b).ncard = (G.induce B).cliqueNum := by
    simpa [w, hb, hub'.symm, hvb.ne'] using hw b (by simp)
  refine ⟨P, P u ∪ P v, P b, hPu.ge.trans (Set.ncard_le_ncard Set.subset_union_left),
    hPb.ge, ?_, ?_, hd, ?_, ?_⟩
  · have le := Set.ncard_le_ncard (Set.union_subset_union_left (P b)
      (Set.subset_union_right (s := P u) (t := P v)))
    rw [Set.ncard_union_eq (hd hvb), hPv, hPb] at le
    omega
  · intro z hz
    rw [← Set.ncard_pos, hw z (.inr (.inr (.inr hz)))]
    simp only [w, ite_eq_left hz]
    omega
  · exact fun z hz a ha e ↦ Set.disjoint_union_right.mpr
      ⟨hd ((h.left z hz a ha u hu).mp e),
       hd ((h.left z hz a ha v hv).mp e)⟩
  · exact fun z hz a ha e ↦ hd ((h.right z hz a ha b hb).mp e)

/-! ### Colouring the pair -/

variable {k : ℕ} {I J : Set (Fin k)} {x y : V}

-- The colours of x will be unavailable to A, those of y unavailable to B.
-- A clique containing both antitwins contains no vertex of the pair.
private theorem interior_bound [Finite A] [Finite B] (hx : x ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (hA : ∀ a ∈ A, ¬G.Adj y a) (hB : ∀ b ∈ B, ¬G.Adj x b)
    (hi : (G.induce A).cliqueNum ≤ I.ncard) (hj : (G.induce B).cliqueNum ≤ J.ncard)
    (hij : (G.induce (A ∪ B)).cliqueNum ≤ (I ∪ J).ncard)
    (K : Finset V) (hK : (G ⊔ edge x y).IsClique K)
    [DecidableEq V] [DecidablePred (· ∈ A ∪ B)] :
    #(K.filter (· ∈ A ∪ B)) + (if x ∈ K then (J \ I).ncard else 0) +
      (if y ∈ K then (I \ J).ncard else 0) ≤ (I ∪ J).ncard := by
  let L := K.filter (· ∈ A ∪ B)
  have hs : (L : Set V) ⊆ A ∪ B := fun _ hz ↦ (Finset.mem_filter.mp hz).2
  have hL : G.IsClique L := by
    apply hK.sdiff_of_sup_edge.subset
    exact fun z hz ↦ ⟨(Finset.mem_filter.mp hz).1, ne_of_mem_of_not_mem (hs hz) hx⟩
  have adj (w : V) (hw : w ∈ K) (ho : w ∉ A ∪ B) (z : V) (hz : z ∈ L) : G.Adj w z := by
    have e := hK hw (Finset.mem_filter.mp hz).1 (ne_of_mem_of_not_mem (hs hz) ho).symm
    simpa [sup_adj, edge_adj, ne_of_mem_of_not_mem (hs hz) hx,
      ne_of_mem_of_not_mem (hs hz) hy] using e
  have left (hxk : x ∈ K) : (L : Set V) ⊆ A := fun z hz ↦
    (hs hz).resolve_right fun hb ↦ hB z hb (adj x hxk hx z hz)
  have right (hyk : y ∈ K) : (L : Set V) ⊆ B := fun z hz ↦
    (hs hz).resolve_left fun ha ↦ hA z ha (adj y hyk hy z hz)
  have hi' := Set.ncard_sdiff_add_ncard J I
  rw [Set.union_comm] at hi'
  have hj' := Set.ncard_sdiff_add_ncard I J
  by_cases hxk : x ∈ K <;> by_cases hyk : y ∈ K <;> simp only [hxk, hyk, ↓reduceIte]
  · have h0 : #L = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem
      fun z hz ↦ hB z (right hyk hz) (adj x hxk hx z hz))
    have := Set.ncard_le_ncard (Set.sdiff_subset (s := I) (t := J))
    dsimp only [L] at h0
    omega
  · simpa [hi'.symm, add_comm] using Nat.add_le_add_right ((hL.card_le_cliqueNum_induce
      (left hxk)).trans hi) (J \ I).ncard
  · simpa [hj'.symm, add_comm] using Nat.add_le_add_right ((hL.card_le_cliqueNum_induce
      (right hyk)).trans hj) (I \ J).ncard
  · simpa using (hL.card_le_cliqueNum_induce hs).trans hij

private theorem interior_reservations (h : G.IsHomogeneousPair A B) (hG : G.IsMinimalImperfect)
    (hi : (G.induce A).cliqueNum ≤ I.ncard) (hj : (G.induce B).cliqueNum ≤ J.ncard)
    (hij : (G.induce (A ∪ B)).cliqueNum ≤ (I ∪ J).ncard) :
    ∃ (c : (G.induce (A ∪ B)).Coloring (Fin (I ∪ J).ncard)) (X Y : Set (Fin (I ∪ J).ncard)),
      Disjoint X Y ∧ X.ncard = (J \ I).ncard ∧ Y.ncard = (I \ J).ncard ∧
      ∀ z, (z.val ∈ A → c z ∉ X) ∧ (z.val ∈ B → c z ∉ Y) := by
  classical
  have := hG.finite
  obtain ⟨x, hx, y, hy, hxy, hA, hB, hp⟩ := h.exists_isPerfect_induce_sup_edge hG
  let w (z : V) := (if z ∈ A ∪ B then 1 else 0) +
    (if z = x then (J \ I).ncard else 0) + (if z = y then (I \ J).ncard else 0)
  obtain ⟨P, hw, hd⟩ := hp.exists_multicoloring_induce (w := w) (k := (I ∪ J).ncard) (by
    intro K _ hK
    simpa [w, Finset.sum_add_distrib] using interior_bound hx hy
      (fun a ha ↦ (hA a ha).2) (fun b hb ↦ (hB b hb).2) hi hj hij K hK)
  have hn (z : ↥(A ∪ B)) : (P z.val).Nonempty := by
    rw [← Set.ncard_pos, hw z (.inr (.inr z.property))]
    simp only [w, ite_eq_left z.property]
    omega
  choose c hc using hn
  have hxy' : (G ⊔ edge x y).Adj x y := by simp [sup_adj, edge_adj, hxy]
  refine ⟨Coloring.mk c ?_, P x, P y, hd hxy', ?_, ?_, fun z ↦ ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩⟩
  · intro z t e he
    exact Set.disjoint_left.mp (hd (Or.inl (induce_adj.mp e))) (hc z) (he.symm ▸ hc t)
  · simpa [w, hxy, hx, -Set.mem_union] using hw x (by simp)
  · simpa [w, hxy.symm, hy, -Set.mem_union] using hw y (by simp)
  · exact fun he ↦ Set.disjoint_left.mp (hd (Or.inl (hA z ha).1)) he (hc z)
  · exact fun he ↦ Set.disjoint_left.mp (hd (Or.inl (hB z hb).1)) he (hc z)

-- Match the two disjoint sets of colours on the antitwins to the two exclusive
-- palettes. All remaining colours go to the intersection.
private theorem interior_coloring (h : G.IsHomogeneousPair A B) (hG : G.IsMinimalImperfect)
    (hi : (G.induce A).cliqueNum ≤ I.ncard) (hj : (G.induce B).cliqueNum ≤ J.ncard)
    (hij : (G.induce (A ∪ B)).cliqueNum ≤ (I ∪ J).ncard) :
    ∃ c : (G.induce (A ∪ B)).Coloring (Fin k),
      ∀ z, (z.val ∈ A → c z ∈ I) ∧ (z.val ∈ B → c z ∈ J) := by
  classical
  obtain ⟨c, X, Y, hd, hx, hy, hc⟩ := h.interior_reservations hG hi hj hij
  let e : Fin (I ∪ J).ncard ≃ ↥(I ∪ J) :=
    (Finite.equivFinOfCardEq (Nat.card_coe_set_eq (I ∪ J))).symm
  let g := Subtype.val ∘ e
  have hg := Subtype.val_injective.comp e.injective
  have hr : Set.range g = I ∪ J := by ext; simp [g, Set.range_comp]
  have card (S : Set (Fin k)) (hs : S ⊆ I ∪ J) :
      (g ⁻¹' S).toFinset.card = S.ncard := by
    rw [← Set.ncard_eq_toFinset_card']
    exact Set.ncard_preimage_of_injective_subset_range hg (hr.symm ▸ hs)
  have hX := (Set.ncard_eq_toFinset_card' X).symm.trans
    (hx.trans (card (J \ I) (by grind)).symm)
  have hY := (Set.ncard_eq_toFinset_card' Y).symm.trans
    (hy.trans (card (I \ J) (by grind)).symm)
  obtain ⟨σ, hσ, hτ⟩ := Finset.exists_perm_map_eq_and_map_eq hX hY (by
    rw [Finset.disjoint_iff_inter_eq_empty.mp (by simpa using hd),
      Finset.disjoint_iff_inter_eq_empty.mp (by simp [Finset.disjoint_left]; grind)])
  let f : Fin (I ∪ J).ncard ↪ Fin k := ⟨g ∘ σ, hg.comp σ.injective⟩
  refine ⟨(G.induce (A ∪ B)).recolorOfEmbedding f c, fun z ↦ ?_⟩
  have mem (S : Set (Fin (I ∪ J).ncard)) (T : Set (Fin k))
      (he : S.toFinset.map σ.toEmbedding = (g ⁻¹' T).toFinset) :
      g (σ (c z)) ∈ T ↔ c z ∈ S := by
    simpa only [he, Set.mem_toFinset, Set.mem_preimage, Equiv.coe_toEmbedding] using
      (Finset.mem_map' σ.toEmbedding (s := S.toFinset) (a := c z))
  have h₁ := mem _ _ hσ
  have h₂ := mem _ _ hτ
  have hz := hc z
  simp [f]
  grind

/-! ### Gluing and exclusion -/

private theorem false_of_three_representatives (h : G.IsHomogeneousPair A B)
    (hG : G.IsMinimalImperfect) (hu : u ∈ A) (hv : v ∈ A) (hb : b ∈ B)
    (huv : ¬G.Adj u v) (hub : ¬G.Adj u b) (hvb : G.Adj v b) : False := by
  classical
  obtain ⟨P, I, J, hi, hj, hij, hn, hout, hA, hB⟩ :=
    h.exterior_palettes hG hu hv hb huv hub hvb
  obtain ⟨c, hc⟩ := h.interior_coloring hG hi hj hij
  choose d hd using hn
  have cross (z : V) (hz : z ∉ A ∪ B) (a : ↥(A ∪ B)) (e : G.Adj z a) : d z hz ≠ c a := by
    intro he
    have hm : c a ∈ P z := he ▸ hd z hz
    rcases a.property with ha | ha
    · exact Set.disjoint_left.mp (hA z hz a ha e) hm ((hc a).1 ha)
    · exact Set.disjoint_left.mp (hB z hz a ha e) hm ((hc a).2 ha)
  apply hG.not_colorable_cliqueNum
  refine ⟨Coloring.mk (fun z ↦ if hz : z ∈ A ∪ B then c ⟨z, hz⟩ else d z hz) ?_⟩
  intro z a e
  split_ifs with hz ha ha
  · exact c.valid (induce_adj.mpr e)
  · exact (cross a ha ⟨z, hz⟩ e.symm).symm
  · exact cross z hz ⟨a, ha⟩ e
  · exact fun he ↦ Set.disjoint_left.mp (hout e) (hd z hz) (he.symm ▸ hd a ha)

-- Complement if necessary to make the two representatives of A nonadjacent.
private theorem false_of_mixed (h : G.IsHomogeneousPair A B) (hG : G.IsMinimalImperfect)
    (hu : u ∈ A) (hv : v ∈ A) (hb : b ∈ B)
    (hub : ¬G.Adj u b) (hvb : G.Adj v b) : False := by
  by_cases huv : G.Adj u v
  · exact h.compl.false_of_three_representatives hG.compl hv hu hb
      (fun e ↦ (compl_adj .. |>.mp e).2 huv.symm) (fun e ↦ (compl_adj .. |>.mp e).2 hvb)
      ((compl_adj ..).mpr ⟨h.disjoint.ne_of_mem hu hb, hub⟩)
  · exact h.false_of_three_representatives hG hu hv hb huv hub hvb

end IsHomogeneousPair

/-- **Chvátal–Sbihi homogeneous pair lemma**. No minimal imperfect graph has a
homogeneous pair. -/
public theorem IsMinimalImperfect.not_isHomogeneousPair (hG : G.IsMinimalImperfect)
    (A B : Set V) : ¬G.IsHomogeneousPair A B := by
  intro h
  obtain ⟨⟨v, hv, b, hb, hvb⟩, u, hu, d, hd, hud⟩ := h.exists_adj_and_not_adj hG
  by_cases hub : G.Adj u b
  · exact h.symm.false_of_mixed hG hd hb hu (fun e ↦ hud e.symm) hub.symm
  · exact h.false_of_mixed hG hu hv hb hub hvb

/-- A minimal imperfect graph admits no proper homogeneous pair. -/
public theorem IsMinimalImperfect.not_isProperHomogeneousPair (hG : G.IsMinimalImperfect)
    (A B : Set V) : ¬G.IsProperHomogeneousPair A B :=
  fun h ↦ hG.not_isHomogeneousPair A B h.isHomogeneousPair

end SimpleGraph
