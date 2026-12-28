/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Antitwins
public import TauCeti.Combinatorics.SimpleGraph.Perfect.StarCutset

/-!
# Homogeneous pairs

A homogeneous pair consists of two disjoint sets such that each outside vertex treats
each set uniformly. Chvátal and Sbihi require enough vertices on either side of the
partition into the pair and its exterior. In the proper pairs used in the decomposition
of Berge graphs, each vertex inside the pair has mixed adjacency to the opposite part,
and all four outside adjacency patterns occur.

`SimpleGraph.isProperHomogeneousPair_iff` spells out the four patterns in terms of
completeness and anticompleteness. Both parts of a proper pair are nontrivial.

Both notions are invariant under complementation and exchange of the parts. We show
that a proper pair is homogeneous in the sense of Chvátal and Sbihi, and derive the
adjacency patterns forced by minimal imperfection in their homogeneous pair lemma.
We construct their perfect auxiliary graph on the pair by retaining two outside
vertices and joining them, so they become adjacent antitwins.

## References

* V. Chvátal and N. Sbihi, *Bull-free Berge graphs are perfect*, Graphs and
  Combinatorics 3 (1987), 127–139, The Results and The Homogeneous Pair Lemma.
* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph
  theorem*, Annals of Mathematics 164 (2006), p. 53, for proper homogeneous pairs.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {A B : Set V}

/-- A homogeneous pair in the sense of Chvátal and Sbihi. Neither part can be
distinguished internally by a vertex outside the pair. One part may be empty. -/
structure IsHomogeneousPair (G : SimpleGraph V) (A B : Set V) : Prop where
  /-- The two parts are disjoint. -/
  disjoint : Disjoint A B
  /-- At least one part has two distinct vertices. -/
  nontrivial : A.Nontrivial ∨ B.Nontrivial
  /-- At least two vertices lie outside the pair. -/
  outside : (A ∪ B)ᶜ.Nontrivial
  /-- Adjacency from outside is constant on the first part. -/
  left (v : V) : v ∉ A ∪ B → ∀ a ∈ A, ∀ b ∈ A, G.Adj v a ↔ G.Adj v b
  /-- Adjacency from outside is constant on the second part. -/
  right (v : V) : v ∉ A ∪ B → ∀ a ∈ B, ∀ b ∈ B, G.Adj v a ↔ G.Adj v b

/-- A proper homogeneous pair as used in the decomposition of Berge graphs.
The propositions `p` and `q` specify the two adjacency values independently. -/
structure IsProperHomogeneousPair (G : SimpleGraph V) (A B : Set V) : Prop where
  /-- The two parts are disjoint. -/
  disjoint : Disjoint A B
  /-- The first part is inhabited. -/
  nonempty : A.Nonempty
  /-- Each vertex in the first part distinguishes two in the second. -/
  mixed_left (a : V) : a ∈ A → ∃ b ∈ B, ∃ c ∈ B, G.Adj a b ∧ ¬G.Adj a c
  /-- Each vertex in the second part distinguishes two in the first. -/
  mixed_right (b : V) : b ∈ B → ∃ a ∈ A, ∃ c ∈ A, G.Adj b a ∧ ¬G.Adj b c
  /-- Adjacency from outside is constant on the first part. -/
  left (v : V) : v ∉ A ∪ B → ∀ a ∈ A, ∀ b ∈ A, G.Adj v a ↔ G.Adj v b
  /-- Adjacency from outside is constant on the second part. -/
  right (v : V) : v ∉ A ∪ B → ∀ a ∈ B, ∀ b ∈ B, G.Adj v a ↔ G.Adj v b
  /-- All four patterns occur among vertices outside the pair. -/
  exists_vertex (p q : Prop) :
    ∃ v ∉ A ∪ B, (∀ a ∈ A, G.Adj v a ↔ p) ∧ (∀ b ∈ B, G.Adj v b ↔ q)

namespace IsHomogeneousPair

/-- Exchange the two parts of a homogeneous pair. -/
theorem symm (h : G.IsHomogeneousPair A B) : G.IsHomogeneousPair B A where
  disjoint := h.disjoint.symm
  nontrivial := h.nontrivial.symm
  outside := by rw [Set.union_comm]; exact h.outside
  left v hv := h.right v (by rwa [Set.union_comm])
  right v hv := h.left v (by rwa [Set.union_comm])

/-- Complementing the graph preserves homogeneous pairs. -/
theorem compl (h : G.IsHomogeneousPair A B) : Gᶜ.IsHomogeneousPair A B where
  disjoint := h.disjoint
  nontrivial := h.nontrivial
  outside := h.outside
  left v hv x hx y hy := by
    have hne (z) (hz : z ∈ A) : v ≠ z :=
      (ne_of_mem_of_not_mem (Set.mem_union_left B hz) hv).symm
    simp [compl_adj, hne x hx, hne y hy, h.left v hv x hx y hy]
  right v hv x hx y hy := by
    have hne (z) (hz : z ∈ B) : v ≠ z :=
      (ne_of_mem_of_not_mem (Set.mem_union_right A hz) hv).symm
    simp [compl_adj, hne x hx, hne y hy, h.right v hv x hx y hy]

end IsHomogeneousPair

@[simp]
theorem isHomogeneousPair_compl : Gᶜ.IsHomogeneousPair A B ↔ G.IsHomogeneousPair A B :=
  ⟨fun h ↦ by simpa using h.compl, .compl⟩

namespace IsProperHomogeneousPair

/-- The second part of a proper homogeneous pair has at least two vertices. -/
theorem nontrivial_right (h : G.IsProperHomogeneousPair A B) : B.Nontrivial := by
  obtain ⟨a, ha⟩ := h.nonempty
  obtain ⟨b, hb, c, hc, hab, hac⟩ := h.mixed_left a ha
  exact ⟨b, hb, c, hc, fun e ↦ hac (e ▸ hab)⟩

/-- Exchange the two parts of a proper homogeneous pair. -/
theorem symm (h : G.IsProperHomogeneousPair A B) : G.IsProperHomogeneousPair B A where
  disjoint := h.disjoint.symm
  nonempty := h.nontrivial_right.nonempty
  mixed_left := h.mixed_right
  mixed_right := h.mixed_left
  left v hv := h.right v (by rwa [Set.union_comm])
  right v hv := h.left v (by rwa [Set.union_comm])
  exists_vertex p q := by
    obtain ⟨v, hv, hl, hr⟩ := h.exists_vertex q p
    exact ⟨v, by rwa [Set.union_comm], hr, hl⟩

/-- The first part of a proper homogeneous pair has at least two vertices. -/
theorem nontrivial_left (h : G.IsProperHomogeneousPair A B) : A.Nontrivial :=
  h.symm.nontrivial_right

/-- The four outside adjacency patterns require four distinct vertices. -/
theorem four_le_encard_compl_union (h : G.IsProperHomogeneousPair A B) :
    4 ≤ (A ∪ B)ᶜ.encard := by
  obtain ⟨a, ha⟩ := h.nonempty
  obtain ⟨b, hb⟩ := h.nontrivial_right.nonempty
  have pattern (p q : Prop) : ∃ v ∈ (A ∪ B)ᶜ, (G.Adj v a ↔ p) ∧ (G.Adj v b ↔ q) := by
    obtain ⟨v, hv, hl, hr⟩ := h.exists_vertex p q
    exact ⟨v, hv, hl a ha, hr b hb⟩
  obtain ⟨x, hx, hxa, hxb⟩ := pattern True True
  obtain ⟨y, hy, hya, hyb⟩ := pattern True False
  obtain ⟨z, hz, hza, hzb⟩ := pattern False True
  obtain ⟨w, hw, hwa, hwb⟩ := pattern False False
  have hcard : ({x, y, z, w} : Set V).encard = 4 :=
    Set.encard_eq_four.mpr ⟨x, y, z, w, by grind⟩
  exact hcard.ge.trans (Set.encard_le_encard (by grind))

/-- Every proper homogeneous pair meets the Chvátal–Sbihi size conditions. -/
theorem isHomogeneousPair (h : G.IsProperHomogeneousPair A B) : G.IsHomogeneousPair A B where
  disjoint := h.disjoint
  nontrivial := .inr h.nontrivial_right
  outside := Set.one_lt_encard_iff_nontrivial.mp (lt_of_lt_of_le (by decide)
    h.four_le_encard_compl_union)
  left := h.left
  right := h.right

private theorem mixed_left_compl (h : G.IsProperHomogeneousPair A B) (a : V) (ha : a ∈ A) :
    ∃ b ∈ B, ∃ c ∈ B, Gᶜ.Adj a b ∧ ¬Gᶜ.Adj a c := by
  obtain ⟨b, hb, c, hc, hab, hac⟩ := h.mixed_left a ha
  exact ⟨c, hc, b, hb, (compl_adj ..).2 ⟨h.disjoint.ne_of_mem ha hc, hac⟩,
    fun e ↦ (compl_adj .. |>.mp e).2 hab⟩

/-- Complementation reverses both adjacency values, preserving properness. -/
theorem compl (h : G.IsProperHomogeneousPair A B) : Gᶜ.IsProperHomogeneousPair A B where
  disjoint := h.disjoint
  nonempty := h.nonempty
  mixed_left := h.mixed_left_compl
  mixed_right := h.symm.mixed_left_compl
  left := h.isHomogeneousPair.compl.left
  right := h.isHomogeneousPair.compl.right
  exists_vertex p q := by
    obtain ⟨v, hv, hl, hr⟩ := h.exists_vertex (¬p) (¬q)
    refine ⟨v, hv, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hne := (ne_of_mem_of_not_mem (Set.mem_union_left B ha) hv).symm
      simp [compl_adj, hne, hl a ha]
    · have hne := (ne_of_mem_of_not_mem (Set.mem_union_right A hb) hv).symm
      simp [compl_adj, hne, hr b hb]

end IsProperHomogeneousPair

/-- Characterize a proper homogeneous pair by completeness and anticompleteness
to each part, with a separate outside witness for each of the four patterns. -/
theorem isProperHomogeneousPair_iff :
    G.IsProperHomogeneousPair A B ↔
      Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      (∀ a ∈ A, ∃ b ∈ B, ∃ c ∈ B, G.Adj a b ∧ ¬G.Adj a c) ∧
      (∀ b ∈ B, ∃ a ∈ A, ∃ c ∈ A, G.Adj b a ∧ ¬G.Adj b c) ∧
      (∀ v ∉ A ∪ B, ((∀ a ∈ A, G.Adj v a) ∨ ∀ a ∈ A, ¬G.Adj v a) ∧
        ((∀ b ∈ B, G.Adj v b) ∨ ∀ b ∈ B, ¬G.Adj v b)) ∧
      (∃ v ∉ A ∪ B, (∀ a ∈ A, G.Adj v a) ∧ ∀ b ∈ B, G.Adj v b) ∧
      (∃ v ∉ A ∪ B, (∀ a ∈ A, G.Adj v a) ∧ ∀ b ∈ B, ¬G.Adj v b) ∧
      (∃ v ∉ A ∪ B, (∀ a ∈ A, ¬G.Adj v a) ∧ ∀ b ∈ B, G.Adj v b) ∧
      (∃ v ∉ A ∪ B, (∀ a ∈ A, ¬G.Adj v a) ∧ ∀ b ∈ B, ¬G.Adj v b) := by
  have uniform (v : V) (S : Set V) :
      (∀ a ∈ S, ∀ b ∈ S, G.Adj v a ↔ G.Adj v b) ↔
        (∀ a ∈ S, G.Adj v a) ∨ ∀ a ∈ S, ¬G.Adj v a := by
    constructor
    · intro h
      by_cases ha : ∃ a ∈ S, G.Adj v a
      · obtain ⟨a, ha, hva⟩ := ha
        exact .inl fun b hb ↦ (h a ha b hb).mp hva
      · exact .inr fun a ha' hva ↦ ha ⟨a, ha', hva⟩
    · rintro (h | h) a ha b hb <;> simp [h a ha, h b hb]
  constructor
  · intro h
    refine ⟨h.disjoint, h.nonempty, h.nontrivial_right.nonempty, h.mixed_left, h.mixed_right,
      fun v hv ↦ ⟨(uniform v A).mp (h.left v hv), (uniform v B).mp (h.right v hv)⟩,
      ?_, ?_, ?_, ?_⟩
    · simpa using h.exists_vertex True True
    · simpa using h.exists_vertex True False
    · simpa using h.exists_vertex False True
    · simpa using h.exists_vertex False False
  · rintro ⟨hd, ha, -, hl, hr, hu, htt, htf, hft, hff⟩
    refine ⟨hd, ha, hl, hr, fun v hv ↦ (uniform v A).mpr (hu v hv).1,
      fun v hv ↦ (uniform v B).mpr (hu v hv).2, ?_⟩
    intro p q
    rcases Classical.propComplete p with rfl | rfl <;>
      rcases Classical.propComplete q with rfl | rfl
    · simpa using htt
    · simpa using htf
    · simpa using hft
    · simpa using hff

@[simp]
theorem isProperHomogeneousPair_compl :
    Gᶜ.IsProperHomogeneousPair A B ↔ G.IsProperHomogeneousPair A B :=
  ⟨fun h ↦ by simpa using h.compl, .compl⟩

namespace IsHomogeneousPair

/-- In a minimal imperfect graph a nontrivial part must be distinguished by a
vertex of the opposite part. -/
private theorem exists_mixed_right (h : G.IsHomogeneousPair A B) (hG : G.IsMinimalImperfect)
    (hA : A.Nontrivial) : ∃ b ∈ B, ∃ a ∈ A, ∃ c ∈ A, G.Adj b a ∧ ¬G.Adj b c := by
  obtain ⟨v, hv⟩ := h.outside.nonempty
  obtain ⟨b, hb, a, ha, c, hc, hba, hbc⟩ :=
    hG.exists_notMem_adj_and_not_adj hA ⟨v, fun hvA ↦ hv (.inl hvA)⟩
  refine ⟨b, ?_, a, ha, c, hc, hba, hbc⟩
  by_contra hb'
  exact hbc ((h.left b (by simp [hb, hb']) a ha c hc).mp hba)

/-- Both an edge and a nonedge join the two parts of a homogeneous pair in a
minimal imperfect graph. These realize the two possible adjacencies between
representatives of the parts. -/
theorem exists_adj_and_not_adj (h : G.IsHomogeneousPair A B) (hG : G.IsMinimalImperfect) :
    (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) ∧ (∃ a ∈ A, ∃ b ∈ B, ¬G.Adj a b) := by
  rcases h.nontrivial with hA | hB
  · obtain ⟨b, hb, a, ha, c, hc, hba, hbc⟩ := h.exists_mixed_right hG hA
    exact ⟨⟨a, ha, b, hb, hba.symm⟩, ⟨c, hc, b, hb, fun e ↦ hbc e.symm⟩⟩
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac⟩ := h.symm.exists_mixed_right hG hB
    exact ⟨⟨a, ha, b, hb, hab⟩, ⟨a, ha, c, hc, hac⟩⟩

-- If all outside neighbours of the pair see b, deleting them and b separates
-- the rest of the pair from any outside nonneighbour of b.
private theorem adj_of_outside_imp (h : G.IsHomogeneousPair A B) (hG : G.IsMinimalImperfect)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (himp : ∀ v ∉ A ∪ B, G.Adj v a → G.Adj v b) :
    ∀ v ∉ A ∪ B, G.Adj v b := by
  intro v hv
  by_contra hvb
  obtain ⟨y, hy, x, hx, hyx, hyb⟩ :=
    hG.exists_notMem_adj_and_not_adj_of_not_adj (Q := A ∪ B) (.inr hb) (.inl ha)
      (h.disjoint.ne_of_mem ha hb) hv hvb
  apply hyb
  rcases hx with hx | hx
  · exact himp y hy ((h.left y hy x hx a ha).mp hyx)
  · exact (h.right y hy x hx b hb).mp hyx

/-- In a minimal imperfect graph there is an outside vertex complete to the first
part and anticomplete to the second. Apply this to `h.symm` for the other pattern. -/
theorem exists_complete_anticomplete (h : G.IsHomogeneousPair A B)
    (hG : G.IsMinimalImperfect) :
    ∃ v ∉ A ∪ B, (∀ a ∈ A, G.Adj v a) ∧ ∀ b ∈ B, ¬G.Adj v b := by
  obtain ⟨⟨a, ha, b, hb, -⟩, -⟩ := h.exists_adj_and_not_adj hG
  by_contra hnone
  have himp : ∀ v ∉ A ∪ B, G.Adj v a → G.Adj v b := by
    intro v hv hva
    by_contra hvb
    exact hnone ⟨v, hv, fun x hx ↦ (h.left v hv a ha x hx).mp hva,
      fun y hy e ↦ hvb ((h.right v hv y hy b hb).mp e)⟩
  have hall := h.adj_of_outside_imp hG ha hb himp
  have hdual : ∀ v ∉ B ∪ A, Gᶜ.Adj v a := by
    apply h.symm.compl.adj_of_outside_imp hG.compl hb ha
    rw [Set.union_comm]
    intro v hv hvb
    exact (compl_adj ..).mpr ⟨(ne_of_mem_of_not_mem (Set.mem_union_left B ha) hv).symm,
      fun hva ↦ (compl_adj .. |>.mp hvb).2 (himp v hv hva)⟩
  rw [Set.union_comm] at hdual
  -- Now every outside vertex has the same pattern, making the exterior homogeneous.
  obtain ⟨v, hv, x, hx, y, hy, hvx, hvy⟩ :=
    hG.exists_notMem_adj_and_not_adj h.outside ⟨a, by simp [ha]⟩
  rcases Set.notMem_compl_iff.mp hv with hv | hv
  · exact (compl_adj .. |>.mp (hdual x hx)).2 ((h.left x hx v hv a ha).mp hvx.symm)
  · exact hvy ((h.right y hy b hb v hv).mp (hall y hy)).symm

/-- The perfect auxiliary graph in the Chvátal–Sbihi lemma. For a homogeneous pair `A`, `B`
in a minimal imperfect graph, there are distinct vertices `x`, `y` outside `A ∪ B` such that
`x` is complete to `A` and anticomplete to `B`, `y` is complete to `B` and anticomplete to `A`,
and adding the edge `xy` and inducing on `A ∪ B ∪ {x, y}` gives a perfect graph. -/
theorem exists_isPerfect_induce_sup_edge (h : G.IsHomogeneousPair A B)
    (hG : G.IsMinimalImperfect) :
    ∃ x ∉ A ∪ B, ∃ y ∉ A ∪ B, x ≠ y ∧
      (∀ a ∈ A, G.Adj x a ∧ ¬G.Adj y a) ∧ (∀ b ∈ B, G.Adj y b ∧ ¬G.Adj x b) ∧
      ((G ⊔ edge x y).induce (insert x (insert y (A ∪ B)))).IsPerfect := by
  obtain ⟨x, hx, hxA, hxB⟩ := h.exists_complete_anticomplete hG
  obtain ⟨y, hy, hyB, hyA⟩ := h.symm.exists_complete_anticomplete hG
  rw [Set.union_comm] at hy
  obtain ⟨⟨a, ha, -⟩, -⟩ := h.exists_adj_and_not_adj hG
  have hxy : x ≠ y := fun e ↦ hyA a ha (e ▸ hxA a ha)
  refine ⟨x, hx, y, hy, hxy, fun z hz ↦ ⟨hxA z hz, hyA z hz⟩,
    fun z hz ↦ ⟨hyB z hz, hxB z hz⟩, ?_⟩
  apply hG.isPerfect_induce_sup_edge_of_antitwins (by simp) (by simp) hxy
  intro w hw hwx hwy
  simp only [Set.mem_insert_iff, hwx, hwy, false_or] at hw
  rw [adj_comm G w x, adj_comm G w y]
  rcases hw with hw | hw
  · simp [hxA w hw, hyA w hw]
  · simp [hxB w hw, hyB w hw]

end IsHomogeneousPair

end SimpleGraph
