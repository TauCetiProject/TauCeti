/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Berge

/-!
# The Roussel–Rubio lemma for stable sets

An edge is complete to a set if both ends are adjacent to every vertex in the set.
For an induced path in a Berge graph with both ends complete to a stable set,
the number of complete edges has the parity of the length of the path, unless the path
is odd and the stable set contains a leap. A leap records the two precise neighbourhoods
on the path that can obstruct the parity conclusion.

We follow the stable-set argument of Trotignon. Mark the vertices with a neighbour in
the set. In the absence of the exception, every odd interval between consecutive marks
is a single edge whose ends have a common neighbour in the set. This counts the union
of the edge sets seen by individual vertices. Inclusion–exclusion then gives the parity
for their intersection. Only finitely many witnesses are needed even for infinite sets.

## References

* N. Trotignon, *Perfect graphs: a survey*, Lemma 7.1, pp. 20–23.
* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph
  theorem*, Annals of Mathematics 164 (2006), 2.1, p. 60.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v s t a b : V} {X Y : Set V}

namespace Walk

open Classical in
/-- The distinct edges of a walk with both ends adjacent to every vertex of `X`. -/
noncomputable def completeEdges (p : G.Walk u v) (X : Set V) : Finset (Sym2 V) :=
  p.edges.toFinset.filter fun e ↦ ∀ w ∈ e, ∀ x ∈ X, G.Adj w x

variable {p : G.Walk u v}

@[simp]
theorem mem_completeEdges {e : Sym2 V} :
    e ∈ p.completeEdges X ↔ e ∈ p.edges ∧ ∀ w ∈ e, ∀ x ∈ X, G.Adj w x := by
  simp [completeEdges]

@[simp]
theorem completeEdges_nil (X : Set V) : (nil : G.Walk u u).completeEdges X = ∅ := by
  ext
  simp

@[simp]
theorem completeEdges_empty [DecidableEq V] (p : G.Walk u v) :
    p.completeEdges ∅ = p.edges.toFinset := by
  ext
  simp

/-- Enlarging the set of required neighbours can only remove complete edges. -/
theorem completeEdges_anti (p : G.Walk u v) (h : X ⊆ Y) :
    p.completeEdges Y ⊆ p.completeEdges X := by
  intro e he
  obtain ⟨hem, hall⟩ := mem_completeEdges.mp he
  exact mem_completeEdges.mpr ⟨hem, fun w hw x hx ↦ hall w hw x (h hx)⟩

/-- The edges complete to a union are those complete to both sets. -/
@[simp]
theorem completeEdges_union [DecidableEq V] (p : G.Walk u v) (X Y : Set V) :
    p.completeEdges (X ∪ Y) = p.completeEdges X ∩ p.completeEdges Y := by
  ext e
  simp only [mem_completeEdges, Finset.mem_inter, Set.forall_mem_union, forall_and]
  tauto

@[simp]
theorem completeEdges_reverse (p : G.Walk u v) (X : Set V) :
    p.reverse.completeEdges X = p.completeEdges X := by
  ext
  simp

@[simp]
theorem completeEdges_rotate [DecidableEq V] (c : G.Walk u u) (h : v ∈ c.support) (X : Set V) :
    (c.rotate v h).completeEdges X = c.completeEdges X := by
  ext
  simp [(c.rotate_edges v h).perm.mem_iff]

@[simp]
theorem completeEdges_append [DecidableEq V] (p : G.Walk u s) (q : G.Walk s v) (X : Set V) :
    (p.append q).completeEdges X = p.completeEdges X ∪ q.completeEdges X := by
  ext
  simp [or_and_right]

/-- A walk whose complete vertices are among two given nonadjacent vertices has no complete edge. -/
theorem completeEdges_eq_empty_of_forall_eq_or_eq (hab : ¬G.Adj a b)
    (h : ∀ w ∈ p.support, (∀ x ∈ X, G.Adj w x) → w = a ∨ w = b) : p.completeEdges X = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
  induction e using Sym2.inductionOn with | _ x y =>
  obtain ⟨hem, hall⟩ := mem_completeEdges.mp he
  have hxy := p.adj_of_mem_edges hem
  have hx := h x (fst_mem_support_of_mem_edges _ hem) (hall x (by simp))
  have hy := h y (snd_mem_support_of_mem_edges _ hem) (hall y (by simp))
  grind [G.adj_symm hxy, hxy.ne]

/-- Splitting a trail counts each complete edge in exactly one of the two pieces. -/
theorem card_completeEdges_append {p : G.Walk u s} {q : G.Walk s v}
    (h : (p.append q).IsTrail) (X : Set V) :
    ((p.append q).completeEdges X).card = (p.completeEdges X).card + (q.completeEdges X).card := by
  classical
  rw [completeEdges_append, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun _ hp hq ↦
    ((isTrail_append p q).mp h).2.2 (mem_completeEdges.mp hp).1 (mem_completeEdges.mp hq).1

/-- Completeness of the edges of a walk to an arbitrary set can be tested on a
finite subset. This lets finite parity arguments apply to infinite sets. -/
theorem exists_finite_subset_completeEdges_eq (p : G.Walk u v) (X : Set V) :
    ∃ Y ⊆ X, Y.Finite ∧ p.completeEdges Y = p.completeEdges X := by
  classical
  let D := p.edgeSet \ (p.completeEdges X : Set (Sym2 V))
  have hd : D.Finite := p.finite_edgeSet.sdiff
  have hw (e : D) : ∃ x ∈ X, ∃ w ∈ e.val, ¬G.Adj w x := by
    by_contra! h
    exact e.property.2 (mem_completeEdges.mpr ⟨mem_edgeSet.mp e.property.1,
      fun w hw x hx ↦ h x hx w hw⟩)
  choose f hf hbad using hw
  have : Finite D := hd.to_subtype
  have hsub : Set.range f ⊆ X := Set.range_subset_iff.mpr hf
  refine ⟨_, hsub, Set.finite_range f, Finset.Subset.antisymm ?_ (p.completeEdges_anti hsub)⟩
  intro e he
  by_contra hn
  obtain ⟨hem, hall⟩ := mem_completeEdges.mp he
  let d : D := ⟨e, mem_edgeSet.mpr hem, hn⟩
  obtain ⟨w, hw, h⟩ := hbad d
  exact h (hall w hw _ (Set.mem_range_self d))

/-- A leap for a path of length at least two consists of two distinct nonadjacent
outside vertices. Each sees both ends and just one more vertex, the second for the
first vertex of the leap and the penultimate for the other. -/
structure IsLeap (p : G.Walk u v) (a b : V) : Prop where
  /-- The walk has at least two edges. -/
  two_le_length : 2 ≤ p.length
  /-- The first vertex is outside the path. -/
  left_notMem : a ∉ p.support
  /-- The second vertex is outside the path. -/
  right_notMem : b ∉ p.support
  /-- The pair forms an edge of the complement. -/
  compl_adj : Gᶜ.Adj a b
  /-- Neighbours of the first vertex along the path. -/
  adj_left : ∀ w ∈ p.support, G.Adj w a ↔ w = u ∨ w = p.snd ∨ w = v
  /-- Neighbours of the second vertex along the path. -/
  adj_right : ∀ w ∈ p.support, G.Adj w b ↔ w = u ∨ w = p.penultimate ∨ w = v

/-- Reversing the path exchanges the roles of the two vertices of a leap. -/
theorem IsLeap.reverse (h : p.IsLeap a b) : p.reverse.IsLeap b a where
  two_le_length := by simpa using h.two_le_length
  left_notMem := by simpa using h.right_notMem
  right_notMem := by simpa using h.left_notMem
  compl_adj := h.compl_adj.symm
  adj_left w hw := by
    rw [h.adj_right w (by simpa using hw)]
    simp [or_comm, or_left_comm]
  adj_right w hw := by
    rw [h.adj_left w (by simpa using hw)]
    simp [or_comm, or_left_comm]

@[simp]
theorem isLeap_reverse_iff : p.reverse.IsLeap a b ↔ p.IsLeap b a :=
  ⟨fun h ↦ by simpa using h.reverse, IsLeap.reverse⟩

/-- On a path, the neighbours of the first vertex of a leap are at positions `0`, `1` and
`p.length`. -/
theorem IsLeap.getVert_adj_left_iff (h : p.IsLeap a b) (hp : p.IsPath) {i : ℕ}
    (hi : i ≤ p.length) : G.Adj (p.getVert i) a ↔ i = 0 ∨ i = 1 ∨ i = p.length := by
  have := h.two_le_length
  rw [h.adj_left _ (p.getVert_mem_support i), hp.getVert_eq_start_iff hi,
    hp.getVert_eq_end_iff hi, snd, hp.getVert_injOn.eq_iff hi (by simp; omega)]

/-- On a path, the neighbours of the second vertex of a leap are at positions `0`,
`p.length - 1` and `p.length`. -/
theorem IsLeap.getVert_adj_right_iff (h : p.IsLeap a b) (hp : p.IsPath) {i : ℕ}
    (hi : i ≤ p.length) : G.Adj (p.getVert i) b ↔ i = 0 ∨ i = p.length - 1 ∨ i = p.length := by
  rw [h.adj_right _ (p.getVert_mem_support i), hp.getVert_eq_start_iff hi,
    hp.getVert_eq_end_iff hi, penultimate, hp.getVert_injOn.eq_iff hi (by simp)]

/-- A leap on a path of length three gives an antipath of length three between
the two internal vertices, with precisely the leap as interior (CRST 2.1). -/
theorem IsLeap.exists_isInducedPath_compl (h : p.IsLeap a b) (hp : p.IsPath)
    (hl : p.length = 3) :
    ∃ q : Gᶜ.Walk p.snd p.penultimate, q.IsInducedPath ∧ q.length = 3 ∧ q.interior = {a, b} := by
  have hm : G.Adj p.snd p.penultimate := by
    simpa only [snd, penultimate, hl] using p.adj_getVert_succ (i := 1) (by omega)
  have hs : p.snd ∈ p.support := p.getVert_mem_support _
  have ht : p.penultimate ∈ p.support := p.getVert_mem_support _
  have inner {i : ℕ} (hi : 0 < i) (hi' : i < p.length) :
      p.getVert i ≠ u ∧ p.getVert i ≠ v := by
    rw [Ne, Ne, hp.getVert_eq_start_iff hi'.le, hp.getVert_eq_end_iff hi'.le]
    omega
  have hs' : p.snd ≠ u ∧ p.snd ≠ v := inner (by decide : 0 < 1) (by omega)
  have ht' : p.penultimate ≠ u ∧ p.penultimate ≠ v :=
    inner (i := p.length - 1) (by omega) (by omega)
  have hsb : Gᶜ.Adj p.snd b := by
    refine ⟨ne_of_mem_of_not_mem hs h.right_notMem, ?_⟩
    simp [h.adj_right _ hs, hs'.1, hs'.2, hm.ne]
  have hat : Gᶜ.Adj a p.penultimate := by
    refine Adj.symm ⟨ne_of_mem_of_not_mem ht h.left_notMem, ?_⟩
    simp [h.adj_left _ ht, ht'.1, ht'.2, hm.ne.symm]
  have hsa := (h.adj_left _ hs).mpr (Or.inr (Or.inl rfl))
  have htb := (h.adj_right _ ht).mpr (Or.inr (Or.inl rfl))
  have hq := h.compl_adj.symm.isInducedPath_toWalk.cons_concat hsb hat
    (by simpa using hm) (by simp [hsb.ne, hsa.ne]) (by simp [hat.ne.symm, htb.ne])
    (by simp [hsa.symm]) (by simp [htb.symm])
  refine ⟨_, hq, by simp, ?_⟩
  ext w
  simp only [mem_interior, support_concat, support_cons, support_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, Set.mem_insert_iff, Set.mem_singleton_iff]
  grind

/-- An indexed edge is complete exactly when both vertices see all of `X`. -/
@[simp high]
theorem mk_getVert_mem_completeEdges_iff {i : ℕ} (hi : i < p.length) :
    s(p.getVert i, p.getVert (i + 1)) ∈ p.completeEdges X ↔
      (∀ w ∈ X, G.Adj (p.getVert i) w) ∧ ∀ w ∈ X, G.Adj (p.getVert (i + 1)) w := by
  rw [mem_completeEdges, and_iff_right (p.mk_mem_edges_iff_exists.mpr ⟨i, hi, rfl⟩)]
  simp

/-- A walk with a complete edge has consecutive positions that both see all of `X`. -/
theorem exists_complete_positions (p : G.Walk u v) (he : (p.completeEdges X).Nonempty) :
    ∃ i < p.length, (∀ w ∈ X, G.Adj (p.getVert i) w) ∧
      ∀ w ∈ X, G.Adj (p.getVert (i + 1)) w := by
  obtain ⟨e, he⟩ := he
  induction e using Sym2.inductionOn with | _ x y =>
  obtain ⟨i, hil, hei⟩ := p.mk_mem_edges_iff_exists.mp (mem_completeEdges.mp he).1
  rw [← hei, mk_getVert_mem_completeEdges_iff hil] at he
  exact ⟨i, hil, he⟩

/-- If no internal vertex sees all of `X`, a path with a complete edge has length one
and exactly one complete edge. -/
theorem IsPath.length_eq_one_and_card_completeEdges_eq_one (hp : p.IsPath)
    (hi : ∀ w ∈ p.interior, ¬∀ z ∈ X, G.Adj w z)
    (he : (p.completeEdges X).Nonempty) :
    p.length = 1 ∧ (p.completeEdges X).card = 1 := by
  obtain ⟨i, hil, hiX, hiX'⟩ := p.exists_complete_positions he
  have hl : p.length = 1 := by
    by_contra hn
    by_cases h : i = 0
    · exact hi _ ((hp.getVert_mem_interior_iff (i := i + 1)).mpr (by omega)) hiX'
    · exact hi _ ((hp.getVert_mem_interior_iff (i := i)).mpr (by omega)) hiX
  have hle := Finset.card_le_card (p.completeEdges_anti (Set.empty_subset X))
  classical
  rw [completeEdges_empty, List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
    length_edges] at hle
  have hpos := Finset.card_pos.mpr he
  exact ⟨hl, by omega⟩

/-- If the number of complete edges is even and the three deletion counts are odd,
deleting both vertices makes some edge complete that neither deletion alone does. -/
theorem exists_extra_completeEdge (p : G.Walk u v) (hab : a ≠ b)
    (hem : Even (p.completeEdges X).card)
    (ha : Odd (p.completeEdges (X \ {a})).card)
    (hb : Odd (p.completeEdges (X \ {b})).card)
    (hab' : Odd (p.completeEdges (X \ {a, b})).card) :
    ∃ e ∈ p.completeEdges (X \ {a, b}), e ∉ p.completeEdges (X \ {a}) ∧
      e ∉ p.completeEdges (X \ {b}) := by
  classical
  let A := p.completeEdges (X \ {a})
  let B := p.completeEdges (X \ {b})
  have hi : A ∩ B = p.completeEdges X := by
    have he : (X \ {a}) ∪ (X \ {b}) = X := by grind
    rw [← completeEdges_union, he]
  have heven : Even (A ∪ B).card := by
    have h := ha.add_odd hb
    rw [← Finset.card_union_add_card_inter A B, hi, Nat.even_add] at h
    exact h.mpr hem
  have hsub : A ∪ B ⊆ p.completeEdges (X \ {a, b}) :=
    Finset.union_subset (p.completeEdges_anti (by grind)) (p.completeEdges_anti (by grind))
  have hlt := lt_of_le_of_ne (Finset.card_le_card hsub) fun h ↦
    Nat.not_even_iff_odd.mpr hab' (h ▸ heven)
  obtain ⟨e, he, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨e, he, by simpa only [Finset.mem_union, not_or] using hn⟩

end Walk

open Walk

namespace IsBerge

variable {p : G.Walk u v} {q : G.Walk s t}

/-! ### Odd intervals between consecutive marks -/

private theorem leap_of_odd_interval (hG : G.IsBerge) (hp : p.IsInducedPath)
    (hsub : q.IsSubwalk p) (ho : Odd q.length)
    (hab : Gᶜ.Adj a b) (hua : G.Adj u a) (hub : G.Adj u b) (hva : G.Adj v a)
    (hvb : G.Adj v b) (hsa : G.Adj s a) (htb : G.Adj t b)
    (hna : ∀ w ∈ q.support, G.Adj w a → w = s)
    (hnb : ∀ w ∈ q.support, G.Adj w b → w = t) :
    Odd p.length ∧ 3 ≤ p.length ∧ p.IsLeap a b := by
  have sees {z : V} (hza : G.Adj z a) (hzb : G.Adj z b) :=
    hG.exists_mem_support_adj_of_odd_interval
      (hp.of_isSubwalk hsub) ho hab hsa htb hna hnb hza hzb
  obtain ⟨hu, huq⟩ := sees hua hub
  obtain ⟨hv, hvq⟩ := sees hva hvb
  obtain ⟨hl, hs, ht, hi⟩ := hp.interior_eq_of_isSubwalk hsub hu hv huq hvq
  have hcover (w : V) (hw : w ∈ p.support) : w = u ∨ w ∈ q.support ∨ w = v := by
    rw [mem_support_iff_eq_or_mem_interior, hi, Set.mem_ofPred_eq] at hw
    exact hw.imp_right Or.symm
  have hlen : 3 ≤ p.length := by have := ho.pos; omega
  have hne : p.length ≠ 2 := by omega
  refine ⟨hl ▸ ho.add_even even_two, hlen, by omega,
    fun h ↦ hne (hp.length_eq_two_of_mem_support h hua hva),
    fun h ↦ hne (hp.length_eq_two_of_mem_support h hub hvb), hab, ?_, ?_⟩
  · intro w hw
    rw [← hs]
    exact ⟨fun h ↦ (hcover w hw).imp_right fun h' ↦ h'.imp_left fun hq ↦ hna w hq h,
      by rintro (rfl | rfl | rfl) <;> assumption⟩
  · intro w hw
    rw [← ht]
    exact ⟨fun h ↦ (hcover w hw).imp_right fun h' ↦ h'.imp_left fun hq ↦ hnb w hq h,
      by rintro (rfl | rfl | rfl) <;> assumption⟩

private theorem exists_common_of_odd_interval (hG : G.IsBerge) (hp : p.IsInducedPath)
    (hX : G.IsIndepSet X)
    (hu : ∀ x ∈ X, G.Adj u x) (hv : ∀ x ∈ X, G.Adj v x)
    (hn : ¬(Odd p.length ∧ 3 ≤ p.length ∧ ∃ a ∈ X, ∃ b ∈ X, p.IsLeap a b))
    (hsub : q.IsSubwalk p) (ho : Odd q.length)
    (hs : ∃ a ∈ X, G.Adj s a) (ht : ∃ b ∈ X, G.Adj t b)
    (hi : ∀ w ∈ q.interior, ∀ x ∈ X, ¬G.Adj w x) :
    ∃ x ∈ X, G.Adj s x ∧ G.Adj t x := by
  by_contra! h
  obtain ⟨a, ha, hsa⟩ := hs
  obtain ⟨b, hb, htb⟩ := ht
  have hab : a ≠ b := by rintro rfl; exact h a ha hsa htb
  obtain ⟨hodd, hlen, hleap⟩ := hG.leap_of_odd_interval hp hsub ho
    ⟨hab, hX ha hb hab⟩
    (hu _ ha) (hu _ hb) (hv _ ha) (hv _ hb) hsa htb (by
      intro w hw hwa
      by_contra hws
      exact hi w (mem_interior.mpr ⟨hw, hws, fun he ↦ h a ha hsa (he ▸ hwa)⟩) a ha hwa)
    (by
      intro w hw hwb
      by_contra hwt
      exact hi w (mem_interior.mpr ⟨hw, fun he ↦ h b hb (he ▸ hwb) htb, hwt⟩) b hb hwb)
  exact hn ⟨hodd, hlen, a, ha, b, hb, hleap⟩

/-! ### Counting the edges with a common neighbour -/

open Classical in
private noncomputable def seenEdges (p : G.Walk u v) (X : Set V) : Finset (Sym2 V) :=
  p.edges.toFinset.filter fun e ↦ ∃ x ∈ X, ∀ w ∈ e, G.Adj w x

private theorem mem_seenEdges {e : Sym2 V} :
    e ∈ seenEdges p X ↔ e ∈ p.edges ∧ ∃ x ∈ X, ∀ w ∈ e, G.Adj w x := by
  simp [seenEdges]

private theorem card_seenEdges_append {l : G.Walk u s} {r : G.Walk s v}
    (h : (l.append r).IsTrail) :
    (seenEdges (l.append r) X).card = (seenEdges l X).card + (seenEdges r X).card := by
  classical
  have he : seenEdges (l.append r) X = seenEdges l X ∪ seenEdges r X := by
    simp only [seenEdges, edges_append, List.toFinset_append, Finset.filter_union]
  rw [he, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun _ hl hr ↦
    ((isTrail_append l r).mp h).2.2 (mem_seenEdges.mp hl).1 (mem_seenEdges.mp hr).1

private theorem seenEdges_eq_empty_of_interval (hq : q.IsPath)
    (hi : ∀ w ∈ q.interior, ∀ x ∈ X, ¬G.Adj w x) (hl : q.length ≠ 1) :
    seenEdges q X = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  rintro e he
  obtain ⟨he, x, hx, hadj⟩ := mem_seenEdges.mp he
  have ends (w : V) (hw : w ∈ e) : w = s ∨ w = t := by
    have hm := mem_support_of_mem_edges he hw
    exact (mem_support_iff_eq_or_mem_interior.mp hm).elim Or.inl fun h ↦
      Or.inr (h.resolve_right fun h' ↦ hi w h' x hx (hadj w hw))
  obtain ⟨y, z⟩ := e
  have hy := ends y (Sym2.mem_mk_left _ _)
  have hz := ends z (Sym2.mem_mk_right _ _)
  have hyz := (q.adj_of_mem_edges he).ne
  apply hl
  apply hq.length_eq_one_of_mem_edges
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> first
    | contradiction
    | exact he
    | exact Sym2.eq_swap ▸ he

private theorem even_card_seenEdges_interval (hG : G.IsBerge) (hp : p.IsInducedPath)
    (hX : G.IsIndepSet X)
    (hu : ∀ x ∈ X, G.Adj u x) (hv : ∀ x ∈ X, G.Adj v x)
    (hn : ¬(Odd p.length ∧ 3 ≤ p.length ∧ ∃ a ∈ X, ∃ b ∈ X, p.IsLeap a b))
    (hsub : q.IsSubwalk p) (hs : ∃ a ∈ X, G.Adj s a) (ht : ∃ b ∈ X, G.Adj t b)
    (hi : ∀ w ∈ q.interior, ∀ x ∈ X, ¬G.Adj w x) :
    Even (seenEdges q X).card ↔ Even q.length := by
  have hq := hp.of_isSubwalk hsub
  rcases Nat.even_or_odd q.length with he | ho
  · rw [seenEdges_eq_empty_of_interval hq.isPath hi (by rintro h; simp [h] at he)]
    simp [he]
  obtain ⟨x, hx, hsx, htx⟩ :=
    hG.exists_common_of_odd_interval hp hX hu hv hn hsub ho hs ht hi
  have hl : q.length = 1 := by
    have hmod := Nat.odd_iff.mp ho
    by_contra hn
    obtain ⟨w, hw, h⟩ := hG.exists_mem_interior_adj hq ho (by omega) hsx htx
    exact hi w hw x hx h
  have hmem := hq.isChordless.mem_edges q.start_mem_support q.end_mem_support
    (adj_of_length_eq_one hl)
  have hseen : seenEdges q X = {s(s, t)} := by
    ext e
    rw [mem_seenEdges, hq.isPath.eq_adj_toWalk_of_mem_edges hmem, Adj.edges_toWalk,
      List.mem_singleton, Finset.mem_singleton]
    refine and_iff_left_of_imp fun he ↦ ⟨x, hx, ?_⟩
    rw [he]
    simp [Sym2.mem_iff, hsx, htx]
  simp [hseen, hl]

private theorem even_card_seenEdges_subwalk (hG : G.IsBerge) (hp : p.IsInducedPath)
    (hX : G.IsIndepSet X)
    (hu : ∀ x ∈ X, G.Adj u x) (hv : ∀ x ∈ X, G.Adj v x)
    (hn : ¬(Odd p.length ∧ 3 ≤ p.length ∧ ∃ a ∈ X, ∃ b ∈ X, p.IsLeap a b))
    {s t : V} {q : G.Walk s t} (hsub : q.IsSubwalk p)
    (hs : ∃ a ∈ X, G.Adj s a) (ht : ∃ b ∈ X, G.Adj t b) :
    Even (seenEdges q X).card ↔ Even q.length := by
  classical
  by_cases hi : ∀ w ∈ q.interior, ∀ x ∈ X, ¬G.Adj w x
  · exact hG.even_card_seenEdges_interval hp hX hu hv hn hsub hs ht hi
  push Not at hi
  obtain ⟨w, hw, hwX⟩ := hi
  obtain ⟨hw, _hws, _hwt⟩ := mem_interior.mp hw
  have hl := hG.even_card_seenEdges_subwalk hp hX hu hv hn
    ((q.isSubwalk_takeUntil hw).trans hsub) hs hwX
  have hr := hG.even_card_seenEdges_subwalk hp hX hu hv hn
    ((q.isSubwalk_dropUntil hw).trans hsub) hwX ht
  have htrail := (hp.of_isSubwalk hsub).isPath.isTrail
  rw [← q.take_spec hw] at htrail ⊢
  rw [card_seenEdges_append htrail, length_append, Nat.even_add, Nat.even_add, hl, hr]
termination_by q.length
decreasing_by
  classical
  · exact length_takeUntil_lt_length hw _hwt
  · exact length_dropUntil_lt_length hw _hws

/-! ### Inclusion–exclusion -/

-- Intersect the union for Y with the requirements from A. Adding one requirement
-- uses inclusion–exclusion for Y and the singleton containing the new vertex.
open Classical in
private theorem even_card_inter_seenEdges
    (h : ∀ Y ⊆ X, Y.Nonempty → (Even (seenEdges p Y).card ↔ Even p.length))
    {A : Set V} (hA : A.Finite) (hAX : A ⊆ X) (hY : Y ⊆ X) (hne : Y.Nonempty) :
    Even (p.completeEdges A ∩ seenEdges p Y).card ↔ Even p.length := by
  induction A, hA using Set.Finite.induction_on generalizing Y with
  | empty =>
    have he : p.completeEdges ∅ ∩ seenEdges p Y = seenEdges p Y := by
      ext e
      simp [mem_seenEdges]
    rw [he]
    exact h Y hY hne
  | @insert a A _ _ ih =>
    obtain ⟨ha, hA⟩ := Set.insert_subset_iff.mp hAX
    let F (Z : Set V) := p.completeEdges A ∩ seenEdges p Z
    have hun : F Y ∪ F {a} = F (insert a Y) := by
      ext e
      simp only [F, Finset.mem_inter, Finset.mem_union, mem_seenEdges, Set.exists_mem_insert,
        Set.mem_singleton_iff, exists_eq_left]
      rw [← and_or_left, ← and_or_left, or_comm]
    have hint : F Y ∩ F {a} = p.completeEdges (insert a A) ∩ seenEdges p Y := by
      rw [Set.insert_eq, completeEdges_union]
      ext e
      simp only [F, Finset.mem_inter, mem_seenEdges, mem_completeEdges,
        Set.mem_singleton_iff, exists_eq_left, forall_eq]
      tauto
    have he := Finset.card_union_add_card_inter (F Y) (F {a})
    rw [hun, hint] at he
    have hz := congrArg Even he
    simp only [F, Nat.even_add, ih hA hY hne, ih hA (Set.singleton_subset_iff.mpr ha)
      (Set.singleton_nonempty a), ih hA (Set.insert_subset ha hY) (Set.insert_nonempty a Y)] at hz
    tauto

end IsBerge

/-- **Roussel–Rubio parity lemma for stable sets** (Trotignon, Lemma 7.1).
In a Berge graph, let an induced path have both ends complete to a stable set.
The number of edges complete to the set has the parity of the path length unless
the path is odd of length at least three and the set contains a leap. -/
theorem IsBerge.rousselRubio_of_isIndepSet (hG : G.IsBerge) (hX : G.IsIndepSet X)
    {p : G.Walk u v} (hp : p.IsInducedPath)
    (hu : ∀ x ∈ X, G.Adj u x) (hv : ∀ x ∈ X, G.Adj v x) :
    (Even (p.completeEdges X).card ↔ Even p.length) ∨
      (Odd p.length ∧ 3 ≤ p.length ∧ ∃ a ∈ X, ∃ b ∈ X, p.IsLeap a b) := by
  classical
  refine or_iff_not_imp_right.mpr fun hn ↦ ?_
  rcases X.eq_empty_or_nonempty with rfl | hne
  · rw [completeEdges_empty, List.toFinset_card_of_nodup hp.isPath.isTrail.edges_nodup,
      length_edges]
  have hun (Y : Set V) (hY : Y ⊆ X) (hy : Y.Nonempty) :
      Even (IsBerge.seenEdges p Y).card ↔ Even p.length := by
    obtain ⟨x, hx⟩ := hy
    refine hG.even_card_seenEdges_subwalk hp (hX.mono hY)
      (fun y h ↦ hu y (hY h)) (fun y h ↦ hv y (hY h))
      ?_ (isSubwalk_rfl p) ⟨x, hx, hu _ (hY hx)⟩ ⟨x, hx, hv _ (hY hx)⟩
    rintro ⟨ho, hl, a, ha, b, hb, h⟩
    exact hn ⟨ho, hl, a, hY ha, b, hY hb, h⟩
  obtain ⟨A, hAX, hA, he⟩ := p.exists_finite_subset_completeEdges_eq X
  have h := IsBerge.even_card_inter_seenEdges hun hA hAX (Set.Subset.refl X) hne
  have hs : p.completeEdges X ⊆ IsBerge.seenEdges p X := by
    obtain ⟨x, hx⟩ := hne
    intro e he
    obtain ⟨hem, hall⟩ := mem_completeEdges.mp he
    exact IsBerge.mem_seenEdges.mpr ⟨hem, x, hx, fun w hw ↦ hall w hw x hx⟩
  rwa [he, Finset.inter_eq_left.mpr hs] at h

end SimpleGraph
