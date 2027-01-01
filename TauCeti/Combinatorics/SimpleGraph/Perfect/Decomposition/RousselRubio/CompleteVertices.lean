/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Decomposition.RousselRubio.Parity

/-!
# Complete vertices on paths and holes of a Berge graph

Let `X` be an anticonnected set of vertices of a Berge graph. Call a vertex complete if it is
adjacent to every vertex of `X`, and an edge complete if both its ends are. The Roussel–Rubio
lemma counts the complete edges of an induced path with complete ends. This file draws the
consequences for a path that lies in a longer path or in a hole, and for complete vertices
outside the path.

In either exceptional case of the lemma no interior vertex of the path is complete, and every
complete vertex has a neighbour in the interior. A vertex of a longer induced path, or of a hole,
that has a neighbour in the interior of a segment lies on that segment. So the exceptional cases
occur only if the ends of the segment are the only complete vertices, and in all other cases the
number of complete edges has the parity of the length, just as for a single vertex in place of `X`.

## Main results

* `SimpleGraph.IsBerge.exists_mem_interior_adj_of_completeEdges_eq_empty`: if an odd induced path
  with complete ends has no complete edge, every complete vertex has a neighbour in its interior.
* `SimpleGraph.IsBerge.adj_or_adj_snd_or_forall_adj_iff_eq_penultimate`: for such a path, a
  complete vertex is adjacent to one of the first two vertices, or has the penultimate vertex as
  its only neighbour in the interior.
* `SimpleGraph.IsBerge.even_card_completeEdges_iff_or_of_isSubwalk` and
  `SimpleGraph.IsBerge.even_card_completeEdges_iff_or_of_isHole_append`: on a segment with
  complete ends of an induced path or of a hole, the number of complete edges has the parity of the
  length, unless the ends are the only complete vertices of the whole path or hole.
* `SimpleGraph.IsBerge.even_card_completeEdges_or_of_isHole`: a hole has an even number of complete
  edges, or exactly two complete vertices, which are adjacent.

## References

* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*,
  Annals of Mathematics 164 (2006), 2.2, 2.3 and 2.5, pp. 60–62. In 2.5 the set has to be
  anticonnected, which is not stated there.
-/

public section

namespace SimpleGraph.IsBerge

open Walk

variable {V : Type*} {G : SimpleGraph V} {X : Set V} {u v s t z : V}

/-- On an induced path with both ends complete to an anticonnected set, the number of complete
edges has the parity of the length, or no interior vertex is complete and every complete vertex has
a neighbour in the interior. -/
theorem even_card_completeEdges_iff_or_forall_exists_adj (hG : G.IsBerge)
    (hc : (Gᶜ.induce X).Preconnected) {p : G.Walk u v} (hp : p.IsInducedPath)
    (hu : ∀ x ∈ X, G.Adj u x) (hv : ∀ x ∈ X, G.Adj v x) :
    (Even (p.completeEdges X).card ↔ Even p.length) ∨
      ∀ z, (∀ x ∈ X, G.Adj z x) → z ∉ p.interior ∧ ∃ w ∈ p.interior, G.Adj w z := by
  refine (hG.rousselRubio_parity hc hp hu hv).imp_right fun h z hz ↦
    ⟨fun hzp ↦ ?_, hG.exists_mem_interior_adj_of_leap_or_antipath hp h hz⟩
  obtain ⟨hzs, hzu, hzv⟩ := mem_interior.mp hzp
  obtain ⟨i, rfl, hi⟩ := mem_support_iff_exists_getVert.mp hzs
  have hi' := hp.isPath.getVert_mem_interior_iff.mp hzp
  rcases h with ⟨-, hl, a, ha, b, hb, h⟩ | ⟨hl, q, hq, ho, hqX⟩
  · have h₁ := (h.getVert_adj_left_iff hp.isPath hi).mp (hz a ha)
    have h₂ := (h.getVert_adj_right_iff hp.isPath hi).mp (hz b hb)
    omega
  · have hst : G.Adj p.snd p.penultimate := by
      simpa only [snd, penultimate, hl] using p.adj_getVert_succ (i := 1) (by omega)
    have hn : 2 ≤ q.length := by
      have h₁ : q.length ≠ 1 := fun h ↦ (adj_of_length_eq_one h).2 hst
      have := ho.pos
      omega
    have hsnd := (hq.isPath.getVert_mem_interior_iff (i := 1)).mpr (by omega)
    have hpen := (hq.isPath.getVert_mem_interior_iff (i := q.length - 1)).mpr (by omega)
    have hnil : ¬q.Nil := not_nil_iff_lt_length.mpr (by omega)
    obtain rfl | rfl : i = 1 ∨ i = p.length - 1 := by omega
    · exact (q.adj_snd hnil).2 (hz _ (hqX hsnd))
    · exact (q.adj_penultimate hnil).2 (hz _ (hqX hpen)).symm

/-- **Chudnovsky, Robertson, Seymour and Thomas, 2.2.** In a Berge graph, let an odd induced path
have both ends complete to an anticonnected set and no complete edge. Then every vertex complete to
the set has a neighbour in the interior of the path. -/
theorem exists_mem_interior_adj_of_completeEdges_eq_empty (hG : G.IsBerge)
    (hc : (Gᶜ.induce X).Preconnected) {p : G.Walk u v} (hp : p.IsInducedPath) (ho : Odd p.length)
    (hu : ∀ x ∈ X, G.Adj u x) (hv : ∀ x ∈ X, G.Adj v x) (he : p.completeEdges X = ∅)
    (hz : ∀ x ∈ X, G.Adj z x) : ∃ w ∈ p.interior, G.Adj w z := by
  refine ((hG.even_card_completeEdges_iff_or_forall_exists_adj hc hp hu hv).resolve_left
    fun h ↦ ?_) z hz |>.2
  exact Nat.not_even_iff_odd.mpr ho (h.mp (by simp [he]))

-- Adjacent vertices `z` and `a` whose only neighbours among the positions from `k` to `i` are `i`
-- and `k` respectively close that segment to a hole.
private theorem even_add_three_of_adj (hG : G.IsBerge) {p : G.Walk u v} {a : V}
    (hp : p.IsInducedPath) {k i : ℕ} (hki : k < i) (hil : i ≤ p.length) (hza : G.Adj z a)
    (hzp : ∀ j, k ≤ j → j ≤ i → p.getVert j ≠ z) (hap : a ∉ p.support)
    (hz : ∀ j, k ≤ j → j ≤ i → (G.Adj (p.getVert j) z ↔ j = i))
    (ha : ∀ j, k ≤ j → j ≤ i → (G.Adj (p.getVert j) a ↔ j = k)) : Even (i - k + 3) := by
  have mem {w : V} (hw : w ∈ ((p.take i).drop k).support) :
      ∃ j, k ≤ j ∧ j ≤ i ∧ p.getVert j = w := by
    obtain ⟨j, rfl, -⟩ := mem_support_iff_exists_getVert.mp hw
    exact ⟨min i (k + j), by omega, by omega, by simp [take_getVert, drop_getVert]⟩
  have hk : (p.take i).getVert k = p.getVert k := by rw [take_getVert, min_eq_right hki.le]
  have hole := ((hp.take i).drop k).isHole_concat_concat_concat (w := z) (x := a)
    (by simp; omega) ((hz i hki.le le_rfl).mpr rfl) hza
    (by rw [hk]; exact ((ha k le_rfl hki.le).mpr rfl).symm)
    (fun hw ↦ by obtain ⟨j, hj, hj', h⟩ := mem hw; exact hzp j hj hj' h)
    (fun hw ↦ by obtain ⟨j, -, -, h⟩ := mem hw; exact hap (h ▸ p.getVert_mem_support j))
    (fun w hw hwz ↦ by
      obtain ⟨j, hj, hj', rfl⟩ := mem hw
      rw [(hz j hj hj').mp hwz])
    (fun w hw hwa ↦ by
      obtain ⟨j, hj, hj', rfl⟩ := mem hw
      rw [(ha j hj hj').mp hwa, hk])
  have he := hG.even_length_of_isHole hole
  simpa [min_eq_left hil, Nat.add_assoc] using he

-- Were the first neighbour of `z` on the path before the penultimate vertex, closing up through `z`
-- and either vertex of the leap would give holes whose lengths differ by one.
private theorem eq_length_sub_one_of_isLeap (hG : G.IsBerge) {p : G.Walk u v} {a b : V}
    (hp : p.IsInducedPath) (h : p.IsLeap a b) (hza : G.Adj z a) (hzb : G.Adj z b)
    (hzu : ¬G.Adj z u) (hzs : ¬G.Adj z p.snd) {i : ℕ} (hi : 0 < i) (hil : i < p.length)
    (hadj : G.Adj z (p.getVert i)) : i = p.length - 1 := by
  induction i using Nat.strong_induction_on with | _ i ih =>
  by_contra hne
  have h₁ : i ≠ 1 := by rintro rfl; exact hzs hadj
  have hz (j : ℕ) (hj : j ≤ i) : G.Adj (p.getVert j) z ↔ j = i := by
    refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ hadj.symm⟩
    rcases j.eq_zero_or_pos with rfl | hj'
    · exact (hzu (by simpa using hz.symm)).elim
    · by_contra hji
      have := ih j (by omega) hj' (by omega) hz.symm
      omega
  have hzp (j : ℕ) (hj : j ≤ i) : p.getVert j ≠ z := by
    rintro rfl
    have ha := (h.getVert_adj_left_iff hp.isPath (by omega)).mp hza
    have hb := (h.getVert_adj_right_iff hp.isPath (by omega)).mp hzb
    obtain rfl : j = 0 := by omega
    exact hzs (by simpa using p.adj_getVert_succ (i := 0) (by omega))
  have e₁ := hG.even_add_three_of_adj hp hi hil.le hzb (fun j _ ↦ hzp j) h.right_notMem
    (fun j _ ↦ hz j) fun j _ hj ↦ by
      rw [h.getVert_adj_right_iff hp.isPath (by omega)]
      omega
  have e₂ := hG.even_add_three_of_adj hp (by omega : 1 < i) hil.le hza (fun j _ ↦ hzp j)
    h.left_notMem (fun j _ ↦ hz j) fun j _ hj ↦ by
      rw [h.getVert_adj_left_iff hp.isPath (by omega)]
      omega
  rw [Nat.even_iff] at e₁ e₂
  omega

/-- **Chudnovsky, Robertson, Seymour and Thomas, 2.5.** In a Berge graph, let an odd induced path
have both ends complete to an anticonnected set and no complete edge. Then a vertex complete to the
set is adjacent to the first or to the second vertex of the path, or its only neighbour in the
interior is the penultimate vertex. -/
theorem adj_or_adj_snd_or_forall_adj_iff_eq_penultimate (hG : G.IsBerge)
    (hc : (Gᶜ.induce X).Preconnected) {p : G.Walk u v} (hp : p.IsInducedPath) (ho : Odd p.length)
    (hu : ∀ x ∈ X, G.Adj u x) (hv : ∀ x ∈ X, G.Adj v x) (he : p.completeEdges X = ∅)
    (hz : ∀ x ∈ X, G.Adj z x) :
    G.Adj z u ∨ G.Adj z p.snd ∨ ∀ w ∈ p.interior, G.Adj z w ↔ w = p.penultimate := by
  refine or_iff_not_imp_left.mpr fun hzu ↦ or_iff_not_imp_left.mpr fun hzs ↦ ?_
  have key (i : ℕ) (hi : 0 < i) (hil : i < p.length) (hadj : G.Adj z (p.getVert i)) :
      i = p.length - 1 := by
    have h₁ : i ≠ 1 := by rintro rfl; exact hzs hadj
    rcases hG.rousselRubio hc hp ho hu hv with h | ⟨-, a, ha, b, hb, h⟩ | ⟨hl, -⟩
    · simp [he] at h
    · exact hG.eq_length_sub_one_of_isLeap hp h (hz a ha) (hz b hb) hzu hzs hi hil hadj
    · omega
  obtain ⟨w, hw, hwz⟩ :=
    hG.exists_mem_interior_adj_of_completeEdges_eq_empty hc hp ho hu hv he hz
  have pen {w : V} (hw : w ∈ p.interior) (hwz : G.Adj z w) : w = p.penultimate := by
    obtain ⟨i, rfl, -⟩ := mem_support_iff_exists_getVert.mp (mem_interior.mp hw).1
    obtain ⟨hi, hil⟩ := hp.isPath.getVert_mem_interior_iff.mp hw
    rw [key i hi hil hwz]
  exact fun y hy ↦ ⟨pen hy, fun h ↦ h.trans (pen hw hwz.symm).symm ▸ hwz.symm⟩

/-- **Chudnovsky, Robertson, Seymour and Thomas, 2.3, for a path.** In a Berge graph, let a segment
of an induced path have both ends complete to an anticonnected set. Then the number of complete
edges of the segment has the parity of its length, or its ends are the only complete vertices of
the whole path. -/
theorem even_card_completeEdges_iff_or_of_isSubwalk (hG : G.IsBerge)
    (hc : (Gᶜ.induce X).Preconnected) {p : G.Walk u v} (hp : p.IsInducedPath)
    {q : G.Walk s t} (hq : q.IsSubwalk p)
    (hs : ∀ x ∈ X, G.Adj s x) (ht : ∀ x ∈ X, G.Adj t x) :
    (Even (q.completeEdges X).card ↔ Even q.length) ∨
      ∀ w ∈ p.support, (∀ x ∈ X, G.Adj w x) → w = s ∨ w = t := by
  refine (hG.even_card_completeEdges_iff_or_forall_exists_adj hc (hp.of_isSubwalk hq)
    hs ht).imp_right fun h w hw hwX ↦ ?_
  obtain ⟨hn, y, hy, hyw⟩ := h w hwX
  have := hp.mem_support_of_adj_of_mem_interior hq hy hw hyw
  rw [mem_support_iff_eq_or_mem_interior] at this
  tauto

private theorem even_card_completeEdges_iff_or_of_not_adj (hG : G.IsBerge)
    (hc : (Gᶜ.induce X).Preconnected) {p : G.Walk s t} {q : G.Walk t s}
    (hpq : (p.append q).IsHole) (hst : s ≠ t) (hn : ¬G.Adj s t)
    (hs : ∀ x ∈ X, G.Adj s x) (ht : ∀ x ∈ X, G.Adj t x) :
    (Even (p.completeEdges X).card ↔ Even p.length) ∨
      ∀ w ∈ (p.append q).support, (∀ x ∈ X, G.Adj w x) → w = s ∨ w = t := by
  refine (hG.even_card_completeEdges_iff_or_forall_exists_adj hc
    (hpq.isInducedPath_of_append_left hst hn) hs ht).imp_right fun h w hw hwX ↦ ?_
  obtain ⟨hn, y, hy, hyw⟩ := h w hwX
  have := hpq.mem_support_of_adj_of_mem_interior hy hw hyw
  rw [mem_support_iff_eq_or_mem_interior] at this
  tauto

private theorem completeEdges_eq_empty_of_forall_eq_or_eq {c : G.Walk u v} {a b : V}
    (hab : ¬G.Adj a b) (h : ∀ w ∈ c.support, (∀ x ∈ X, G.Adj w x) → w = a ∨ w = b) :
    c.completeEdges X = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
  induction e using Sym2.inductionOn with | _ x y =>
  obtain ⟨hem, hall⟩ := mem_completeEdges.mp he
  have hxy := c.adj_of_mem_edges hem
  have hx := h x (fst_mem_support_of_mem_edges _ hem) (hall x (by simp))
  have hy := h y (snd_mem_support_of_mem_edges _ hem) (hall y (by simp))
  grind [G.adj_symm hxy, hxy.ne]

-- Two nonadjacent complete vertices divide the hole into two arcs of known parity.
private theorem even_card_completeEdges_of_not_adj (hG : G.IsBerge)
    (hc : (Gᶜ.induce X).Preconnected) {c : G.Walk u u} (hh : c.IsHole) {a b : V}
    (ha : a ∈ c.support) (hb : b ∈ c.support) (hab : a ≠ b) (hn : ¬G.Adj a b)
    (haX : ∀ x ∈ X, G.Adj a x) (hbX : ∀ x ∈ X, G.Adj b x) :
    Even (c.completeEdges X).card := by
  classical
  have hb' : b ∈ (c.rotate a ha).support := (mem_support_rotate_iff c a ha).mpr hb
  have hh' := hh.rotate ha
  rw [← completeEdges_rotate c ha]
  generalize c.rotate a ha = d at hb' hh'
  obtain ⟨p, q, rfl⟩ := mem_support_iff_exists_append.mp hb'
  have hrev : (q.reverse.append p.reverse).IsHole := by simpa using hh'.reverse
  rcases hG.even_card_completeEdges_iff_or_of_not_adj hc hh' hab hn haX hbX with h₁ | h₁
  · rcases hG.even_card_completeEdges_iff_or_of_not_adj hc hrev hab hn haX hbX with h₂ | h₂
    · rw [completeEdges_reverse, length_reverse] at h₂
      rw [card_completeEdges_append hh'.isCycle.isTrail, Nat.even_add, h₁, h₂, ← Nat.even_add,
        ← length_append]
      exact hG.even_length_of_isHole hh'
    · rw [completeEdges_eq_empty_of_forall_eq_or_eq hn
        fun w hw ↦ h₂ w (by simpa [or_comm] using hw)]
      simp
  · rw [completeEdges_eq_empty_of_forall_eq_or_eq hn h₁]
    simp

/-- **Chudnovsky, Robertson, Seymour and Thomas, 2.3, for a whole hole.** In a Berge graph, a hole
has an even number of edges complete to a given anticonnected set, or exactly two of its vertices
are complete to the set and these are adjacent. -/
theorem even_card_completeEdges_or_of_isHole (hG : G.IsBerge)
    (hc : (Gᶜ.induce X).Preconnected) {c : G.Walk u u} (hh : c.IsHole) :
    Even (c.completeEdges X).card ∨
      ∃ a b, G.Adj a b ∧ {w | w ∈ c.support ∧ ∀ x ∈ X, G.Adj w x} = {a, b} := by
  by_cases h : ∃ a ∈ c.support, ∃ b ∈ c.support, a ≠ b ∧ ¬G.Adj a b ∧
      (∀ x ∈ X, G.Adj a x) ∧ ∀ x ∈ X, G.Adj b x
  · obtain ⟨a, ha, b, hb, hab, hn, haX, hbX⟩ := h
    exact .inl (hG.even_card_completeEdges_of_not_adj hc hh ha hb hab hn haX hbX)
  · push Not at h
    refine (c.completeEdges X).eq_empty_or_nonempty.imp (fun he ↦ by simp [he]) fun ⟨e, he⟩ ↦ ?_
    induction e using Sym2.inductionOn with | _ a b =>
    obtain ⟨hem, hall⟩ := mem_completeEdges.mp he
    have ha := fst_mem_support_of_mem_edges _ hem
    have hb := snd_mem_support_of_mem_edges _ hem
    have haX := hall a (by simp)
    have hbX := hall b (by simp)
    have hab := c.adj_of_mem_edges hem
    refine ⟨a, b, hab, Set.ext fun w ↦ ⟨fun ⟨hw, hwX⟩ ↦ ?_, ?_⟩⟩
    · by_contra hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
      have adj {y : V} (hy : y ∈ c.support) (hyX : ∀ x ∈ X, G.Adj y x) (hne : w ≠ y) :
          G.Adj y w := by
        by_contra hadj
        obtain ⟨x, hx, hxn⟩ := h y hy w hw hne.symm hadj hyX
        exact hxn (hwX x hx)
      exact hh.not_adj_of_adj_of_adj ha hb hw hab (adj ha haX hn.1) (adj hb hbX hn.2)
    · rintro (rfl | rfl)
      exacts [⟨ha, haX⟩, ⟨hb, hbX⟩]

/-- **Chudnovsky, Robertson, Seymour and Thomas, 2.3, for a segment of a hole.** In a Berge graph,
let a hole be divided into two arcs by two distinct vertices complete to an anticonnected set. Then
the number of complete edges of an arc has the parity of its length, or its ends are the only
complete vertices of the hole. -/
theorem even_card_completeEdges_iff_or_of_isHole_append (hG : G.IsBerge)
    (hc : (Gᶜ.induce X).Preconnected) {p : G.Walk s t} {q : G.Walk t s}
    (hpq : (p.append q).IsHole) (hst : s ≠ t)
    (hs : ∀ x ∈ X, G.Adj s x) (ht : ∀ x ∈ X, G.Adj t x) :
    (Even (p.completeEdges X).card ↔ Even p.length) ∨
      ∀ w ∈ (p.append q).support, (∀ x ∈ X, G.Adj w x) → w = s ∨ w = t := by
  by_cases h : G.Adj s t
  swap
  · exact hG.even_card_completeEdges_iff_or_of_not_adj hc hpq hst h hs ht
  have single {a b : V} {r : G.Walk a b} (hr : r.IsPath) (he : s(a, b) ∈ r.edges)
      (ha : ∀ x ∈ X, G.Adj a x) (hb : ∀ x ∈ X, G.Adj b x) :
      r.length = 1 ∧ (r.completeEdges X).card = 1 := by
    have hl := hr.length_eq_one_of_mem_edges he
    refine hr.length_eq_one_and_card_completeEdges_eq_one (fun w hw ↦ ?_)
      ⟨_, mem_completeEdges.mpr ⟨he, by simpa [Sym2.mem_iff] using And.intro ha hb⟩⟩
    obtain ⟨i, rfl, -⟩ := mem_support_iff_exists_getVert.mp (mem_interior.mp hw).1
    have := hr.getVert_mem_interior_iff.mp hw
    omega
  have hm := hpq.isChordless.mem_edges (p.append q).start_mem_support
    (support_subset_support_append_left _ _ p.end_mem_support) h
  rw [edges_append, List.mem_append] at hm
  rcases hm with he | he
  · have hp := hpq.isCycle.isPath_of_append_left (not_nil_of_ne hst.symm)
    obtain ⟨hl, hcard⟩ := single hp he hs ht
    simp [hl, hcard]
  · have hq := hpq.isCycle.isPath_of_append_right (not_nil_of_ne hst)
    obtain ⟨hl, hcard⟩ := single hq (Sym2.eq_swap ▸ he) ht hs
    have hev := hG.even_length_of_isHole hpq
    rcases hG.even_card_completeEdges_or_of_isHole hc hpq with h' | ⟨a, b, -, h'⟩
    · left
      rw [card_completeEdges_append hpq.isCycle.isTrail, hcard, Nat.even_add] at h'
      rw [length_append, hl, Nat.even_add] at hev
      exact h'.trans hev.symm
    · right
      intro w hw hwX
      have hs' := h'.subset ⟨(p.append q).start_mem_support, hs⟩
      have ht' := h'.subset ⟨support_subset_support_append_left _ _ p.end_mem_support, ht⟩
      have hw' := h'.subset ⟨hw, hwX⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs' ht' hw'
      grind

end SimpleGraph.IsBerge
