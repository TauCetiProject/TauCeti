/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Decomposition.RousselRubio.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.InducedPath

/-!
# The Roussel–Rubio lemma

In a Berge graph, an anticonnected set behaves much like a single vertex with
respect to induced paths. On a path with both ends complete to the set, the
complete edges have the parity of the path length, with two possible exceptions.
For an odd path this gives the complete edge or obstruction of CRST 2.1.

We follow Trotignon, *Perfect graphs: a survey*, Lemma 7.1 (pp. 20–23).
In the induction, a complete internal vertex splits the path into
two shorter paths, neither of which can have an exception. Otherwise, outside
the stable-set case, delete the ends of a longest antipath one at a time.
An even antipath would force an odd antihole. We can therefore delete both ends
together and count complete edges by inclusion–exclusion.
-/

public section

namespace SimpleGraph.IsBerge

open Walk

variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {u v a b x y : V} {p : G.Walk u v}

private def Exception (p : G.Walk u v) (X : Set V) : Prop :=
  (Odd p.length ∧ 3 ≤ p.length ∧ ∃ a ∈ X, ∃ b ∈ X, p.IsLeap a b) ∨
  (p.length = 3 ∧ ∃ q : Gᶜ.Walk p.snd p.penultimate,
    q.IsInducedPath ∧ Odd q.length ∧ q.interior ⊆ X)

private theorem Exception.mono (h : Exception p Y) (hs : Y ⊆ X) : Exception p X := by
  rcases h with ⟨ho, hl, a, ha, b, hb, h⟩ | ⟨hl, q, hq, ho, hi⟩
  · exact .inl ⟨ho, hl, a, hs ha, b, hs hb, h⟩
  · exact .inr ⟨hl, q, hq, ho, hi.trans hs⟩

private theorem Exception.reverse (h : Exception p X) : Exception p.reverse X := by
  rcases h with ⟨ho, hl, a, ha, b, hb, h⟩ | ⟨hl, q, hq, ho, hi⟩
  · exact .inl ⟨by simpa, by simpa, b, hb, a, ha, h.reverse⟩
  · right
    rw [length_reverse, snd_reverse, penultimate_reverse]
    exact ⟨hl, q.reverse, hq.reverse, by simpa, by simpa⟩

-- A vertex complete to the interior of an odd antipath cannot miss both ends.
private theorem sees_end (hG : G.IsBerge) {r : Gᶜ.Walk a b} (hr : r.IsInducedPath)
    (ho : Odd r.length) (hab : G.Adj a b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hx : ∀ w ∈ r.interior, G.Adj x w) : G.Adj a x ∨ G.Adj b x := by
  by_contra! hn
  have hxr : x ∉ r.support := fun h ↦
    (mem_support_iff_eq_or_mem_interior.mp h).elim hxa fun h ↦
      h.elim hxb fun h ↦ (hx _ h).ne rfl
  have h₁ : r.length ≠ 1 := fun h ↦ (adj_of_length_eq_one h).2 hab
  obtain ⟨w, hw, h⟩ := hG.compl.exists_mem_interior_adj hr ho
    (by have := Nat.odd_iff.mp ho; omega) hxr ⟨hxa.symm, hn.1⟩ ⟨hxb.symm, hn.2⟩
  exact h.2 (hx w hw).symm

private theorem Exception.exists_adj (h : Exception p X) (hG : G.IsBerge)
    (hp : p.IsInducedPath) (hx : x ∉ p.support) (hxX : ∀ w ∈ X, G.Adj x w) :
    ∃ w ∈ p.interior, G.Adj w x := by
  have hl : 3 ≤ p.length := h.elim (·.2.1) fun h ↦ h.1.ge
  obtain ⟨r, hsub, hlen, hr⟩ := hp.isPath.exists_isSubwalk_interior (by omega)
  have hi (w) (hw : w ∈ r.support) : w ∈ p.interior := by rwa [hr]
  have hs := hi _ r.start_mem_support
  have ht := hi _ r.end_mem_support
  rcases h with ⟨ho, _, a, ha, b, hb, hab⟩ | ⟨hl, q, hq, ho, hqX⟩
  · have left := hab.adj_left _ (mem_interior.mp hs).1
    have right := hab.adj_right _ (mem_interior.mp ht).1
    have hr' := (hp.of_isSubwalk hsub).cons_concat
      (left.mpr (.inr (.inl rfl))).symm (right.mpr (.inr (.inl rfl))) hab.compl_adj
      (fun h ↦ hab.left_notMem (hsub.support_subset h))
      (fun h ↦ hab.right_notMem (hsub.support_subset h))
      (fun w hw h ↦ by
        have := (hab.adj_left w (hsub.support_subset hw)).mp h
        have := mem_interior.mp (hi w hw)
        tauto)
      (fun w hw h ↦ by
        have := (hab.adj_right w (hsub.support_subset hw)).mp h
        have := mem_interior.mp (hi w hw)
        tauto)
    have hxa := hxX a ha
    have hxb := hxX b hb
    obtain ⟨w, hw, h⟩ := hG.exists_mem_interior_adj hr' (by simpa [hlen, Nat.add_assoc] using ho)
      (by simp only [length_concat, length_cons]; omega)
      (by simp [hxa.ne, hxb.ne, show x ∉ r.support from fun h ↦ hx (hsub.support_subset h)])
      hxa.symm hxb.symm
    rw [mem_interior] at hw
    exact ⟨w, hi w (by simpa [hw.2.1, hw.2.2] using hw.1), h⟩
  · have hst : G.Adj p.snd p.penultimate := adj_of_length_eq_one (p := r) (by omega)
    have hne {w} (hw : w ∈ p.interior) : x ≠ w :=
      (ne_of_mem_of_not_mem (mem_interior.mp hw).1 hx).symm
    exact (hG.sees_end hq ho hst (hne hs) (hne ht) fun w hw ↦ hxX w (hqX hw)).elim
      (fun h ↦ ⟨_, hs, h⟩) fun h ↦ ⟨_, ht, h⟩

private theorem not_exception_append_left {s : V} {l : G.Walk u s} {r : G.Walk s v}
    (hG : G.IsBerge) (hp : (l.append r).IsInducedPath) (hne : v ≠ s)
    (hv : ∀ w ∈ X, G.Adj v w) : ¬Exception l X := by
  intro he
  have hn : v ∉ l.support := fun h ↦ hp.isPath.ne_of_mem_support_of_append hne
    h r.end_mem_support rfl
  obtain ⟨w, hw, h⟩ := he.exists_adj hG (hp.of_isSubwalk (isSubwalk_of_append_left rfl)) hn hv
  obtain ⟨hm, _, hws⟩ := mem_interior.mp hw
  have hm' := hp.isChordless.mem_edges (support_subset_support_append_left _ _ hm)
    (l.append r).end_mem_support h
  rw [edges_append, List.mem_append] at hm'
  exact hm'.elim (fun e ↦ hn (l.snd_mem_support_of_mem_edges e)) fun e ↦
    hp.isPath.ne_of_mem_support_of_append hws hm (r.fst_mem_support_of_mem_edges e) rfl

/-! ### Antipaths between vertices missing different ends -/

private def Misses (G : SimpleGraph V) (X : Set V) (a x : V) : Prop :=
  x ∉ X ∧ ¬G.Adj x a ∧ ∀ w ∈ X, w ≠ a → G.Adj x w

variable {q : Gᶜ.Walk a b}

private theorem Misses.unique (hx : Misses G X a x) (hs : ∀ w ∈ q.support, w ∈ X) :
    x ∉ q.support ∧ Gᶜ.Adj x a ∧ ∀ w ∈ q.support, Gᶜ.Adj w x → w = a :=
  ⟨fun h ↦ hx.1 (hs _ h), ⟨ne_of_mem_of_not_mem (hs _ q.start_mem_support) hx.1 |>.symm, hx.2.1⟩,
    fun w hw h ↦ by_contra fun hn ↦ h.2 (hx.2.2 w (hs w hw) hn).symm⟩

private theorem extend_antipath (hq : q.IsInducedPath) (hs : ∀ w ∈ q.support, w ∈ X)
    (hx : Misses G X a x) (hy : Misses G X b y) (hxy : G.Adj x y) :
    ∃ r : Gᶜ.Walk x y, r.IsInducedPath ∧ r.length = q.length + 2 ∧ r.interior ⊆ X := by
  obtain ⟨hnx, ha, hax⟩ := hx.unique hs
  obtain ⟨hny, hb, hby⟩ := hy.unique (q := q.reverse) (by simpa)
  have hr := hq.cons_concat ha hb.symm (by simpa) hnx (by simpa using hny) hax
    (by simpa using hby)
  refine ⟨_, hr, by simp [Nat.add_assoc], fun w hw ↦ ?_⟩
  rw [mem_interior] at hw
  exact hs w (by simpa [hw.2.1, hw.2.2] using hw.1)

-- If the new ends were nonadjacent, closing through x would give an odd antihole.
private theorem adj_of_even_antipath (hG : G.IsBerge) (hq : q.IsInducedPath)
    (hl : 2 ≤ q.length) (hs : ∀ w ∈ q.support, w ∈ X) (he : Even q.length)
    (hx : Misses G X a x) (hy : Misses G X b y) : G.Adj x y := by
  obtain ⟨hnx, ha, hax⟩ := hx.unique hs
  obtain ⟨hny, hb, hby⟩ := hy.unique (q := q.reverse) (by simpa)
  have hab := hq.isPath.nil_iff_eq.not.mp (not_nil_iff_lt_length.mpr (by omega))
  have hne : x ≠ y := by
    rintro rfl
    exact hx.2.1 (hy.2.2 _ (hs _ q.start_mem_support) hab)
  have hr := hq.concat hb.symm (by simpa using hny)
    (fun w hw hn h ↦ hn (hby w (by simpa) h))
  by_contra hn
  obtain ⟨w, hw, h⟩ := hG.compl.exists_mem_interior_adj hr
    (by simpa [Nat.odd_add_one]) (by simp; omega) (by simp [hne, hnx]) ha.symm
    (Adj.symm ⟨hne, hn⟩)
  rw [mem_interior] at hw
  exact hw.2.1 (hax w (by simpa [hw.2.2] using hw.1) h)

-- On a three-edge path, the original ends give a second antipath of length three.
private theorem odd_of_three (hG : G.IsBerge) (hp : p.IsInducedPath) (hl : p.length = 3)
    (hu : ∀ w ∈ X, G.Adj u w) (hv : ∀ w ∈ X, G.Adj v w)
    {r : Gᶜ.Walk p.snd p.penultimate} (hr : r.IsInducedPath) (hs : r.interior ⊆ X) :
    Odd r.length := by
  have hnil : ¬p.Nil := not_nil_iff_lt_length.mpr (by omega)
  have hus := p.adj_snd hnil
  have htv := p.adj_penultimate hnil
  have huv : Gᶜ.Adj v u := Adj.symm ⟨hp.isPath.nil_iff_eq.not.mp hnil,
    fun h ↦ by have := hp.adj_iff_length_eq_one.mp h; omega⟩
  have hst : G.Adj p.snd p.penultimate := by
    simpa only [snd, penultimate, hl] using p.adj_getVert_succ (i := 1) (by omega)
  have hsv : Gᶜ.Adj p.snd v := by
    have hn := (hp.adj_getVert_iff_succ (i := 1) (by omega) le_rfl).not.mpr (by omega)
    exact ⟨fun e ↦ huv.2 (e ▸ hus.symm), by simpa [snd] using hn⟩
  have hut : Gᶜ.Adj u p.penultimate := by
    have hn := (hp.adj_getVert_iff_succ (i := 0) (j := p.length - 1)
      (by omega) (by omega)).not.mpr (by omega)
    exact ⟨fun e ↦ huv.2 (e ▸ htv.symm), by simpa [penultimate] using hn⟩
  have hq := huv.isInducedPath_toWalk.cons_concat hsv hut (by simpa)
    (by simp [hsv.ne, hus.ne.symm]) (by simp [htv.ne, hut.ne.symm])
    (by simp [hus]) (by simp [htv.symm])
  have no {z w : V} (hz : z ∈ r.interior) (hw : w = v ∨ w = u) : G.Adj z w :=
    (hw.elim (fun e ↦ e ▸ hv z (hs hz)) fun e ↦ e ▸ hu z (hs hz)).symm
  have hpar := hG.compl.even_length_iff_of_isInducedPath hr hq hst.ne
    (fun h ↦ h.2 hst) (by
      rw [internallyDisjoint_iff_disjoint_interior, Set.disjoint_left]
      intro w hw hm
      rw [mem_interior] at hm
      exact (no hw (by simpa [hm.2.1, hm.2.2] using hm.1)).ne rfl)
    (fun z hz w hw h ↦ h.2 (no hz (by
      rw [mem_interior] at hw
      simpa [hw.2.1, hw.2.2] using hw.1)))
  exact Nat.not_even_iff_odd.mp (hpar.not.mpr (by simp [Nat.odd_iff]))

-- Index the internal ends of a complete edge, allowing it to be a terminal edge.
private theorem exists_complete_positions (hp : p.IsPath) (he : (p.completeEdges X).Nonempty) :
    ∃ i < p.length, ∀ j, i ≤ j → j ≤ i + 1 → 0 < j → j < p.length →
      p.getVert j ∈ p.interior ∧ ∀ w ∈ X, G.Adj (p.getVert j) w := by
  obtain ⟨⟨x, y⟩, he⟩ := he
  obtain ⟨hem, hall⟩ := mem_completeEdges.mp he
  obtain ⟨i, hil, hei⟩ := p.mk_mem_edges_iff_exists.mp hem
  refine ⟨i, hil, fun j hij hji hj hjl ↦ ?_⟩
  have hjm := p.getVert_mem_support j
  have hji' : p.getVert j ∈ p.interior := by
    rw [mem_interior, Ne, Ne, hp.getVert_eq_start_iff hjl.le,
      hp.getVert_eq_end_iff hjl.le]
    exact ⟨hjm, by omega, by omega⟩
  have hm : p.getVert j ∈ s(x, y) := by
    rw [← hei]
    rcases (by omega : j = i ∨ j = i + 1) with rfl | rfl <;> simp
  exact ⟨hji', hall _ hm⟩

private theorem exists_edge_missing (hp : p.IsPath)
    (hdis : ∀ w ∈ p.support, w ∉ X)
    (hi : ∀ w ∈ p.interior, ¬∀ z ∈ X, G.Adj w z)
    (he : (p.completeEdges (X \ {a})).Nonempty) :
    ∃ i < p.length, ∀ j, i ≤ j → j ≤ i + 1 → 0 < j → j < p.length →
      Misses G X a (p.getVert j) := by
  obtain ⟨i, hil, hall⟩ := exists_complete_positions hp he
  refine ⟨i, hil, fun j hij hji hj hjl ↦ ?_⟩
  obtain ⟨hmem, hadj⟩ := hall j hij hji hj hjl
  refine ⟨hdis _ (p.getVert_mem_support j), fun h ↦ hi _ hmem ?_,
    fun w hw hn ↦ hadj w ⟨hw, hn⟩⟩
  intro w hw
  exact (eq_or_ne w a).elim (fun e ↦ e ▸ h) fun hn ↦ hadj w ⟨hw, hn⟩

-- Two disjoint pairs of consecutive positions with every internal cross-pair
-- consecutive must be the first and last edges of a three-edge path.
private theorem three_of_cross {n i j : ℕ} (hl : 3 ≤ n) (hi : i < n) (hj : j < n)
    (hc : ∀ k, i ≤ k → k ≤ i + 1 → 0 < k → k < n →
      ∀ l, j ≤ l → l ≤ j + 1 → 0 < l → l < n → k + 1 = l ∨ l + 1 = k) :
    n = 3 ∧ (i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0) := by
  have single {a b : ℕ} (ha : a < n) (hb : b < n)
      (h : ∀ k, a ≤ k → k ≤ a + 1 → 0 < k → k < n →
        ∀ l, b ≤ l → l ≤ b + 1 → 0 < l → l < n → k + 1 = l ∨ l + 1 = k) :
      a = 0 ∨ a + 1 = n := by
    by_contra! hn
    have h₁ := h a le_rfl (by omega) (by omega) ha
    have h₂ := h (a + 1) (by omega) le_rfl (by omega) (by omega)
    specialize h₁ (max b 1) (by omega) (by omega) (by omega) (by omega)
    specialize h₂ (max b 1) (by omega) (by omega) (by omega) (by omega)
    omega
  have := single hi hj hc
  have := single hj hi fun l l₁ l₂ l₃ l₄ k k₁ k₂ k₃ k₄ ↦
    (hc k k₁ k₂ k₃ k₄ l l₁ l₂ l₃ l₄).symm
  specialize hc (max i 1) (by omega) (by omega) (by omega) (by omega)
    (max j 1) (by omega) (by omega) (by omega) (by omega)
  omega

private theorem odd_antipath (hG : G.IsBerge) (hp : p.IsInducedPath) (hl : 3 ≤ p.length)
    (hdis : ∀ w ∈ p.support, w ∉ X)
    (hu : ∀ w ∈ X, G.Adj u w) (hv : ∀ w ∈ X, G.Adj v w)
    (hi : ∀ w ∈ p.interior, ¬∀ z ∈ X, G.Adj w z)
    (hq : q.IsInducedPath) (hlq : 2 ≤ q.length) (hs : ∀ w ∈ q.support, w ∈ X)
    (ha : (p.completeEdges (X \ {a})).Nonempty)
    (hb : (p.completeEdges (X \ {b})).Nonempty) : Odd q.length := by
  by_contra! he
  obtain ⟨i, hil, hia⟩ := exists_edge_missing hp.isPath hdis hi ha
  obtain ⟨j, hjl, hjb⟩ := exists_edge_missing hp.isPath hdis hi hb
  obtain ⟨hlen, hij⟩ := three_of_cross hl hil hjl fun k k₁ k₂ k₃ k₄ l l₁ l₂ l₃ l₄ ↦
    (hp.adj_getVert_iff_succ k₄.le l₄.le).mp (hG.adj_of_even_antipath hq hlq hs he
      (hia k k₁ k₂ k₃ k₄) (hjb l l₁ l₂ l₃ l₄))
  have hst : G.Adj p.snd p.penultimate := by
    simpa only [snd, penultimate, hlen] using p.adj_getVert_succ (i := 1) (by omega)
  have odd {s t : V} {r : Gᶜ.Walk s t} (hr : r.IsInducedPath)
      (hrX : ∀ w ∈ r.support, w ∈ X) (hx : Misses G X s p.snd)
      (hy : Misses G X t p.penultimate) : Odd r.length := by
    obtain ⟨l, hpath, hlen', hlX⟩ := extend_antipath hr hrX hx hy hst
    simpa [hlen', Nat.odd_add] using hG.odd_of_three hp hlen hu hv hpath hlX
  apply Nat.not_odd_iff_even.mpr he
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact odd hq hs (hia 1 (by omega) le_rfl (by omega) (by omega))
      (hjb (p.length - 1) (by omega) (by omega) (by omega) (by omega))
  · simpa using odd hq.reverse (by simpa) (hjb 1 (by omega) le_rfl (by omega) (by omega))
      (hia (p.length - 1) (by omega) (by omega) (by omega) (by omega))

/-! ### The extra edge after deleting both ends -/

private theorem exception_of_antipath (hG : G.IsBerge) (hp : p.IsInducedPath)
    (hu : ∀ w ∈ X, G.Adj u w) (hv : ∀ w ∈ X, G.Adj v w)
    (hxy : G.Adj x y) (he : hxy.toWalk.IsSubwalk p)
    (h₁ : u ∉ hxy.toWalk.support) (h₂ : v ∉ hxy.toWalk.support)
    {r : Gᶜ.Walk x y} (hr : r.IsInducedPath) (ho : Odd r.length) (hs : r.interior ⊆ X) :
    Exception p X := by
  have sees {z} (hz : ∀ w ∈ X, G.Adj z w) (hz' : z ∉ hxy.toWalk.support) :
      ∃ w ∈ hxy.toWalk.support, G.Adj w z := by
    simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz'
    exact (hG.sees_end hr ho hxy hz'.1 hz'.2 fun w hw ↦ hz w (hs hw)).elim
      (fun h ↦ ⟨_, hxy.toWalk.start_mem_support, h⟩) fun h ↦ ⟨_, hxy.toWalk.end_mem_support, h⟩
  obtain ⟨hl, hx, hy, _⟩ := hp.interior_eq_of_isSubwalk he h₁ h₂ (sees hu h₁) (sees hv h₂)
  subst x y
  exact .inr ⟨by simpa using hl, r, hr, ho, hs⟩

private theorem missing_of_not_complete (hG : G.IsBerge)
    (hdis : ∀ w ∈ p.support, w ∉ X) (hq : q.IsInducedPath)
    (hl : 2 ≤ q.length) (hs : ∀ w ∈ q.support, w ∈ X) (ho : Odd q.length)
    {e : Sym2 V} (he : e ∈ p.completeEdges (X \ {a, b}))
    (hn : e ∉ p.completeEdges (X \ {b})) : ∃ x ∈ e, Misses G X a x := by
  obtain ⟨hem, hall⟩ := mem_completeEdges.mp he
  rw [mem_completeEdges, and_iff_right hem] at hn
  push Not at hn
  obtain ⟨x, hx, w, ⟨hw, hwb⟩, hxw⟩ := hn
  have hwa : w = a := by
    by_contra h
    rw [Set.mem_singleton_iff] at hwb
    exact hxw (hall x hx w ⟨hw, by simp [h, hwb]⟩)
  subst w
  have hxX := hdis _ (mem_support_of_mem_edges hem hx)
  refine ⟨x, hx, hxX, hxw, fun z hz hza ↦ ?_⟩
  by_cases hzb : z = b
  · subst z
    by_contra hxb
    have hn : x ∉ q.support := fun h ↦ hxX (hs _ h)
    obtain ⟨t, ht, h⟩ := hG.compl.exists_mem_interior_adj hq ho
      (by have := Nat.odd_iff.mp ho; omega) hn
      (Adj.symm ⟨(ne_of_mem_of_not_mem hw hxX).symm, hxw⟩)
      (Adj.symm ⟨(ne_of_mem_of_not_mem hz hxX).symm, hxb⟩)
    obtain ⟨hm, hta, htb⟩ := mem_interior.mp ht
    exact h.2 (hall x hx t ⟨hs t hm, by simp [hta, htb]⟩).symm
  exact hall x hx z ⟨hz, by simp [hza, hzb]⟩

private theorem exception_of_extra_edge (hG : G.IsBerge) (hp : p.IsInducedPath)
    (hdis : ∀ w ∈ p.support, w ∉ X)
    (hu : ∀ w ∈ X, G.Adj u w) (hv : ∀ w ∈ X, G.Adj v w)
    (hq : q.IsInducedPath) (hl : 2 ≤ q.length) (hs : ∀ w ∈ q.support, w ∈ X) (ho : Odd q.length)
    {e : Sym2 V} (he : e ∈ p.completeEdges (X \ {a, b}))
    (ha : e ∉ p.completeEdges (X \ {a})) (hb : e ∉ p.completeEdges (X \ {b})) :
    Exception p X := by
  obtain ⟨x, hx, hxa⟩ := hG.missing_of_not_complete hdis hq hl hs ho he hb
  obtain ⟨y, hy, hyb⟩ := hG.missing_of_not_complete hdis hq.reverse (by simpa) (by simpa)
    (by simpa) (by rwa [Set.pair_comm]) ha
  have hab := hq.isPath.nil_iff_eq.not.mp (not_nil_iff_lt_length.mpr (by omega))
  have hne : x ≠ y := by
    rintro rfl
    exact hyb.2.1 (hxa.2.2 b (hs b q.end_mem_support) (Ne.symm hab))
  have hem := (mem_completeEdges.mp he).1
  rw [(Sym2.mem_and_mem_iff hne).mp ⟨hx, hy⟩] at hem
  have hxy := p.adj_of_mem_edges hem
  obtain ⟨r, hr, hrlen, hrX⟩ := extend_antipath hq hs hxa hyb hxy
  have hor : Odd r.length := hrlen ▸ ho.add_even even_two
  have outside {z} (hz : ∀ w ∈ X, G.Adj z w) : z ≠ x ∧ z ≠ y :=
    ⟨fun h ↦ hxa.2.1 (h ▸ hz _ (hs _ q.start_mem_support)),
      fun h ↦ hyb.2.1 (h ▸ hz _ (hs _ q.end_mem_support))⟩
  rcases (isSubwalk_toWalk_iff_mem_edges hxy).mpr hem with h | h
  · exact hG.exception_of_antipath hp hu hv hxy h (by simp [outside hu]) (by simp [outside hv])
      hr hor hrX
  · exact hG.exception_of_antipath hp hu hv hxy.symm h (by simp [outside hu])
      (by simp [outside hv]) hr.reverse (by simpa) (by simpa)

private theorem exists_extra_edge (p : G.Walk u v) (hab : a ≠ b)
    (hem : p.completeEdges X = ∅)
    (ha : Odd (p.completeEdges (X \ {a})).card)
    (hb : Odd (p.completeEdges (X \ {b})).card)
    (hab' : Odd (p.completeEdges (X \ {a, b})).card) :
    ∃ e ∈ p.completeEdges (X \ {a, b}), e ∉ p.completeEdges (X \ {a}) ∧
      e ∉ p.completeEdges (X \ {b}) := by
  classical
  let A := p.completeEdges (X \ {a})
  let B := p.completeEdges (X \ {b})
  have hi : A ∩ B = ∅ := by
    have he : (X \ {a}) ∪ (X \ {b}) = X := by grind
    rw [← completeEdges_union, he, hem]
  have heven : Even (A ∪ B).card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hi)]
    exact ha.add_odd hb
  have hsub : A ∪ B ⊆ p.completeEdges (X \ {a, b}) :=
    Finset.union_subset (p.completeEdges_anti (by grind)) (p.completeEdges_anti (by grind))
  by_contra! hn
  have he := Finset.Subset.antisymm hsub (fun e h ↦ Finset.mem_union.mpr
    (or_iff_not_imp_left.mpr (hn e h)))
  exact Nat.not_even_iff_odd.mpr hab' (he ▸ heven)

private theorem exception_of_deletions (hG : G.IsBerge) (hp : p.IsInducedPath)
    (hf : X.Finite) (hc : (Gᶜ.induce X).Preconnected) (hn : ¬G.IsIndepSet X)
    (hdis : ∀ w ∈ p.support, w ∉ X)
    (hu : ∀ w ∈ X, G.Adj u w) (hv : ∀ w ∈ X, G.Adj v w)
    (hi : ∀ w ∈ p.interior, ¬∀ z ∈ X, G.Adj w z)
    (hl : 3 ≤ p.length) (hem : p.completeEdges X = ∅)
    (ih : ∀ Y ⊂ X, (Gᶜ.induce Y).Preconnected → Odd (p.completeEdges Y).card) :
    Exception p X := by
  rw [isIndepSet_iff, Set.Pairwise] at hn
  push Not at hn
  obtain ⟨x, hx, y, hy, hxy, h⟩ := hn
  obtain ⟨a, b, q, hq, hlq, hs, hmax⟩ :=
    hc.exists_longest_isInducedPath hf hx hy hxy (fun e ↦ e.2 h)
  have ha := hs _ q.start_mem_support
  have hb := hs _ q.end_mem_support
  have hab : a ≠ b := hq.isPath.nil_iff_eq.not.mp (not_nil_iff_lt_length.mpr (by omega))
  have ha' := ih (X \ {a}) (by grind) (hq.preconnected_induce_of_longest hlq hs hmax hc
    Set.sdiff_subset (by grind) (by grind))
  have hb' := ih (X \ {b}) (by grind) (hq.preconnected_induce_of_longest hlq hs hmax hc
    Set.sdiff_subset (by grind) (by grind))
  have ho := hG.odd_antipath hp hl hdis hu hv hi hq hlq hs
    (Finset.card_pos.mp ha'.pos) (Finset.card_pos.mp hb'.pos)
  have hab' := ih (X \ {a, b}) (by grind) (hq.preconnected_induce_of_longest hlq hs hmax hc
    Set.sdiff_subset (Set.Subset.refl _) fun _ _ _ _ hz hu hv ↦
      hG.compl.exists_mem_interior_adj hq ho (by have := Nat.odd_iff.mp ho; omega) hz hu hv)
  obtain ⟨e, he, h₁, h₂⟩ := exists_extra_edge p hab hem ha' hb' hab'
  exact hG.exception_of_extra_edge hp hdis hu hv hq hlq hs ho he h₁ h₂

/-! ### Induction on the set and the path -/

private theorem parity_of_complete_edge (hp : p.IsPath)
    (hi : ∀ w ∈ p.interior, ¬∀ z ∈ X, G.Adj w z)
    (he : (p.completeEdges X).Nonempty) :
    Even (p.completeEdges X).card ↔ Even p.length := by
  obtain ⟨i, hil, hall⟩ := exists_complete_positions hp he
  have hl : p.length = 1 := by
    by_contra hn
    obtain ⟨hm, ha⟩ := hall (max i 1) (by omega) (by omega) (by omega) (by omega)
    exact hi _ hm ha
  have hle := Finset.card_le_card (p.completeEdges_anti (Set.empty_subset X))
  classical
  rw [completeEdges_empty, List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
    length_edges] at hle
  have hpos := Finset.card_pos.mpr he
  rw [show (p.completeEdges X).card = p.length by omega]

private theorem parity_finite (hG : G.IsBerge) {X : Set V} {u v : V} {p : G.Walk u v}
    (hf : X.Finite) (hc : (Gᶜ.induce X).Preconnected)
    (hp : p.IsInducedPath) (hdis : ∀ w ∈ p.support, w ∉ X)
    (hu : ∀ w ∈ X, G.Adj u w) (hv : ∀ w ∈ X, G.Adj v w) (hn : ¬Exception p X) :
    Even (p.completeEdges X).card ↔ Even p.length := by
  classical
  by_cases hX : G.IsIndepSet X
  · exact (hG.rousselRubio_of_isIndepSet hX hp hdis hu hv).resolve_right fun h ↦ hn (.inl h)
  by_cases hi : ∀ w ∈ p.interior, ¬∀ z ∈ X, G.Adj w z
  · rcases (p.completeEdges X).eq_empty_or_nonempty with hem | he
    · suffices Even p.length by simp [hem, this]
      by_contra! ho
      have hl : 3 ≤ p.length := by
        have h₁ : p.length ≠ 1 := by
          intro h
          have hm := hp.isChordless.mem_edges p.start_mem_support p.end_mem_support
            (adj_of_length_eq_one h)
          have : s(u, v) ∈ p.completeEdges X :=
            mem_completeEdges.mpr ⟨hm, by simpa [Sym2.mem_iff] using And.intro hu hv⟩
          simp [hem] at this
        have := Nat.odd_iff.mp ho
        omega
      apply hn
      apply hG.exception_of_deletions hp hf hc hX hdis hu hv hi hl hem
      intro Y hY hconn
      have hpar := hG.parity_finite (hf.subset hY.1) hconn hp
        (fun w hw h ↦ hdis w hw (hY.1 h)) (fun w hw ↦ hu w (hY.1 hw))
        (fun w hw ↦ hv w (hY.1 hw)) (fun h ↦ hn (h.mono hY.1))
      exact Nat.not_even_iff_odd.mp (hpar.not.mpr (Nat.not_even_iff_odd.mpr ho))
    · exact parity_of_complete_edge hp.isPath hi he
  push Not at hi
  obtain ⟨w, hw, hwX⟩ := hi
  obtain ⟨hm, hwu, hwv⟩ := mem_interior.mp hw
  have hpr := hp
  rw [← p.take_spec hm] at hpr
  have hrev := hpr.reverse
  rw [reverse_append] at hrev
  have h₁ := hG.parity_finite hf hc (hp.takeUntil hm)
    (fun z hz ↦ hdis z (p.support_takeUntil_subset_support hm hz)) hu hwX
    (hG.not_exception_append_left hpr hwv.symm hv)
  have h₂ := hG.parity_finite hf hc (hp.dropUntil hm)
    (fun z hz ↦ hdis z (p.support_dropUntil_subset_support hm hz)) hwX hv
    (fun h ↦ hG.not_exception_append_left hrev hwu.symm hu h.reverse)
  rw [← p.take_spec hm, card_completeEdges_append hpr.isPath.isTrail, length_append,
    Nat.even_add, Nat.even_add, h₁, h₂]
termination_by X.ncard + p.length
decreasing_by
  classical
  · exact Nat.add_lt_add_right (Set.ncard_lt_ncard hY hf) _
  · exact Nat.add_lt_add_left (length_takeUntil_lt_length hm hwv) _
  · exact Nat.add_lt_add_left (length_dropUntil_lt_length hm hwu) _

/-- **Roussel–Rubio parity lemma** (Trotignon, Lemma 7.1). For an induced path
with both ends complete to a disjoint anticonnected set, the number of complete
edges has the parity of the path length, unless the path is odd and admits a
leap in the set or it has length three with an odd antipath through the set
between its two internal vertices. -/
theorem rousselRubio_parity (hG : G.IsBerge) (hc : (Gᶜ.induce X).Preconnected)
    (hp : p.IsInducedPath) (hdis : ∀ w ∈ p.support, w ∉ X)
    (hu : ∀ w ∈ X, G.Adj u w) (hv : ∀ w ∈ X, G.Adj v w) :
    (Even (p.completeEdges X).card ↔ Even p.length) ∨
    (Odd p.length ∧ 3 ≤ p.length ∧ ∃ a ∈ X, ∃ b ∈ X, p.IsLeap a b) ∨
    (p.length = 3 ∧ ∃ q : Gᶜ.Walk p.snd p.penultimate,
      q.IsInducedPath ∧ Odd q.length ∧ q.interior ⊆ X) := by
  refine or_iff_not_imp_right.mpr fun hn ↦ ?_
  obtain ⟨Y, hYX, hf, he⟩ := p.exists_finite_subset_completeEdges_eq X
  obtain ⟨Z, hYZ, hZX, hfZ, hcZ⟩ := hc.exists_finite_induce_preconnected hf hYX
  have heZ := Finset.Subset.antisymm ((p.completeEdges_anti hYZ).trans_eq he)
    (p.completeEdges_anti hZX)
  rw [← heZ]
  exact hG.parity_finite hfZ hcZ hp (fun w hw h ↦ hdis w hw (hZX h))
    (fun w hw ↦ hu w (hZX hw)) (fun w hw ↦ hv w (hZX hw)) (fun h ↦ hn (h.mono hZX))

/-- **Roussel–Rubio lemma** (Chudnovsky, Robertson, Seymour and Thomas,
*The strong perfect graph theorem*, 2.1). An odd induced path with both ends
complete to a disjoint anticonnected set has a complete edge, a leap for a
path of length at least five, or the odd antipath exception at length three. -/
theorem rousselRubio (hG : G.IsBerge) (hc : (Gᶜ.induce X).Preconnected)
    (hp : p.IsInducedPath) (ho : Odd p.length) (hdis : ∀ w ∈ p.support, w ∉ X)
    (hu : ∀ w ∈ X, G.Adj u w) (hv : ∀ w ∈ X, G.Adj v w) :
    (p.completeEdges X).Nonempty ∨
    (5 ≤ p.length ∧ ∃ a ∈ X, ∃ b ∈ X, p.IsLeap a b) ∨
    (p.length = 3 ∧ ∃ q : Gᶜ.Walk p.snd p.penultimate,
      q.IsInducedPath ∧ Odd q.length ∧ q.interior ⊆ X) := by
  rcases hG.rousselRubio_parity hc hp hdis hu hv with h | ⟨_, hl, a, ha, b, hb, h⟩ | h
  · exact .inl (Finset.card_pos.mp
      (Nat.not_even_iff_odd.mp (h.not.mpr (Nat.not_even_iff_odd.mpr ho))).pos)
  · by_cases h₅ : 5 ≤ p.length
    · exact .inr (.inl ⟨h₅, a, ha, b, hb, h⟩)
    have h₃ : p.length = 3 := by have := Nat.odd_iff.mp ho; omega
    obtain ⟨q, hq, hlen, hi⟩ := h.exists_isInducedPath_compl hp.isPath h₃
    exact .inr (.inr ⟨h₃, q, hq, by simp [hlen, Nat.odd_iff], by rw [hi]; grind⟩)
  · exact .inr (.inr h)

end SimpleGraph.IsBerge
