/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Decomposition.RousselRubio.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Data.Nat.Interval
import TauCeti.Combinatorics.SimpleGraph.Connectivity.InducedPath
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Subgraph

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

/-- In either exceptional case of the Roussel–Rubio parity lemma, every vertex
outside the induced path that is complete to the set has a neighbour in the interior. -/
theorem exists_mem_interior_adj_of_leap_or_antipath (hG : G.IsBerge) (hp : p.IsInducedPath)
    (h : (Odd p.length ∧ 3 ≤ p.length ∧ ∃ a ∈ X, ∃ b ∈ X, p.IsLeap a b) ∨
      (p.length = 3 ∧ ∃ q : Gᶜ.Walk p.snd p.penultimate,
        q.IsInducedPath ∧ Odd q.length ∧ q.interior ⊆ X))
    (hx : x ∉ p.support) (hxX : ∀ w ∈ X, G.Adj x w) :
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
    rw [interior_cons_concat _ _ (fun h ↦ hab.left_notMem (hsub.support_subset h))
      (fun h ↦ hab.right_notMem (hsub.support_subset h))] at hw
    exact ⟨w, hi w hw, h⟩
  · have hst : G.Adj p.snd p.penultimate := adj_of_length_eq_one (p := r) (by omega)
    have hne {w} (hw : w ∈ p.interior) : x ≠ w :=
      (ne_of_mem_of_not_mem (mem_interior.mp hw).1 hx).symm
    have hn : q.length ≠ 1 := fun h ↦ ((G.compl_adj _ _).mp (adj_of_length_eq_one h)).2 hst
    exact (hG.adj_or_adj_of_odd_antipath hq ho hn (hne hs) (hne ht) fun w hw ↦
      hxX w (hqX hw)).elim
      (fun h ↦ ⟨_, hs, h⟩) fun h ↦ ⟨_, ht, h⟩

private theorem not_exception_append_left {s : V} {l : G.Walk u s} {r : G.Walk s v}
    (hG : G.IsBerge) (hp : (l.append r).IsInducedPath) (hne : v ≠ s)
    (hv : ∀ w ∈ X, G.Adj v w) : ¬Exception l X := by
  intro he
  have hn : v ∉ l.support := fun h ↦ hp.isPath.ne_of_mem_support_of_append hne
    h r.end_mem_support rfl
  obtain ⟨w, hw, h⟩ := hG.exists_mem_interior_adj_of_leap_or_antipath
    (hp.of_isSubwalk (isSubwalk_of_append_left rfl)) he hn hv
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
  ⟨fun h ↦ hx.1 (hs _ h), (G.compl_adj _ _).mpr
    ⟨(ne_of_mem_of_not_mem (hs _ q.start_mem_support) hx.1).symm, hx.2.1⟩,
    fun w hw h ↦ by_contra fun hn ↦ ((G.compl_adj _ _).mp h).2 (hx.2.2 w (hs w hw) hn).symm⟩

private theorem extend_antipath (hq : q.IsInducedPath) (hs : ∀ w ∈ q.support, w ∈ X)
    (hx : Misses G X a x) (hy : Misses G X b y) (hxy : G.Adj x y) :
    ∃ r : Gᶜ.Walk x y, r.IsInducedPath ∧ r.length = q.length + 2 ∧ r.interior ⊆ X := by
  obtain ⟨hnx, ha, hax⟩ := hx.unique hs
  obtain ⟨hny, hb, hby⟩ := hy.unique (q := q.reverse) (by simpa)
  have hr := hq.cons_concat ha hb.symm (by simpa) hnx (by simpa using hny) hax
    (by simpa using hby)
  refine ⟨_, hr, by simp [Nat.add_assoc], fun w hw ↦ ?_⟩
  rw [interior_cons_concat _ _ hnx (by simpa using hny)] at hw
  exact hs w hw

-- If the new ends were nonadjacent, closing through x would give an odd antihole.
private theorem adj_of_even_antipath (hG : G.IsBerge) (hq : q.IsInducedPath)
    (hl : 2 ≤ q.length) (hs : ∀ w ∈ q.support, w ∈ X) (he : Even q.length)
    (hx : Misses G X a x) (hy : Misses G X b y) : G.Adj x y := by
  obtain ⟨hny, hb, hby⟩ := hy.unique (q := q.reverse) (by simpa)
  have hab := hq.isPath.nil_iff_eq.not.mp (not_nil_iff_lt_length.mpr (by omega))
  have hne : x ≠ y :=
    (G.ne_of_adj_of_not_adj (hy.2.2 _ (hs _ q.start_mem_support) hab) hx.2.1).symm
  have hr := hq.concat hb.symm (by simpa using hny)
    (fun w hw hn h ↦ hn (hby w (by simpa) h))
  have hxa := (ne_of_mem_of_not_mem (hs _ q.start_mem_support) hx.1).symm
  have hadj := hG.adj_or_adj_of_odd_antipath hr (by simpa [Nat.odd_add_one])
    (by rw [length_concat]; omega) hxa hne fun w hw ↦ by
      obtain ⟨hm, hwa, hwy⟩ := mem_interior.mp hw
      exact hx.2.2 w (hs w (by simpa [hwy] using hm)) hwa
  exact (hadj.resolve_left fun h ↦ hx.2.1 h.symm).symm

-- On a three-edge path, the original ends give a second antipath of length three.
private theorem odd_of_three (hG : G.IsBerge) (hp : p.IsInducedPath) (hl : p.length = 3)
    (hu : ∀ w ∈ X, G.Adj u w) (hv : ∀ w ∈ X, G.Adj v w)
    {r : Gᶜ.Walk p.snd p.penultimate} (hr : r.IsInducedPath) (hs : r.interior ⊆ X) :
    Odd r.length := by
  have hnil : ¬p.Nil := not_nil_iff_lt_length.mpr (by omega)
  have hus := p.adj_snd hnil
  have htv := p.adj_penultimate hnil
  have huv : Gᶜ.Adj v u := Adj.symm ((G.compl_adj _ _).mpr ⟨hp.isPath.nil_iff_eq.not.mp hnil,
    fun h ↦ by have := hp.adj_iff_length_eq_one.mp h; omega⟩)
  have hst : G.Adj p.snd p.penultimate := by
    simpa only [snd, penultimate, hl] using p.adj_getVert_succ (i := 1) (by omega)
  have hsv : Gᶜ.Adj p.snd v := by
    have hn := (hp.adj_getVert_iff_succ (i := 1) (by omega) le_rfl).not.mpr (by omega)
    exact (G.compl_adj _ _).mpr
      ⟨G.ne_of_adj_of_not_adj hus.symm ((G.compl_adj _ _).mp huv).2, by simpa [snd] using hn⟩
  have hut : Gᶜ.Adj u p.penultimate := by
    have hn := (hp.adj_getVert_iff_succ (i := 0) (j := p.length - 1)
      (by omega) (by omega)).not.mpr (by omega)
    exact (G.compl_adj _ _).mpr
      ⟨(G.ne_of_adj_of_not_adj htv ((G.compl_adj _ _).mp huv.symm).2).symm,
        by simpa [penultimate] using hn⟩
  have hq := huv.isInducedPath_toWalk.cons_concat hsv hut (by simpa)
    (by simp [hsv.ne, hus.ne.symm]) (by simp [htv.ne, hut.ne.symm])
    (by simp [hus]) (by simp [htv.symm])
  have hint := interior_cons_concat (p := huv.toWalk) hsv hut
    (by simp [hsv.ne, hus.ne.symm]) (by simp [htv.ne, hut.ne.symm])
  have no {z w : V} (hz : z ∈ r.interior)
      (hw : w ∈ ((huv.toWalk.cons hsv).concat hut).interior) : G.Adj z w := by
    rw [hint] at hw
    simp at hw
    exact (hw.elim (fun e ↦ e ▸ hv z (hs hz)) fun e ↦ e ▸ hu z (hs hz)).symm
  have hpar := hG.compl.even_length_iff_of_isInducedPath hr hq hst.ne
    (fun h ↦ ((G.compl_adj _ _).mp h).2 hst) (by
      rw [internallyDisjoint_iff_disjoint_interior, Set.disjoint_left]
      exact fun _ hw hm ↦ (no hw hm).ne rfl)
    (fun _ hz _ hw h ↦ ((G.compl_adj _ _).mp h).2 (no hz hw))
  exact Nat.not_even_iff_odd.mp (hpar.not.mpr (by simp [Nat.odd_iff]))

private theorem exists_edge_missing (hp : p.IsPath)
    (hdis : ∀ w ∈ p.support, w ∉ X)
    (hi : ∀ w ∈ p.interior, ¬∀ z ∈ X, G.Adj w z)
    (he : (p.completeEdges (X \ {a})).Nonempty) :
    ∃ i < p.length, ∀ j, i ≤ j → j ≤ i + 1 → 0 < j → j < p.length →
      Misses G X a (p.getVert j) := by
  obtain ⟨i, hil, hall⟩ := hp.exists_complete_positions he
  refine ⟨i, hil, fun j hij hji hj hjl ↦ ?_⟩
  obtain ⟨hmem, hadj⟩ := hall j hij hji hj hjl
  refine ⟨hdis _ (p.getVert_mem_support j), fun h ↦ hi _ hmem ?_,
    fun w hw hn ↦ hadj w ⟨hw, hn⟩⟩
  intro w hw
  exact (eq_or_ne w a).elim (fun e ↦ e ▸ h) fun hn ↦ hadj w ⟨hw, hn⟩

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
  obtain ⟨hlen, hij⟩ := Nat.eq_three_of_consecutive_internal_pairs hl hil hjl
    fun k k₁ k₂ k₃ k₄ l l₁ l₂ l₃ l₄ ↦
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
    have hn : r.length ≠ 1 := fun h ↦ ((G.compl_adj _ _).mp (adj_of_length_eq_one h)).2 hxy
    exact (hG.adj_or_adj_of_odd_antipath hr ho hn hz'.1 hz'.2 fun w hw ↦ hz w (hs hw)).elim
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
    have hadj := hG.adj_or_adj_of_odd_antipath hq ho (by omega)
      (ne_of_mem_of_not_mem hw hxX).symm (ne_of_mem_of_not_mem hz hxX).symm fun t ht ↦ by
        obtain ⟨hm, hta, htb⟩ := mem_interior.mp ht
        exact hall x hx t ⟨hs t hm, by simp [hta, htb]⟩
    exact (hadj.resolve_left fun h ↦ hxw h.symm).symm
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
  have hab : a ≠ b := hq.isPath.nil_iff_eq.not.mp (not_nil_iff_lt_length.mpr (by omega))
  have hne := G.ne_of_adj_of_not_adj (hxa.2.2 b (hs b q.end_mem_support) hab.symm) hyb.2.1
  have hem := (mem_completeEdges.mp he).1
  rw [(Sym2.mem_and_mem_iff hne).mp ⟨hx, hy⟩] at hem
  have hxy := p.adj_of_mem_edges hem
  obtain ⟨r, hr, hrlen, hrX⟩ := extend_antipath hq hs hxa hyb hxy
  have hor : Odd r.length := hrlen ▸ ho.add_even even_two
  have outside {z} (hz : ∀ w ∈ X, G.Adj z w) : z ≠ x ∧ z ≠ y :=
    ⟨G.ne_of_adj_of_not_adj (hz _ (hs _ q.start_mem_support)) hxa.2.1,
      G.ne_of_adj_of_not_adj (hz _ (hs _ q.end_mem_support)) hyb.2.1⟩
  rcases (isSubwalk_toWalk_iff_mem_edges hxy).mpr hem with h | h
  · exact hG.exception_of_antipath hp hu hv hxy h (by simp [outside hu]) (by simp [outside hv])
      hr hor hrX
  · exact hG.exception_of_antipath hp hu hv hxy.symm h (by simp [outside hu])
      (by simp [outside hv]) hr.reverse (by simpa) (by simpa)

private theorem exception_of_deletions (hG : G.IsBerge) (hp : p.IsInducedPath)
    (hf : X.Finite) (hc : (Gᶜ.induce X).Preconnected) (hn : ¬G.IsIndepSet X)
    (hdis : ∀ w ∈ p.support, w ∉ X)
    (hu : ∀ w ∈ X, G.Adj u w) (hv : ∀ w ∈ X, G.Adj v w)
    (hi : ∀ w ∈ p.interior, ¬∀ z ∈ X, G.Adj w z)
    (hl : 3 ≤ p.length) (hem : p.completeEdges X = ∅)
    (ih : ∀ Y ⊂ X, (Gᶜ.induce Y).Preconnected → Odd (p.completeEdges Y).card) :
    Exception p X := by
  obtain ⟨x, hx, y, hy, h⟩ := G.exists_adj_of_not_isIndepSet hn
  obtain ⟨a, b, q, hq, hlq, hs, hmax⟩ :=
    hc.exists_longest_isInducedPath hf hx hy h.ne (fun e ↦ ((G.compl_adj _ _).mp e).2 h)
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
  obtain ⟨e, he, h₁, h₂⟩ := p.exists_extra_completeEdge hab hem ha' hb' hab'
  exact hG.exception_of_extra_edge hp hdis hu hv hq hlq hs ho he h₁ h₂

/-! ### Induction on the set and the path -/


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
    · exact hp.isPath.parity_of_complete_edge hi he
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
