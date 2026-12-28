/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.StrongProduct
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Independence numbers of the strong square and strong cube of the pentagon

The largest zero-error code of length two for the pentagon channel has five words. Any two
consecutive rows of the strong square contain at most two points of an independent set, and
summing around the cycle gives the bound; the words `(i, 2i mod 5)` attain it.

The largest zero-error code of length three for the pentagon channel has ten words.
Lovász's theta bound alone allows eleven, since the cube has theta value `5 * √5`.

We slice the code by its last letter. Consecutive slices together form an independent set
in the strong square, so they contain at most five points. A pair attaining five uses each row
and column exactly once. Two disjoint pairs attaining five leave the fifth slice empty.
Consequently, a code with more than ten words would have at least two words in each slice.
A three-point slice would then have two two-point neighbours. These must coincide, leaving
room for at most three words in the remaining two slices.

The interpretation of independent sets in strong powers as codes is due to C. E. Shannon,
*The zero error capacity of a noisy channel* (1956). See also L. Lovász,
*On the Shannon capacity of a graph* (1979).
-/

open Finset

namespace SimpleGraph

local notation "C₅" => cycleGraph 5
local notation "Board" => Fin 5 × Fin 5
local notation "Sq" => (C₅ ⊠ C₅)

-- Slice along the pentagon factor, retaining the disjointness needed for counting.
private theorem pentagon_slices {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {s : Finset (W × Fin 5)} (hs : (G ⊠ C₅).IsIndepSet s) :
    ∃ t : Fin 5 → Finset W, (∀ x i, x ∈ t i ↔ (x, i) ∈ s) ∧
      #s = #(t 0) + #(t 1) + #(t 2) + #(t 3) + #(t 4) ∧ ∀ i j, (C₅).Adj i j →
        Disjoint (t i) (t j) ∧ G.IsIndepSet ↑(t i ∪ t j) := by
  let t (i : Fin 5) := (s.filter fun p ↦ p.2 = i).image Prod.fst
  have ht : ∀ x i, x ∈ t i ↔ (x, i) ∈ s := by simp [t, Prod.exists]
  refine ⟨t, ht, ?_, ?_⟩
  · rw [← Fin.sum_univ_five (fun i ↦ #(t i)),
      card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (by simp)]
    refine sum_congr rfl fun i _ ↦ (card_image_of_injOn ?_).symm
    intro a ha b hb hab
    exact Prod.ext hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  intro i j hij
  constructor
  · refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
    exact hs ((ht x i).mp hx) ((ht x j).mp hy) (by simp [hij.ne])
      (strongProd_adj_right.mpr hij)
  · intro x hx y hy hxy hadj
    simp only [mem_coe, mem_union, ht] at hx hy
    have h : ∀ a b, (x, a) ∈ s → (y, b) ∈ s → (a = b ∨ (C₅).Adj a b) → False :=
      fun a b ha hb hab ↦ hs ha hb (by simp [hxy])
        (strongProd_adj.mpr ⟨by simp [hxy], Or.inr hadj, hab⟩)
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact h _ _ hx hy (.inl rfl)
    · exact h _ _ hx hy (.inr hij)
    · exact h _ _ hx hy (.inr hij.symm)
    · exact h _ _ hx hy (.inl rfl)

-- Every two consecutive rows use at most two columns. Equality in the sum of the
-- five inequalities forces every row to be a singleton.
private theorem square_rows {s : Finset Board} (hs : (Sq).IsIndepSet s) :
    #s ≤ 5 ∧ (#s = 5 → ∀ i, ∃ y, (y, i) ∈ s) := by
  obtain ⟨t, ht, hsum, hpair⟩ := pentagon_slices hs
  have hα := ((cliqueFree_compl C₅).mpr TauCeti.indepSetFree_three_cycleGraph_five).cliqueNum_lt
  rw [cliqueNum_compl] at hα
  have h : ∀ i j, (C₅).Adj i j → #(t i) + #(t j) ≤ 2 := by
    intro i j hij
    obtain ⟨hd, hi⟩ := hpair i j hij
    rw [← card_union_of_disjoint hd]
    exact Nat.le_of_lt_succ (hi.card_le_indepNum.trans_lt hα)
  have h01 := h 0 1 (by decide)
  have h12 := h 1 2 (by decide)
  have h23 := h 2 3 (by decide)
  have h34 := h 3 4 (by decide)
  have h40 := h 4 0 (by decide)
  refine ⟨by omega, fun h5 i ↦ ?_⟩
  have hi : 0 < #(t i) := by
    have hpos : 0 < #(t 0) ∧ 0 < #(t 1) ∧ 0 < #(t 2) ∧ 0 < #(t 3) ∧ 0 < #(t 4) := by omega
    fin_cases i <;> simp only [Fin.reduceFinMk] <;> tauto
  obtain ⟨y, hy⟩ := card_pos.mp hi
  exact ⟨y, (ht y i).mp hy⟩

-- Columns in the three rows through a point and its two neighbours. The outer columns
-- differ, since otherwise the two remaining rows and this column give three independent
-- letters in the pentagon.
private theorem square_triple {s : Finset Board} (hs : (Sq).IsNIndepSet 5 s) (i : Fin 5) :
    ∃ a b c : Fin 5, (a, i - 1) ∈ s ∧ (b, i) ∈ s ∧ (c, i + 1) ∈ s ∧
      C₅ᶜ.Adj a b ∧ C₅ᶜ.Adj b c ∧ a ≠ c := by
  choose f hf using (square_rows hs.isIndepSet).2 hs.card_eq
  have h : ∀ j k, (C₅).Adj j k → C₅ᶜ.Adj (f j) (f k) := by
    intro j k hjk
    rw [compl_adj]
    have hn := hs.isIndepSet (hf j) (hf k) (by simp [hjk.ne])
    exact not_or.mp fun he ↦ hn (strongProd_adj.mpr ⟨by simp [hjk.ne], he, .inr hjk⟩)
  have hcycle : ∀ j : Fin 5, (C₅).Adj (j - 1) j ∧ (C₅).Adj j (j + 1) ∧
      (C₅).Adj (j + 1) (j + 2) ∧ (C₅).Adj (j + 2) (j - 2) ∧ (C₅).Adj (j - 2) (j - 1) :=
    by decide
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hcycle i
  refine ⟨_, _, _, hf _, hf _, hf _, h _ _ h₁, h _ _ h₂, fun he ↦ ?_⟩
  have ht := cliqueFree_three_iff.mp
    ((cliqueFree_compl C₅).mpr TauCeti.indepSetFree_three_cycleGraph_five)
  exact ht _ _ (h _ _ h₃) _ (he ▸ (h _ _ h₅).symm) (h _ _ h₄)

private abbrev Near (a b : Fin 5) : Prop := a = b ∨ (C₅).Adj a b

-- A full board meets the horizontal or vertical segment through every point p.
private theorem exists_axial {s : Finset Board} (hs : (Sq).IsNIndepSet 5 s) (p : Board) :
    ∃ q ∈ s, Near p.1 q.1 ∧ Near p.2 q.2 ∧ (p.1 = q.1 ∨ p.2 = q.2) := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hac⟩ := square_triple hs p.2
  have h : ∀ a b c x : Fin 5, C₅ᶜ.Adj a b → C₅ᶜ.Adj b c → a ≠ c →
      x = a ∨ Near x b ∨ x = c := by decide
  rcases h a b c p.1 hab hbc hac with e | e | e
  · exact ⟨_, ha, .inl e, (by decide : ∀ i : Fin 5, Near i (i - 1)) _, .inl e⟩
  · exact ⟨_, hb, e, .inl rfl, .inr rfl⟩
  · exact ⟨_, hc, .inl e, .inr (TauCeti.cycleGraph_adj_add_one (by decide) _), .inl e⟩

-- At a point outside a full board, two of its neighbours are occupied, in different
-- rows and different columns.
private theorem exists_blockers {s : Finset Board} (hs : (Sq).IsNIndepSet 5 s)
    {p : Board} (hp : p ∉ s) :
    ∃ a ∈ s, ∃ b ∈ s, a.1 ≠ b.1 ∧ a.2 ≠ b.2 ∧
      (Near p.1 a.1 ∧ Near p.2 a.2) ∧ (Near p.1 b.1 ∧ Near p.2 b.2) := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hac⟩ := square_triple hs p.2
  have hxb : p.1 ≠ b := fun he ↦ hp (by rwa [← he] at hb)
  have h : ∀ a b c x : Fin 5, C₅ᶜ.Adj a b → C₅ᶜ.Adj b c → a ≠ c → x ≠ b →
      Near x a ∧ Near x b ∨ Near x a ∧ Near x c ∨ Near x b ∧ Near x c := by decide
  have hr : ∀ i : Fin 5, i - 1 ≠ i ∧ i - 1 ≠ i + 1 ∧ i ≠ i + 1 ∧
      Near i (i - 1) ∧ Near i (i + 1) := by decide
  obtain ⟨h₁, h₂, h₃, hl, hr⟩ := hr p.2
  rcases h a b c p.1 hab hbc hac hxb with ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩
  · exact ⟨_, ha, _, hb, hab.ne, h₁, ⟨u, hl⟩, v, .inl rfl⟩
  · exact ⟨_, ha, _, hc, hac, h₂, ⟨u, hl⟩, v, hr⟩
  · exact ⟨_, hb, _, hc, hbc.ne, h₃, ⟨u, .inl rfl⟩, v, hr⟩

private abbrev Fits (s t : Finset Board) : Prop :=
  Disjoint s t ∧ (Sq).IsIndepSet ↑(s ∪ t)

variable {s t u v w : Finset Board}

private theorem Fits.symm (h : Fits s t) : Fits t s :=
  ⟨h.1.symm, by rw [union_comm]; exact h.2⟩

private theorem Fits.full (h : Fits s t) (hc : #s + #t = 5) :
    (Sq).IsNIndepSet 5 (s ∪ t) :=
  ⟨h.2, (card_union_of_disjoint h.1).trans hc⟩

private theorem Fits.separated (h : Fits s t) {p q : Board} (hp : p ∈ s) (hq : q ∈ t) :
    ¬(Near p.1 q.1 ∧ Near p.2 q.2) := by
  rw [← eq_or_strongProd_adj_iff]
  have hne : p ≠ q := fun e ↦ Finset.disjoint_left.mp h.1 hp (e.symm ▸ hq)
  exact not_or.mpr ⟨hne, h.2 (mem_union_left _ hp) (mem_union_right _ hq) hne⟩

-- Two disjoint full pairs around the cycle leave no room for a point p in the fifth slice.
-- Its axial neighbour q in the first pair must lie in u. The two neighbours in the other
-- pair must lie in v, but q can avoid only one row or column in the neighbourhood of p.
private theorem empty_of_full_pairs (hst : Fits s t) (htu : Fits t u) (huv : Fits u v)
    (hvw : Fits v w) (hws : Fits w s) (hl : #t + #u = 5) (hr : #v + #w = 5) :
    #s = 0 := by
  by_contra! hn
  obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨q, hq, hx, hy, he⟩ := exists_axial (htu.full hl) p
  have hqu := (mem_union.mp hq).resolve_left fun ht ↦ hst.separated hp ht ⟨hx, hy⟩
  have hp' : p ∉ v ∪ w := by
    intro h
    rcases mem_union.mp h with hv | hw
    · exact huv.symm.separated hv hqu ⟨hx, hy⟩
    · exact Finset.disjoint_left.mp hws.1 hw hp
  obtain ⟨a, ha, b, hb, hx', hy', hpa, hpb⟩ := exists_blockers (hvw.full hr) hp'
  have hav := (mem_union.mp ha).resolve_right fun hw ↦ hws.symm.separated hp hw hpa
  have hbv := (mem_union.mp hb).resolve_right fun hw ↦ hws.symm.separated hp hw hpb
  have hqa := huv.separated hqu hav
  have hqb := huv.separated hqu hbv
  have h : ∀ x y a b : Fin 5, Near x y → Near x a → Near x b → a ≠ b →
      Near y a ∨ Near y b := by decide
  rcases he with e | e
  · rcases h _ _ _ _ hy hpa.2 hpb.2 hy' with ha | hb
    · exact hqa ⟨e ▸ hpa.1, ha⟩
    · exact hqb ⟨e ▸ hpb.1, hb⟩
  · rcases h _ _ _ _ hx hpa.1 hpb.1 hx' with ha | hb
    · exact hqa ⟨ha, e ▸ hpa.2⟩
    · exact hqb ⟨hb, e ▸ hpb.2⟩

-- If a full pair consists of two points and three points, a new point avoiding the
-- triple must be close to both of the other two points.
private theorem blockers_of_pair (hst : Fits s t) (hs : #s = 2) (ht : #t = 3)
    (hut : Fits u t) {p : Board} (hp : p ∈ u) (hp' : p ∉ s) :
    (∀ a ∈ s, Near p.1 a.1 ∧ Near p.2 a.2) ∧
      ∃ a ∈ s, ∃ b ∈ s, a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  have hpt := Finset.disjoint_left.mp hut.1 hp
  obtain ⟨a, ha, b, hb, hx, hy, hpa, hpb⟩ :=
    exists_blockers (hst.full (by omega)) (p := p) (by simp [hp', hpt])
  have ha' := (mem_union.mp ha).resolve_right fun h ↦ hut.separated hp h hpa
  have hb' := (mem_union.mp hb).resolve_right fun h ↦ hut.separated hp h hpb
  have he : {a, b} = s := by
    refine eq_of_subset_of_card_le (by simp [insert_subset_iff, ha', hb']) ?_
    rw [card_pair (fun h ↦ hx (congrArg Prod.fst h)), hs]
  refine ⟨?_, a, ha', b, hb', hx, hy⟩
  rw [← he]
  simp [hpa, hpb]

-- A triple has a unique two-point completion. Two distinct points in a second completion
-- would both have to see the first pair, forcing them to be equal or adjacent.
private theorem eq_of_full_pairs (hst : Fits s t) (hut : Fits u t) (hs : #s = 2)
    (ht : #t = 3) (hu : #u = 2) : u = s := by
  refine eq_of_subset_of_card_le (fun p hp ↦ ?_) (by omega)
  by_contra hp'
  obtain ⟨hpa, a, ha, b, hb, hx, hy⟩ := blockers_of_pair hst hs ht hut hp hp'
  obtain ⟨q, hq, hne⟩ := exists_mem_ne (s := u) (by omega) p
  have hn := hut.2 (mem_union_left t hp) (mem_union_left t hq) hne.symm
  have hpq : ¬(Near p.1 q.1 ∧ Near p.2 q.2) :=
    fun h ↦ hn ((eq_or_strongProd_adj_iff.mpr h).resolve_left hne.symm)
  have hqa := (blockers_of_pair hst hs ht hut hq (fun h ↦ hpq (hpa q h))).1
  have h : ∀ x y a b : Fin 5, Near x a → Near x b → Near y a → Near y b → a ≠ b →
      Near x y := by decide
  exact hpq ⟨h _ _ _ _ (hpa a ha).1 (hpa b hb).1 (hqa a ha).1 (hqa b hb).1 hx,
    h _ _ _ _ (hpa a ha).2 (hpa b hb).2 (hqa a ha).2 (hqa b hb).2 hy⟩

private theorem Fits.card_le (h : Fits s t) : #s + #t ≤ 5 := by
  rw [← card_union_of_disjoint h.1]
  exact (square_rows h.2).1

-- When two full pairs meet in a triple, the equal outer slices can be identified.
-- The remaining three slices then fit together on one board.
private theorem card_le_of_triple (hst : Fits s t) (htu : Fits t u) (huv : Fits u v)
    (hvw : Fits v w) (hws : Fits w s) (hs : #s = 2) (ht : #t = 3) (hu : #u = 2) :
    #v + #w ≤ 3 := by
  obtain rfl := eq_of_full_pairs hst htu.symm hs ht hu
  have h : Fits u (v ∪ w) := by
    refine ⟨disjoint_union_right.mpr ⟨huv.1, hws.1.symm⟩, ?_⟩
    have hv := huv.2
    have hw := hws.symm.2
    simp only [coe_union, isIndepSet_iff, Set.pairwise_union] at hv hw ⊢
    exact ⟨hv.1, by simpa [isIndepSet_iff, Set.pairwise_union] using hvw.2,
      fun a ha b hb ↦ hb.elim (hv.2.2 a ha b) (hw.2.2 a ha b)⟩
  have hle := h.card_le
  rw [card_union_of_disjoint hvw.1] at hle
  omega

-- If the code has more than ten words, each slice has size at least two. A singleton
-- would force two disjoint full pairs among the four other slices.
private theorem two_le_of_large (hst : Fits s t) (htu : Fits t u) (huv : Fits u v)
    (hvw : Fits v w) (hws : Fits w s) (h : 10 < #s + #t + #u + #v + #w) : 2 ≤ #s := by
  have := htu.card_le
  have := hvw.card_le
  by_contra! hs
  have he := empty_of_full_pairs hst htu huv hvw hws (by omega) (by omega)
  omega

private theorem five_slices_le (hst : Fits s t) (htu : Fits t u) (huv : Fits u v)
    (hvw : Fits v w) (hws : Fits w s) : #s + #t + #u + #v + #w ≤ 10 := by
  by_contra! h
  have hs := two_le_of_large hst htu huv hvw hws h
  have ht := two_le_of_large htu huv hvw hws hst (by omega)
  have hu := two_le_of_large huv hvw hws hst htu (by omega)
  have hv := two_le_of_large hvw hws hst htu huv (by omega)
  have hw := two_le_of_large hws hst htu huv hvw (by omega)
  -- A slice of size at least three now forces the pattern 2,3,2 on it and its neighbours.
  have small : ∀ {a b c d e}, Fits a b → Fits b c → Fits c d → Fits d e → Fits e a →
      2 ≤ #a → 2 ≤ #c → 2 ≤ #d → 2 ≤ #e → #b ≤ 2 := by
    intro a b c d e hab hbc hcd hde hea ha hc hd he
    by_contra! hb
    have := hab.card_le
    have := hbc.card_le
    have := card_le_of_triple hab hbc hcd hde hea (by omega) (by omega) (by omega)
    omega
  have := small hst htu huv hvw hws hs hu hv hw
  have := small htu huv hvw hws hst ht hv hw hs
  have := small huv hvw hws hst htu hu hw hs ht
  have := small hvw hws hst htu huv hv hs ht hu
  have := small hws hst htu huv hvw hw ht hu hv
  omega

-- The strong square, on words of length two, as a graph on the board.
private def strongPowTwoIso : (C₅).strongPow 2 ≃g Sq :=
  ((C₅).strongPowSuccIso 1).trans (Iso.strongProdCongr (C₅).strongPowOneIso Iso.refl)

/-- **The strong square of the pentagon has independence number five**, attained by the words
`(i, 2i mod 5)`. -/
public theorem indepNum_strongPow_cycleGraph_five_two :
    ((cycleGraph 5).strongPow 2).indepNum = 5 := by
  rw [indepNum_congr strongPowTwoIso]
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (Sq).exists_isNIndepSet_indepNum
    exact hs.card_eq.symm.trans_le (square_rows hs.isIndepSet).1
  · let a : Finset Board := {(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)}
    have ha : (Sq).IsIndepSet ↑a := by decide +revert
    exact (by decide : 5 ≤ #a).trans ha.card_le_indepNum

/-- **The strong cube of the pentagon has independence number ten.** Thus the best
length-three code has fewer words than the theta bound rounded down. -/
public theorem indepNum_strongPow_cycleGraph_five_three :
    ((cycleGraph 5).strongPow 3).indepNum = 10 := by
  apply le_antisymm
  · rw [indepNum_congr ((C₅).strongPowSuccIso 2),
      indepNum_congr (Iso.strongProdCongr strongPowTwoIso (Iso.refl (G := C₅)))]
    obtain ⟨s, hs⟩ := (Sq ⊠ C₅).exists_isNIndepSet_indepNum
    obtain ⟨t, -, hsum, h⟩ := pentagon_slices hs.isIndepSet
    rw [← hs.card_eq, hsum]
    exact five_slices_le (h 0 1 (by decide)) (h 1 2 (by decide)) (h 2 3 (by decide))
      (h 3 4 (by decide)) (h 4 0 (by decide))
  · -- Append either of two nonadjacent letters to each word of the square code.
    let b : Finset (Fin 5) := {0, 2}
    have hb : (C₅).IsIndepSet ↑b := by decide +revert
    have h := (C₅).indepNum_mul_le_indepNum_strongPow_add 2 1
    rw [indepNum_strongPow_cycleGraph_five_two, indepNum_congr (C₅).strongPowOneIso] at h
    have h2 : 2 ≤ (C₅).indepNum := (by decide : 2 ≤ #b).trans hb.card_le_indepNum
    exact (Nat.mul_le_mul_left 5 h2).trans h

end SimpleGraph
