/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Finset.Prod
import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Minimizers on finite sets

A function on a nonempty finite linearly ordered set has a last minimizer: its value is minimal
on the set and strictly smaller than its value at every later point of the set
(`Finset.exists_last_min_image`). This is the choice of the last vertex of minimal height in the
two-cut construction of Littelmann root operators, used in
`TauCeti.exists_strictly_rising_of_isAChain`.

More generally, any number `n ≤ #s` of points of a finite set `s` can be taken among the smallest
values of a function: some `t ⊆ s` with `n` elements has no value above a value outside it
(`Finset.exists_subset_card_eq_forall_le`).

A point `t` outside a finite set `Z` lies strictly between its neighbours in `Z`, taken in
`WithBot` and `WithTop` so that a missing neighbour is `⊥` or `⊤`; no point of `Z` lies between
`t` and any point of that gap (`Finset.exists_lt_lt_forall_notMem_uIcc`). Consequently, any set
whose membership propagates across closed intervals avoiding `Z` is a finite union of points and
open intervals with endpoints in `α ∪ {-∞}` and `α ∪ {+∞}`
(`Finset.exists_eq_setOf_mem_or_exists_lt_lt`).

On a nonempty finite set `s`, a supremum over the elements of `s` lying below its maximum is the
supremum over `s` (`Finset.iSup_le_max'_eq`). This identifies a running supremum up to the last
time of `s`, over the times of `s`, with the maximum over `s`, as in Doob's inequality over a finite
set of times (`TauCeti.eLpNorm_iSup_mem_condLExp_le`).

If every value of `f` on a finite set `s` is at most every value of `g` on a finite set `t`, then
some element lies between `f '' s` and `g '' t` (`TauCeti.exists_between_image_of_forall_le`),
which is used to separate the two sides of a bipartition in signed-sum gap estimates.

On a nonempty finite set, some element minimises `f` and, among the minimisers of `f`,
minimises `g` (`Finset.exists_lexMin`); this is used to choose vertex atoms in the Watkins–Mader
bound for vertex-transitive graphs.

Rounding up to a finite set `D` containing `T`, that is sending `s` to the least point of `D` above
`min s T`, is a monotone map (`TauCeti.exists_monotone_isLeast`).
-/

public section

namespace Finset

/-- A function on a nonempty finite linearly ordered set attains its minimum at a last point.
Every later point of the set has strictly larger value. -/
theorem exists_last_min_image {α β : Type*} [LinearOrder α] [LinearOrder β]
    (s : Finset α) (f : α → β) (hs : s.Nonempty) :
    ∃ a ∈ s, (∀ b ∈ s, f a ≤ f b) ∧ ∀ b ∈ s, a < b → f a < f b := by
  classical
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image f hs
  let t := s.filter fun b ↦ f b = f a
  have ht : t.Nonempty := ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have hlast := mem_filter.mp (t.max'_mem ht)
  refine ⟨t.max' ht, hlast.1, ?_, ?_⟩
  · intro b hb
    rw [hlast.2]
    exact hmin b hb
  · intro b hb hab
    rw [hlast.2]
    refine lt_of_le_of_ne (hmin b hb) fun h ↦ ?_
    exact hab.not_ge (t.le_max' b (mem_filter.mpr ⟨hb, h.symm⟩))

/-- Any number `n ≤ #s` of points of `s` can be chosen among the smallest values of `f`: some
`t ⊆ s` with `n` elements has `f a ≤ f b` for every `a ∈ t` and every `b ∈ s` outside `t`. -/
theorem exists_subset_card_eq_forall_le {α β : Type*} [LinearOrder β] (s : Finset α) (f : α → β)
    {n : ℕ} (hn : n ≤ #s) : ∃ t ⊆ s, #t = n ∧ ∀ a ∈ t, ∀ b ∈ s, b ∉ t → f a ≤ f b := by
  classical
  induction n with
  | zero => exact ⟨∅, empty_subset s, card_empty, by simp⟩
  | succ n ih =>
    obtain ⟨t, hts, htn, ht⟩ := ih (Nat.le_of_succ_le hn)
    have hne : (s \ t).Nonempty :=
      sdiff_nonempty.mpr fun h ↦ by have := card_le_card h; omega
    obtain ⟨a, ha, hmin⟩ := (s \ t).exists_min_image f hne
    rw [mem_sdiff] at ha
    refine ⟨insert a t, insert_subset ha.1 hts, by rw [card_insert_of_notMem ha.2, htn], ?_⟩
    intro c hc b hb hbt
    have hbt' : b ∉ t := fun h ↦ hbt (mem_insert_of_mem h)
    rcases mem_insert.mp hc with rfl | hc
    · exact hmin b (mem_sdiff.mpr ⟨hb, hbt'⟩)
    · exact ht c hc b hb hbt'

/-- A point `t` outside a finite set `Z` lies strictly between neighbours `a` and `b` taken from
`Z` together with `⊥` and `⊤` respectively. No point of `Z` lies in `uIcc t u` for any `u`
strictly between `a` and `b`. -/
theorem exists_lt_lt_forall_notMem_uIcc {α : Type*} [LinearOrder α] {Z : Finset α} {t : α}
    (ht : t ∉ Z) :
    ∃ a ∈ insert ⊥ (Z.image (↑)), ∃ b ∈ insert ⊤ (Z.image (↑)),
      a < (t : WithBot α) ∧ (t : WithTop α) < b ∧
        ∀ u : α, a < u → (u : WithTop α) < b → ∀ z ∈ Z, z ∉ Set.uIcc t u := by
  classical
  refine ⟨(Z.filter (· < t)).max, ?_, (Z.filter (t < ·)).min, ?_, ?_, ?_, ?_⟩
  · exact insert_subset_insert _ (image_subset_image (filter_subset _ _))
      (max_mem_insert_bot_image_coe _)
  · exact insert_subset_insert _ (image_subset_image (filter_subset _ _))
      (min_mem_insert_top_image_coe _)
  · rw [max_eq_sup_coe, Finset.sup_lt_iff (WithBot.bot_lt_coe t)]
    simp
  · rw [min_eq_inf_withTop, Finset.lt_inf_iff (WithTop.coe_lt_top t)]
    simp
  · rintro u hau hub z hz
    rcases lt_trichotomy z t with hzt | rfl | hzt
    · exact Set.notMem_uIcc_of_lt hzt
        (WithBot.coe_lt_coe.1 ((le_max (mem_filter.2 ⟨hz, hzt⟩)).trans_lt hau))
    · exact (ht hz).elim
    · exact Set.notMem_uIcc_of_gt hzt
        (WithTop.coe_lt_coe.1 (hub.trans_le (min_le (mem_filter.2 ⟨hz, hzt⟩))))

/-- If membership in a set `s` of a linear order propagates across every closed interval
`uIcc t u` avoiding a finite set `Z`, then `s` is a finite union of points and open intervals
with endpoints in `α ∪ {-∞}` and `α ∪ {+∞}`. Factored from the finite-endpoint partition
argument of `TauCeti.isSemialgebraic_fin_one_iff`. -/
theorem exists_eq_setOf_mem_or_exists_lt_lt {α : Type*} [LinearOrder α] (Z : Finset α)
    {s : Set α} (h : ∀ ⦃t u : α⦄, (∀ z ∈ Z, z ∉ Set.uIcc t u) → t ∈ s → u ∈ s) :
    ∃ (F : Finset α) (J : Finset (WithBot α × WithTop α)),
      s = {x : α | x ∈ F ∨ ∃ p ∈ J, p.1 < (x : WithBot α) ∧ (x : WithTop α) < p.2} := by
  classical
  refine ⟨Z.filter (· ∈ s),
    ((insert ⊥ (Z.image (↑))) ×ˢ (insert ⊤ (Z.image (↑)))).filter fun p =>
      ∀ t : α, p.1 < (t : WithBot α) → (t : WithTop α) < p.2 → t ∈ s, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, mem_filter, mem_product, Prod.exists]
  constructor
  · intro hxs
    by_cases hxZ : x ∈ Z
    · exact Or.inl ⟨hxZ, hxs⟩
    obtain ⟨a, ha, b, hb, hax, hxb, hab⟩ := exists_lt_lt_forall_notMem_uIcc hxZ
    exact Or.inr ⟨a, b, ⟨⟨ha, hb⟩, fun u hau hub => h (hab u hau hub) hxs⟩, hax, hxb⟩
  · rintro (⟨-, hxs⟩ | ⟨a, b, ⟨-, hsub⟩, hax, hxb⟩)
    · exact hxs
    · exact hsub x hax hxb

/-- On a nonempty finite set `s` of a linear order, the supremum over the elements of `s`, viewed
as a subtype, that lie below the maximum `s.max'` of `s` is the supremum over `s`: every element
of `s` lies below the maximum. -/
theorem iSup_le_max'_eq {ι α : Type*} [LinearOrder ι] [CompleteLattice α] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → α) :
    ⨆ (j : s) (_ : j ≤ ⟨s.max' hs, s.max'_mem hs⟩), f j = ⨆ i ∈ s, f i :=
  (iSup_congr fun j ↦ iSup_pos (s.le_max' _ j.property)).trans
    (iSup_subtype' (p := (· ∈ s)) (f := fun i _ ↦ f i)).symm

/-- In a nonempty finite family, some member minimises `f` and, among the minimisers of `f`,
minimises `g`. -/
theorem exists_lexMin {α β γ : Type*} [LinearOrder β] [LinearOrder γ]
    (s : Finset α) (hs : s.Nonempty) (f : α → β) (g : α → γ) :
    ∃ a ∈ s, ∀ b ∈ s, f a ≤ f b ∧ (f b ≤ f a → g a ≤ g b) := by
  obtain ⟨a, ha, h⟩ := s.exists_min_image (fun x ↦ toLex (f x, g x)) hs
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  rcases Prod.Lex.toLex_le_toLex.mp (h b hb) with hlt | ⟨heq, hle⟩
  · exact ⟨hlt.le, fun hba ↦ absurd hba hlt.not_ge⟩
  · exact ⟨heq.le, fun _ ↦ hle⟩

end Finset

namespace TauCeti

/-- **Finite separator.** If two finite sets `s`, `t` and functions `f`, `g` into a nonempty
linearly ordered type satisfy `f i ≤ g j` for every `i ∈ s` and `j ∈ t`, then there is a
separator `A` with `f i ≤ A` on `s` and `A ≤ g j` on `t`. -/
theorem exists_between_image_of_forall_le {ι α : Type*} [LinearOrder α] [Nonempty α]
    {s t : Finset ι} {f g : ι → α} (hfg : ∀ i ∈ s, ∀ j ∈ t, f i ≤ g j) :
    ∃ A : α, (∀ i ∈ s, f i ≤ A) ∧ ∀ j ∈ t, A ≤ g j := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨Classical.arbitrary α, by simp, by simp⟩
    · exact ⟨t.inf' ht g, by simp, fun j hj ↦ Finset.inf'_le g hj⟩
  · obtain ⟨m, hm, hmax⟩ := s.exists_max_image f hs
    exact ⟨f m, fun i hi ↦ hmax i hi, fun j hj ↦ hfg m hm j hj⟩

/-- **Rounding up to a finite set** `D`: for `T ∈ D`, there is a monotone map sending every `s` to
the least point of `D` above `min s T`. -/
theorem exists_monotone_isLeast {ι : Type*} [LinearOrder ι] {D : Finset ι} {T : ι}
    (hT : T ∈ D) :
    ∃ φ : ι → ι, Monotone φ ∧ ∀ s, IsLeast (↑D ∩ Set.Ici (min s T)) (φ s) := by
  have h (s : ι) : ∃ x, IsLeast (↑D ∩ Set.Ici (min s T)) x := by
    have hne : (D.filter fun d ↦ min s T ≤ d).Nonempty :=
      ⟨T, Finset.mem_filter.2 ⟨hT, min_le_right _ _⟩⟩
    have := Finset.isLeast_min' _ hne
    rw [Finset.coe_filter] at this
    exact ⟨_, this⟩
  choose φ hφ using h
  exact ⟨φ, fun s t hst ↦ (hφ s).2
    ⟨(hφ t).1.1, (min_le_min_right T hst).trans (hφ t).1.2⟩, hφ⟩

end TauCeti
