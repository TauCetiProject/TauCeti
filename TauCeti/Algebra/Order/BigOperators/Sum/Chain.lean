/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Sum.Indicator
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Data.Finset.Max
import TauCeti.Order.Chain

/-!
# Positive expansions in indicators of nested sets

A nonnegative function with finite range is a positive linear combination of indicators of
its nonempty superlevel sets at positive values in its range. This works for natural numbers
as well as real numbers, so it describes lattice points in the same coordinates as real points.

Both the chain and the coefficients on it are unique. The chain can be read off from the
function by taking superlevel sets (`IsChain.mem_iff_exists_pos_superlevel`). For a fixed chain,
even without positivity, the coefficients are determined by the sum
(`IsChain.sum_indicator_eq_sum_indicator_iff`).
-/

public section

open Set Function

variable {α R : Type*} {𝓕 : Finset (Set α)} {c d : Set α → R}

section Expansion

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R] [ExistsAddOfLE R]

/-- A finite set of positive levels admits positive widths whose partial sums are the levels.
Each width measures the gap from the preceding level, starting at zero. -/
theorem Finset.exists_pos_sum_ite_le_eq (s : Finset R) (hs : ∀ t ∈ s, 0 < t) :
    ∃ b : R → R, (∀ t ∈ s, 0 < b t) ∧ ∀ t ∈ s, (∑ u ∈ s, if u ≤ t then b u else 0) = t := by
  classical
  induction s using Finset.induction_on_max with
  | empty => exact ⟨0, by simp⟩
  | insert a s hmax ih =>
    obtain ⟨b, hb, he⟩ := ih fun t ht ↦ hs t (Finset.mem_insert_of_mem ht)
    have hlt : ∑ u ∈ s, b u < a := by
      rcases s.eq_empty_or_nonempty with rfl | hn
      · simpa using hs a (Finset.mem_insert_self ..)
      have hm := s.max'_mem hn
      have hsum := he _ hm
      rw [Finset.sum_congr rfl (g := b) (fun u hu ↦ ite_eq_left (s.le_max' u hu))] at hsum
      exact hsum.trans_lt (hmax _ hm)
    obtain ⟨v, hv, hgap⟩ := exists_pos_add_of_lt' hlt
    have hne : ∀ t ∈ s, t ≠ a := fun t ht ↦ (hmax t ht).ne
    refine ⟨update b a v, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · simpa using hv
      · simpa [hne t ht] using hb t ht
    intro t ht
    rw [Finset.sum_insert (fun ha ↦ hne a ha rfl)]
    rcases Finset.mem_insert.1 ht with rfl | ht
    · rw [ite_eq_left le_rfl, update_self, add_comm]
      apply Eq.trans _ hgap
      refine congrArg (· + v) (Finset.sum_congr rfl fun u hu ↦ ?_)
      simp [(hmax u hu).le, hne u hu]
    · rw [ite_eq_right (hmax t ht).not_ge, zero_add]
      exact (Finset.sum_congr rfl fun u hu ↦ by rw [update_of_ne (hne u hu)]).trans (he t ht)

/-- A nonnegative function with finite range is a sum of positive multiples of indicators
along the chain of its superlevel sets at attained positive levels. -/
theorem Set.Finite.exists_sum_indicator_superlevel {w : α → R} (hfin : (w '' support w).Finite)
    (hw : 0 ≤ w) :
    ∃ 𝓕 : Finset (Set α), IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧
      (∀ F, F ∈ 𝓕 ↔ ∃ e, 0 < w e ∧ F = {x | w e ≤ w x}) ∧
      ∃ c : Set α → R, (∀ F ∈ 𝓕, 0 < c F) ∧ ∑ F ∈ 𝓕, F.indicator (fun _ ↦ c F) = w := by
  classical
  let s := hfin.toFinset
  let L := fun t : R ↦ {x | t ≤ w x}
  have hs (t) : t ∈ s ↔ ∃ e, 0 < w e ∧ w e = t := by
    simp only [s, Finite.mem_toFinset, mem_image, mem_support]
    exact exists_congr fun e ↦ and_congr_left' (hw e).lt_iff_ne'.symm
  have hpos : ∀ t ∈ s, 0 < t := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := (hs t).1 ht
    exact he
  have inj : InjOn L (s : Set R) := by
    intro a ha b hb hab
    obtain ⟨e, _, rfl⟩ := (hs a).1 ha
    obtain ⟨f, _, rfl⟩ := (hs b).1 hb
    have he : e ∈ L (w e) := le_rfl
    have hf : f ∈ L (w f) := le_rfl
    exact le_antisymm (hab.ge hf) (hab.le he)
  obtain ⟨b, hb, hsum⟩ := s.exists_pos_sum_ite_le_eq hpos
  refine ⟨s.image L, ?_, ?_, b ∘ invFunOn L s, ?_, ?_⟩
  · rw [Finset.coe_image]
    have hL : Antitone L := fun _ _ h _ hx ↦ h.trans hx
    exact hL.isChain_image (isChain_of_trichotomous _)
  · intro F
    simp only [Finset.mem_image, hs, L]
    grind
  · intro F hF
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hF
    rw [comp_apply, inj.leftInvOn_invFunOn ht]
    exact hb t ht
  · rw [Finset.sum_image inj]
    funext x
    rw [Finset.sum_apply]
    calc
      _ = ∑ t ∈ s, if t ≤ w x then b t else 0 := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [comp_apply, inj.leftInvOn_invFunOn ht]
        simp [L, indicator]
      _ = w x := by
        rcases (hw x).eq_or_lt with h | h
        · rw [← h]
          exact Finset.sum_eq_zero fun t ht ↦ ite_eq_right (hpos t ht).not_ge
        exact hsum _ ((hs _).2 ⟨x, h, rfl⟩)

end Expansion

namespace IsChain

/-- On a chain of nonempty sets, the coefficients of an indicator sum are uniquely determined.
This includes integer lattice coordinates and does not require division or subtraction. -/
theorem sum_indicator_eq_sum_indicator_iff [AddCancelCommMonoid R]
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hne : ∀ F ∈ 𝓕, F.Nonempty) :
    (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) = (∑ F ∈ 𝓕, F.indicator fun _ ↦ d F) ↔
      ∀ F ∈ 𝓕, c F = d F := by
  classical
  refine ⟨fun h ↦ ?_, fun he ↦ Finset.sum_congr rfl fun F hF ↦ by rw [he F hF]⟩
  -- Evaluate at the first appearance of the largest set where the coefficients differ.
  by_contra! hdiff
  let S := {F ∈ (𝓕 : Set (Set α)) | c F ≠ d F}
  have hS : IsChain (· ⊆ ·) S := h𝓕.mono fun _ hF ↦ hF.1
  obtain ⟨F, ⟨hF, hneF⟩, htop⟩ :=
    hS.exists_isGreatest (𝓕.finite_toSet.sep _) (by simpa [S, Set.nonempty_def] using hdiff)
  obtain ⟨p, -, hp⟩ := h𝓕.exists_embedding_mem_iff_subset 𝓕.finite_toSet
    (fun G hG ↦ (hne G hG).empty_ssubset)
  let e := p ⟨F, hF⟩
  have he : e ∈ F := (hp ⟨F, hF⟩ ⟨F, hF⟩).2 Subset.rfl
  have heq := congrFun h e
  rw [Finset.sum_apply, Finset.sum_apply, ← Finset.add_sum_erase _ _ hF,
    ← Finset.add_sum_erase _ (fun G ↦ G.indicator (fun _ ↦ d G) e) hF,
    indicator_of_mem he, indicator_of_mem he] at heq
  apply hneF
  refine add_right_cancel (heq.trans (congrArg (d F + ·) ?_))
  refine Finset.sum_congr rfl fun G hG ↦ ?_
  obtain ⟨hneG, hG⟩ := Finset.mem_erase.1 hG
  by_cases heG : e ∈ G
  · have hc : c G = d G := by
      by_contra hne'
      exact hneG (Subset.antisymm (htop ⟨hG, hne'⟩) ((hp ⟨F, hF⟩ ⟨G, hG⟩).1 heG))
    rw [hc]
  simp [heG]

/-- For a sum with strictly positive coefficients, the members of a chain of nonempty sets
are precisely the superlevel sets at attained positive levels. -/
theorem mem_iff_exists_pos_superlevel [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] {w : α → R} {F : Set α}
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hne : ∀ G ∈ 𝓕, G.Nonempty)
    (hc : ∀ G ∈ 𝓕, 0 < c G) (hw : (∑ G ∈ 𝓕, G.indicator fun _ ↦ c G) = w) :
    F ∈ 𝓕 ↔ ∃ e, 0 < w e ∧ F = {x | w e ≤ w x} := by
  have hle (e x : α) : w e ≤ w x ↔ ∀ G ∈ 𝓕, e ∈ G → x ∈ G := by
    rw [← hw, h𝓕.sum_indicator_apply_le_iff hc]
  have hpos (e : α) : 0 < w e ↔ ∃ G ∈ 𝓕, e ∈ G := by
    rw [← hw, Finset.sum_apply,
      Finset.sum_pos_iff_of_nonneg (f := fun G ↦ G.indicator (fun _ ↦ c G) e)
      (fun G hG ↦ indicator_nonneg (fun _ _ ↦ (hc G hG).le) e)]
    exact exists_congr fun G ↦ and_congr_right fun hG ↦ by
      by_cases he : e ∈ G <;> simp [he, hc G hG]
  constructor
  · intro hF
    obtain ⟨p, -, hp⟩ := h𝓕.exists_embedding_mem_iff_subset 𝓕.finite_toSet
      (fun G hG ↦ (hne G hG).empty_ssubset)
    let e := p ⟨F, hF⟩
    have he : e ∈ F := (hp ⟨F, hF⟩ ⟨F, hF⟩).2 Subset.rfl
    refine ⟨e, (hpos e).2 ⟨F, hF, he⟩, Set.ext fun x ↦ ?_⟩
    simp only [mem_ofPred_eq, hle]
    exact ⟨fun hx G hG heG ↦ (hp ⟨F, hF⟩ ⟨G, hG⟩).1 heG hx, fun h ↦ h F hF he⟩
  · rintro ⟨e, he, rfl⟩
    let S := {G ∈ (𝓕 : Set (Set α)) | e ∈ G}
    have hS : IsChain (· ⊆ ·) S := h𝓕.mono fun _ hG ↦ hG.1
    obtain ⟨G, ⟨hG, heG⟩, hmin⟩ := hS.exists_isLeast (𝓕.finite_toSet.sep _)
      (by simpa [S, Set.nonempty_def] using (hpos e).1 he)
    have heq : {x | w e ≤ w x} = G := by
      ext x
      simp only [mem_ofPred_eq, hle]
      exact ⟨fun h ↦ h G hG heG, fun hx H hH heH ↦ hmin ⟨hH, heH⟩ hx⟩
    rwa [heq]

end IsChain
