/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Order.Chain
import TauCeti.Order.Interval.Finset.Basic

/-!
# Philip Hall's theorem: the Möbius function as an alternating sum over chains

For any elements `a` and `b` of a locally finite poset, `μ(a, b)` equals the alternating sum
`∑ (-1)^(#C - 1)` over all chains `C ⊆ [a, b]` containing `a` and `b` (`TauCeti.altChains_eq_mu`).
This is Philip Hall's theorem, proved from the recurrence `μ(a, b) = -∑_{y ∈ [a, b)} μ(a, y)` by
removing the greatest element `b` from each chain.

## Main definitions

* `TauCeti.chainsBetween a b`: the finite chains contained in `[a, b]` that contain `a` and `b`.
* `TauCeti.altChains a b`: the alternating sum `∑ C ∈ chainsBetween a b, (-1) ^ (#C - 1)`.

## Main results

* `TauCeti.altChains_eq_mu`: Philip Hall's theorem, `altChains a b = mu ℤ a b`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Proposition 3.8.5 (Philip
  Hall's theorem).
-/

public section

namespace TauCeti

open Finset IncidenceAlgebra

section MobiusChains

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]

open scoped Classical in
/-- The finite chains contained in `[a, b]` with least element `a` and greatest element `b`. -/
noncomputable def chainsBetween (a b : P) : Finset (Finset P) :=
  (Icc a b).powerset.filter fun C => IsChain (· ≤ ·) (C : Set P) ∧ a ∈ C ∧ b ∈ C

open scoped Classical in
/-- The alternating sum `∑ (-1)^(#C - 1)` over the chains from `a` to `b`. -/
noncomputable def altChains (a b : P) : ℤ :=
  ∑ C ∈ chainsBetween a b, (-1 : ℤ) ^ (C.card - 1)

/-- Definition of `altChains a b` as the alternating sum over `chainsBetween a b`. -/
theorem altChains_def (a b : P) :
    altChains a b = ∑ C ∈ chainsBetween a b, (-1 : ℤ) ^ (C.card - 1) := by
  rfl

/-- Membership in `chainsBetween a b`: a chain inside `[a, b]` containing `a` and `b`. -/
@[simp]
theorem mem_chainsBetween {a b : P} {C : Finset P} :
    C ∈ chainsBetween a b ↔
      C ⊆ Icc a b ∧ IsChain (· ≤ ·) (C : Set P) ∧ a ∈ C ∧ b ∈ C := by
  classical
  simp [chainsBetween]

/-- When `¬a ≤ b`, there are no chains from `a` to `b`. -/
theorem chainsBetween_eq_empty_of_not_le {a b : P} (h : ¬a ≤ b) : chainsBetween a b = ∅ := by
  ext C
  simp only [mem_chainsBetween, notMem_empty, iff_false, not_and]
  intro hsub _ ha _
  exact h (mem_Icc.1 (hsub ha)).2

/-- When `¬a ≤ b`, the alternating chain sum vanishes. -/
theorem altChains_eq_zero_of_not_le {a b : P} (h : ¬a ≤ b) : altChains a b = 0 := by
  rw [altChains, chainsBetween_eq_empty_of_not_le h, sum_empty]

/-- The only chain from `a` to `a` is `{a}`. -/
@[simp]
theorem chainsBetween_self (a : P) : chainsBetween a a = {{a}} := by
  ext C
  rw [mem_chainsBetween, mem_singleton]
  constructor
  · rintro ⟨hsub, -, ha, -⟩
    ext y
    simp only [mem_singleton]
    exact ⟨fun hy => by
      obtain ⟨h1, h2⟩ := mem_Icc.1 (hsub hy)
      exact le_antisymm h2 h1, fun hy => hy ▸ ha⟩
  · rintro rfl
    refine ⟨singleton_subset_iff.2 (left_mem_Icc.2 le_rfl), ?_, mem_singleton_self _,
      mem_singleton_self _⟩
    simp

/-- The alternating chain sum from `a` to `a` is `1`. -/
@[simp]
theorem altChains_self (a : P) : altChains a a = 1 := by
  rw [altChains, chainsBetween_self, sum_singleton, card_singleton]
  simp

open scoped Classical in
/-- The predecessor of `b` in a chain `C` from `a` to `b`: the greatest element of `C \ {b}`. -/
private noncomputable def chainPred (a b : P) (C : Finset P) : P :=
  if h : ∃ m, IsGreatest ((C.erase b : Finset P) : Set P) m then h.choose else a

private theorem erase_nonempty_of_mem_chainsBetween {a b : P} (hab : a ≠ b) {C : Finset P}
    (hC : C ∈ chainsBetween a b) : (C.erase b).Nonempty := by
  obtain ⟨-, -, ha, -⟩ := mem_chainsBetween.1 hC
  exact ⟨a, mem_erase.2 ⟨hab, ha⟩⟩

private theorem exists_chainPred_spec {a b : P} (hab : a ≠ b) {C : Finset P}
    (hC : C ∈ chainsBetween a b) :
    ∃ m, IsGreatest ((C.erase b : Finset P) : Set P) m := by
  obtain ⟨-, hch, -, -⟩ := mem_chainsBetween.1 hC
  exact (hch.mono (by simp)).exists_isGreatest (C.erase b).finite_toSet
    (coe_nonempty.2 (erase_nonempty_of_mem_chainsBetween hab hC))

private theorem chainPred_spec {a b : P} (hab : a ≠ b) {C : Finset P}
    (hC : C ∈ chainsBetween a b) :
    IsGreatest ((C.erase b : Finset P) : Set P) (chainPred a b C) := by
  have hs := exists_chainPred_spec hab hC
  rw [chainPred, dite_eq_left hs]
  exact hs.choose_spec

private theorem chainPred_mem {a b : P} (hab : a ≠ b) {C : Finset P}
    (hC : C ∈ chainsBetween a b) : chainPred a b C ∈ C.erase b :=
  (chainPred_spec hab hC).1

private theorem le_chainPred {a b : P} (hab : a ≠ b) {C : Finset P}
    (hC : C ∈ chainsBetween a b) {y : P} (hy : y ∈ C.erase b) : y ≤ chainPred a b C :=
  (chainPred_spec hab hC).2 hy

private theorem chainPred_mem_Ico {a b : P} (hab : a ≠ b) {C : Finset P}
    (hC : C ∈ chainsBetween a b) : chainPred a b C ∈ Ico a b := by
  obtain ⟨hsub, -, -, -⟩ := mem_chainsBetween.1 hC
  have hm := chainPred_mem hab hC
  obtain ⟨h1, h2⟩ := mem_Icc.1 (hsub (mem_of_mem_erase hm))
  exact mem_Ico.2 ⟨h1, lt_of_le_of_ne h2 (ne_of_mem_erase hm)⟩

private theorem erase_mem_chainsBetween {a b : P} (hab : a ≠ b) {C : Finset P}
    (hC : C ∈ chainsBetween a b) : C.erase b ∈ chainsBetween a (chainPred a b C) := by
  obtain ⟨hsub, hch, ha, -⟩ := mem_chainsBetween.1 hC
  refine mem_chainsBetween.2 ⟨fun y hy => mem_Icc.2
    ⟨(mem_Icc.1 (hsub (mem_of_mem_erase hy))).1, le_chainPred hab hC hy⟩,
    hch.mono (by simp), mem_erase.2 ⟨hab, ha⟩, chainPred_mem hab hC⟩

private theorem insert_mem_chainsBetween {a b y : P} (hy : y < b) {D : Finset P}
    (hD : D ∈ chainsBetween a y) : insert b D ∈ chainsBetween a b := by
  obtain ⟨hsub, hch, ha, -⟩ := mem_chainsBetween.1 hD
  have hay : a ≤ y := (mem_Icc.1 (hsub ha)).2
  refine mem_chainsBetween.2 ⟨fun z hz => ?_, ?_, mem_insert_of_mem ha, mem_insert_self _ _⟩
  · rcases mem_insert.1 hz with rfl | hz
    · exact mem_Icc.2 ⟨hay.trans hy.le, le_rfl⟩
    · obtain ⟨h1, h2⟩ := mem_Icc.1 (hsub hz)
      exact mem_Icc.2 ⟨h1, h2.trans hy.le⟩
  · intro u hu v hv huv
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact absurd rfl huv
    · exact Or.inr ((mem_Icc.1 (hsub hv)).2.trans hy.le)
    · exact Or.inl ((mem_Icc.1 (hsub hu)).2.trans hy.le)
    · exact hch hu hv huv

private theorem erase_insert_of_mem_chainsBetween {a b y : P} (hy : y < b) {D : Finset P}
    (hD : D ∈ chainsBetween a y) : (insert b D).erase b = D := by
  obtain ⟨hsub, -, -, -⟩ := mem_chainsBetween.1 hD
  rw [erase_insert]
  intro h
  exact hy.not_ge (mem_Icc.1 (hsub h)).2

private theorem chainPred_insert {a b y : P} (hy : y < b) {D : Finset P}
    (hD : D ∈ chainsBetween a y) : chainPred a b (insert b D) = y := by
  obtain ⟨hsub, -, ha, hyd⟩ := mem_chainsBetween.1 hD
  have hab : a ≠ b := ((mem_Icc.1 (hsub ha)).2.trans_lt hy).ne
  have hmem := erase_mem_chainsBetween hab (insert_mem_chainsBetween hy hD)
  rw [erase_insert_of_mem_chainsBetween hy hD] at hmem
  obtain ⟨hsub', -, -, hp⟩ := mem_chainsBetween.1 hmem
  exact le_antisymm (mem_Icc.1 (hsub hp)).2 (mem_Icc.1 (hsub' hyd)).2

private theorem altChains_eq_neg_sum {a b : P} (hab : a ≠ b) :
    altChains a b = -∑ y ∈ Ico a b, altChains a y := by
  classical
  rw [altChains, ← sum_neg_distrib]
  have hfib : ∑ C ∈ chainsBetween a b, (-1 : ℤ) ^ (C.card - 1) =
      ∑ y ∈ Ico a b, ∑ C ∈ (chainsBetween a b).filter (fun C => chainPred a b C = y),
        (-1 : ℤ) ^ (C.card - 1) := by
    refine (sum_fiberwise_of_maps_to ?_ _).symm
    intro C hC
    exact chainPred_mem_Ico hab hC
  rw [hfib]
  refine sum_congr rfl fun y hy => ?_
  rw [altChains]
  have hyb : y < b := (mem_Ico.1 hy).2
  rw [← sum_neg_distrib]
  refine sum_nbij' (fun C => C.erase b) (fun D => insert b D) ?_ ?_ ?_ ?_ ?_
  · intro C hC
    simp only [mem_filter] at hC
    have := erase_mem_chainsBetween hab hC.1
    rwa [hC.2] at this
  · intro D hD
    simp only [mem_filter]
    exact ⟨insert_mem_chainsBetween hyb hD, chainPred_insert hyb hD⟩
  · intro C hC
    simp only [mem_filter] at hC
    exact insert_erase (mem_chainsBetween.1 hC.1).2.2.2
  · intro D hD
    exact erase_insert_of_mem_chainsBetween hyb hD
  · intro C hC
    simp only [mem_filter] at hC
    have hbc : b ∈ C := (mem_chainsBetween.1 hC.1).2.2.2
    have hcard : (C.erase b).card + 1 = C.card := card_erase_add_one hbc
    have hpos : 1 ≤ (C.erase b).card := card_pos.2 (erase_nonempty_of_mem_chainsBetween hab hC.1)
    obtain ⟨k, hk⟩ : ∃ k, (C.erase b).card = k + 1 := ⟨(C.erase b).card - 1, by omega⟩
    rw [← hcard, hk]
    simp [pow_succ]

/-- *Philip Hall's theorem*: in a locally finite poset, `μ(a, b)` is the alternating sum
`∑ (-1)^(#C - 1)` over all chains `C ⊆ [a, b]` with endpoints `a` and `b`. -/
theorem altChains_eq_mu (a b : P) : altChains a b = mu ℤ a b := by
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    by_cases hab : a = b
    · subst b
      rw [altChains_self, mu_self]
    · rw [altChains_eq_neg_sum hab, mu_eq_neg_sum_Ico_of_ne hab]
      congr 1
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hay, hyb⟩ := mem_Ico.1 hy
      exact ih _ (hn ▸ card_Icc_lt_card_Icc_right (hay.trans hyb.le) le_rfl hyb) y rfl

end MobiusChains

end TauCeti
