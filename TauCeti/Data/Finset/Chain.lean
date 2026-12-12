/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Interval.Finset.Nat

/-!
# Chains of finite sets

Counting lemmas for chains of finite sets ordered by inclusion: in a chain, the size of a member
determines it, so a chain of nonempty subsets of `U` has at most `#U` members, and a chain of
subsets of `U` with `#U` members misses exactly one of the sizes `0, …, #U`. The sets comparable
with every member of such a chain are then counted explicitly.

## Main results

* `Finset.eq_of_comparable_of_card_eq`: two comparable finite sets of equal size are equal.
* `Finset.card_le_of_isChain`: a chain of nonempty subsets of `U` has at most `#U` members.
* `Finset.exists_card_ne_of_isChain`: a chain of `#U` subsets of `U` misses exactly one size.
* `Finset.card_eq_and_comparable_iff_of_isChain`: the sets of the missing size comparable with
  a chain are the sets `insert x A` with `x ∈ B \ A`, for the members `A ⊆ B` of adjacent sizes.
* `Finset.card_filter_comparable_eq_two_of_isChain`: exactly two nonempty subsets of `U` outside
  a chain of `#U - 1` nonempty subsets of `U` containing `U` are comparable with all of it.
-/

public section

namespace Finset

variable {α : Type*} {S T U : Finset α} {𝒮 : Finset (Finset α)}

/-- Two comparable finite sets of the same size are equal. -/
theorem eq_of_comparable_of_card_eq (h : S ⊆ T ∨ T ⊆ S) (hc : #S = #T) : S = T :=
  h.elim (fun h => eq_of_subset_of_card_le h hc.ge) fun h => (eq_of_subset_of_card_le h hc.le).symm

/-- Of two comparable finite sets, the one of smaller size is contained in the other. -/
theorem subset_of_comparable_of_card_le (h : S ⊆ T ∨ T ⊆ S) (hc : #S ≤ #T) : S ⊆ T :=
  h.elim id fun h => (eq_of_subset_of_card_le h hc).ge

/-- In a chain of finite sets, the size determines the member. -/
theorem injOn_card_of_isChain {s : Set (Finset α)} (hs : IsChain (· ⊆ ·) s) : Set.InjOn card s :=
  fun _ hS _ hT h => eq_of_comparable_of_card_eq (hs.total hS hT) h

/-- A chain of nonempty subsets of `U` has at most `#U` members. -/
theorem card_le_of_isChain (hchain : IsChain (· ⊆ ·) (𝒮 : Set (Finset α)))
    (hsub : ∀ S ∈ 𝒮, S.Nonempty ∧ S ⊆ U) : #𝒮 ≤ #U :=
  calc #𝒮 ≤ #(Icc 1 #U) := card_le_card_of_injOn card (fun S hS => mem_Icc.2
          ⟨card_pos.2 (hsub S hS).1, card_le_card (hsub S hS).2⟩) (injOn_card_of_isChain hchain)
    _ = #U := by simp

/-- A chain `𝒮` of subsets of `U` with `#U` members misses exactly one of the sizes `0, …, #U`. -/
theorem exists_card_ne_of_isChain (hchain : IsChain (· ⊆ ·) (𝒮 : Set (Finset α)))
    (hsub : ∀ S ∈ 𝒮, S ⊆ U) (hcard : #𝒮 = #U) :
    ∃ j ≤ #U, ∀ t ≤ #U, (∃ S ∈ 𝒮, #S = t) ↔ t ≠ j := by
  have himage : 𝒮.image card ⊆ range (#U + 1) := fun t ht => by
    obtain ⟨S, hS, rfl⟩ := mem_image.1 ht
    exact mem_range.2 (Nat.lt_succ_of_le (card_le_card (hsub S hS)))
  have h1 : #(range (#U + 1) \ 𝒮.image card) = 1 := by
    rw [card_sdiff_of_subset himage, card_image_of_injOn (injOn_card_of_isChain hchain), hcard,
      card_range]
    omega
  obtain ⟨j, hj⟩ := card_eq_one.1 h1
  have hj' (t : ℕ) : t ∈ range (#U + 1) ∧ t ∉ 𝒮.image card ↔ t = j := by
    rw [← mem_sdiff, hj, mem_singleton]
  refine ⟨j, Nat.le_of_lt_succ (mem_range.1 ((hj' j).2 rfl).1), fun t ht => ?_⟩
  rw [← mem_image, ← not_iff_not, not_not, ← hj', and_iff_right (mem_range.2 (by omega))]

variable [DecidableEq α]

/-- Let `A` and `B` be members of sizes `j - 1` and `j + 1` of a chain `𝒮` of finite sets, no
member of which has size `j`. The sets of size `j` comparable with every member of `𝒮` are the
sets `insert x A` with `x ∈ B \ A`. -/
theorem card_eq_and_comparable_iff_of_isChain (hchain : IsChain (· ⊆ ·) (𝒮 : Set (Finset α)))
    {j : ℕ} (hj : ∀ S ∈ 𝒮, #S ≠ j) {A B : Finset α} (hA : A ∈ 𝒮) (hB : B ∈ 𝒮)
    (hAc : #A + 1 = j) (hBc : #B = j + 1) :
    (#T = j ∧ ∀ S ∈ 𝒮, S ⊆ T ∨ T ⊆ S) ↔ ∃ x ∈ B \ A, insert x A = T := by
  have hAB : A ⊆ B := subset_of_comparable_of_card_le (hchain.total hA hB) (by omega)
  constructor
  · rintro ⟨hTj, hTc⟩
    have hAT : A ⊆ T := subset_of_comparable_of_card_le (hTc A hA) (by omega)
    have hTB : T ⊆ B := subset_of_comparable_of_card_le (hTc B hB).symm (by omega)
    obtain ⟨x, hxA, rfl⟩ := exists_eq_insert_iff.2 ⟨hAT, by omega⟩
    exact ⟨x, mem_sdiff.2 ⟨hTB (mem_insert_self x A), hxA⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxB, hxA⟩ := mem_sdiff.1 hx
    refine ⟨by rw [card_insert_of_notMem hxA, hAc], fun S hS => ?_⟩
    rcases lt_or_gt_of_ne (hj S hS) with h | h
    · exact .inl ((subset_of_comparable_of_card_le (hchain.total hS hA) (by omega)).trans
        (subset_insert x A))
    · exact .inr ((insert_subset hxB hAB).trans
        (subset_of_comparable_of_card_le (hchain.total hB hS) (by omega)))

/-- Let `𝒮` be a chain of `k` nonempty subsets of a set `U` of size `k + 1`, with `U ∈ 𝒮`.
Exactly two nonempty subsets of `U` outside `𝒮` are comparable with every member of `𝒮`. -/
theorem card_filter_comparable_eq_two_of_isChain (hchain : IsChain (· ⊆ ·) (𝒮 : Set (Finset α)))
    {k : ℕ} (hU : #U = k + 1) (h𝒮 : #𝒮 = k) (hU𝒮 : U ∈ 𝒮) (hsub : ∀ S ∈ 𝒮, S.Nonempty ∧ S ⊆ U) :
    #{T ∈ U.powerset | T.Nonempty ∧ T ∉ 𝒮 ∧ ∀ S ∈ 𝒮, S ⊆ T ∨ T ⊆ S} = 2 := by
  -- adjoin the empty set: a chain of `k + 1` subsets of `U`, whose sizes miss one value `j`
  have hempty : ∅ ∉ 𝒮 := fun h => not_nonempty_empty (hsub ∅ h).1
  have hmem {S : Finset α} : S ∈ insert ∅ 𝒮 ↔ S = ∅ ∨ S ∈ 𝒮 := mem_insert
  have hchain' : IsChain (· ⊆ ·) ((insert ∅ 𝒮 : Finset (Finset α)) : Set (Finset α)) := by
    rw [coe_insert]
    exact hchain.insert fun S _ _ => .inl (empty_subset S)
  obtain ⟨j, hjU, hj⟩ := exists_card_ne_of_isChain hchain'
    (fun S hS => (hmem.1 hS).elim (fun h => h ▸ empty_subset U) fun hS => (hsub S hS).2)
    (by rw [card_insert_of_notMem hempty, h𝒮, hU])
  have hj0 : j ≠ 0 := fun h => (hj 0 (Nat.zero_le _)).1 ⟨∅, mem_insert_self _ _, rfl⟩ h.symm
  have hjk : j ≠ k + 1 := fun h =>
    (hj (k + 1) hU.ge).1 ⟨U, mem_insert_of_mem hU𝒮, hU⟩ h.symm
  -- the members `A` and `B` of sizes `j - 1` and `j + 1`
  obtain ⟨A, hA, hAc⟩ := (hj (j - 1) (by omega)).2 (by omega)
  obtain ⟨B, hB, hBc⟩ := (hj (j + 1) (by omega)).2 (by omega)
  have hj' : ∀ S ∈ insert ∅ 𝒮, #S ≠ j := fun S hS h => (hj j hjU).1 ⟨S, hS, h⟩ rfl
  have hT : {T ∈ U.powerset | T.Nonempty ∧ T ∉ 𝒮 ∧ ∀ S ∈ 𝒮, S ⊆ T ∨ T ⊆ S} =
      (B \ A).image (insert · A) := by
    ext T
    rw [mem_image, ← card_eq_and_comparable_iff_of_isChain hchain' hj' hA hB (by omega) hBc,
      mem_filter, mem_powerset]
    simp only [hmem, forall_eq_or_imp, empty_subset, true_or, true_and]
    constructor
    · rintro ⟨hTU, hTne, hT𝒮, hTc⟩
      refine ⟨by_contra fun h => ?_, hTc⟩
      obtain ⟨S, hS, hSc⟩ := (hj #T (hU ▸ card_le_card hTU)).2 h
      have hTc' : T ⊆ S ∨ S ⊆ T :=
        (hmem.1 hS).elim (fun h => .inr (h ▸ empty_subset T)) fun hS => (hTc S hS).symm
      obtain rfl : T = S := eq_of_comparable_of_card_eq hTc' hSc.symm
      exact (hmem.1 hS).elim hTne.ne_empty hT𝒮
    · rintro ⟨hTj, hTc⟩
      refine ⟨subset_of_comparable_of_card_le (hTc U hU𝒮).symm (by omega),
        card_pos.1 (by omega), fun h => hj' T (mem_insert_of_mem h) hTj, hTc⟩
  rw [hT, card_image_of_injOn fun x hx y _ h => (insert_inj (mem_sdiff.1 hx).2).1 h,
    card_sdiff_of_subset (subset_of_comparable_of_card_le (hchain'.total hA hB) (by omega))]
  omega

end Finset
