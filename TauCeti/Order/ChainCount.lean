/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Preorder.Finite
import TauCeti.Order.Fin.Monotone

/-!
# Chains and multichains between two elements

For elements `a, b` of a locally finite order `P`, a chain of length `k` from `a` to `b` is
`a = t₀ < t₁ < ... < t_k = b`, counted as its set of elements, and an `m`-step multichain from `a`
to `b` is `a = t₀ ≤ t₁ ≤ ... ≤ t_m = b`. This file counts both.

## Main definitions

* `TauCeti.numChains P k a b`: the number `c_k(a, b)` of chains of length `k` from `a`
  to `b`.
* `TauCeti.numMultichains P m a b`: the number of `m`-step multichains from `a` to `b`.

## Main statements

* `TauCeti.numChains_succ`, `TauCeti.numMultichains_succ`: the recursions
  `c_(k + 1)(a, b) = ∑_{a ≤ x < b} c_k(a, x)` and the same over `a ≤ x ≤ b` for multichains.
* `TauCeti.numChains_card_eq_zero`: in a finite poset `P`, there is no chain of length `#P`.
-/

public section

open Finset

namespace TauCeti

section Chains

variable (P : Type*) [PartialOrder P] [LocallyFiniteOrder P]

/-- The number `c_k(a, b)` of chains `a = t₀ < t₁ < ... < t_k = b` of length `k` from `a` to `b`,
each counted as its set of elements: a chain of `P` with `k + 1` elements that contains `a` and
`b` and lies in the interval `[a, b]`. -/
noncomputable def numChains (k : ℕ) (a b : P) : ℕ :=
  Nat.card {C : Finset P //
    IsChain (· ≤ ·) (C : Set P) ∧ a ∈ C ∧ b ∈ C ∧ C ⊆ Icc a b ∧ #C = k + 1}

variable {P}

theorem numChains_def (k : ℕ) (a b : P) :
    numChains P k a b = Nat.card {C : Finset P //
      IsChain (· ≤ ·) (C : Set P) ∧ a ∈ C ∧ b ∈ C ∧ C ⊆ Icc a b ∧ #C = k + 1} :=
  (rfl)

variable [DecidableEq P]

open scoped Classical in
/-- The chains of length `k` from `a` to `b`, as a finset of finsets. -/
private noncomputable def chainFinset (k : ℕ) (a b : P) : Finset (Finset P) :=
  {C ∈ (Icc a b).powerset | IsChain (· ≤ ·) (C : Set P) ∧ a ∈ C ∧ b ∈ C ∧ #C = k + 1}

private lemma mem_chainFinset {k : ℕ} {a b : P} {C : Finset P} :
    C ∈ chainFinset k a b ↔
      IsChain (· ≤ ·) (C : Set P) ∧ a ∈ C ∧ b ∈ C ∧ C ⊆ Icc a b ∧ #C = k + 1 := by
  classical
  simp only [chainFinset, mem_filter, mem_powerset]
  tauto

private lemma numChains_eq_card (k : ℕ) (a b : P) : numChains P k a b = #(chainFinset k a b) := by
  rw [numChains, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun C ↦ mem_chainFinset.symm)

/-- A chain from `a` to `x` does not contain an element `b` with `x < b`. -/
private lemma notMem_of_mem_chainFinset {k : ℕ} {a x b : P} {D : Finset P}
    (hD : D ∈ chainFinset k a x) (hxb : x < b) : b ∉ D := fun hb ↦ by
  obtain ⟨-, -, -, hDs, -⟩ := mem_chainFinset.1 hD
  exact lt_irrefl x (hxb.trans_le (mem_Icc.1 (hDs hb)).2)

/-- Two chains from `a` with the same set of elements have the same top element. -/
private lemma eq_of_mem_chainFinset {k l : ℕ} {a x y : P} {D : Finset P}
    (hx : D ∈ chainFinset k a x) (hy : D ∈ chainFinset l a y) : x = y := by
  obtain ⟨-, -, hxD, hxs, -⟩ := mem_chainFinset.1 hx
  obtain ⟨-, -, hyD, hys, -⟩ := mem_chainFinset.1 hy
  exact le_antisymm (mem_Icc.1 (hys hxD)).2 (mem_Icc.1 (hxs hyD)).2

/-- There is one chain of length `0` from `a` to `b` if `a = b`, and none otherwise. -/
@[simp]
theorem numChains_zero (a b : P) : numChains P 0 a b = if a = b then 1 else 0 := by
  rw [numChains_eq_card]
  split_ifs with h
  · subst h
    refine card_eq_one.2 ⟨{a}, eq_singleton_iff_unique_mem.2 ⟨?_, fun C hC ↦ ?_⟩⟩
    · rw [mem_chainFinset, coe_singleton, Icc_self]
      exact ⟨IsChain.singleton, mem_singleton_self a, mem_singleton_self a, subset_rfl,
        card_singleton a⟩
    · obtain ⟨-, ha, -, -, hc⟩ := mem_chainFinset.1 hC
      obtain ⟨c, rfl⟩ := card_eq_one.1 hc
      rw [mem_singleton.1 ha]
  · refine card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun C hC ↦ h ?_)
    obtain ⟨-, ha, hb, -, hc⟩ := mem_chainFinset.1 hC
    obtain ⟨c, rfl⟩ := card_eq_one.1 hc
    exact (mem_singleton.1 ha).trans (mem_singleton.1 hb).symm

/-- Erasing the top element `b` of a chain of length `k + 1` from `a` to `b` leaves a chain of
length `k` from `a` to some `x` with `a ≤ x < b`. -/
private lemma exists_erase_mem_chainFinset {k : ℕ} {a b : P} {C : Finset P}
    (hC : C ∈ chainFinset (k + 1) a b) : ∃ x ∈ Ico a b, C.erase b ∈ chainFinset k a x := by
  obtain ⟨hC, haC, hbC, hCs, hcard⟩ := mem_chainFinset.1 hC
  have hab : a ≠ b := by
    rintro rfl
    have := card_le_card hCs
    rw [Icc_self, card_singleton, hcard] at this
    omega
  obtain ⟨x, hx⟩ := (C.erase b).exists_maximal ⟨a, mem_erase.2 ⟨hab, haC⟩⟩
  obtain ⟨hxb, hxC⟩ := mem_erase.1 hx.prop
  have hDx : C.erase b ⊆ Icc a x := fun y hy ↦ by
    have hyC := mem_of_mem_erase hy
    refine mem_Icc.2 ⟨(mem_Icc.1 (hCs hyC)).1, ?_⟩
    rcases eq_or_ne y x with rfl | hyx
    · exact le_rfl
    exact (hC hyC hxC hyx).elim id (hx.2 hy)
  refine ⟨x, mem_Ico.2 ⟨(mem_Icc.1 (hCs hxC)).1, lt_of_le_of_ne (mem_Icc.1 (hCs hxC)).2 hxb⟩,
    mem_chainFinset.2 ⟨hC.mono (coe_subset.2 (erase_subset b C)), mem_erase.2 ⟨hab, haC⟩,
      hx.prop, hDx, by rw [card_erase_of_mem hbC, hcard, Nat.add_sub_cancel]⟩⟩

omit [DecidableEq P] in
/-- The chain recursion `c_(k + 1)(a, b) = ∑_{a ≤ x < b} c_k(a, x)`: removing the top element
`b` of a chain of length `k + 1` from `a` to `b` leaves a chain of length `k` from `a` to some
`x` with `a ≤ x < b`. -/
theorem numChains_succ (k : ℕ) (a b : P) :
    numChains P (k + 1) a b = ∑ x ∈ Ico a b, numChains P k a x := by
  classical
  simp only [numChains_eq_card]
  rw [← card_sigma]
  refine (card_bij (fun p _ ↦ insert b p.2) (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_)
    fun C hC ↦ ?_).symm
  · obtain ⟨hxab, hp⟩ := mem_sigma.1 hp
    obtain ⟨hax, hxb⟩ := mem_Ico.1 hxab
    obtain ⟨hD, haD, -, hDs, hcard⟩ := mem_chainFinset.1 hp
    rw [mem_chainFinset, coe_insert, card_insert_of_notMem (notMem_of_mem_chainFinset hp hxb),
      hcard]
    exact ⟨hD.insert fun d hd _ ↦ Or.inr ((mem_Icc.1 (hDs hd)).2.trans hxb.le),
      mem_insert_of_mem haD, mem_insert_self b _,
      insert_subset (right_mem_Icc.2 (hax.trans hxb.le))
        (hDs.trans (Icc_subset_Icc_right hxb.le)), rfl⟩
  · obtain ⟨hp₁, hp₂⟩ := mem_sigma.1 hp
    obtain ⟨hq₁, hq₂⟩ := mem_sigma.1 hq
    have h₂ : p.2 = q.2 := by
      rw [← erase_insert (notMem_of_mem_chainFinset hp₂ (mem_Ico.1 hp₁).2), hpq,
        erase_insert (notMem_of_mem_chainFinset hq₂ (mem_Ico.1 hq₁).2)]
    rw [h₂] at hp₂
    exact Sigma.ext (eq_of_mem_chainFinset hp₂ hq₂) (heq_of_eq h₂)
  · obtain ⟨x, hx, hD⟩ := exists_erase_mem_chainFinset hC
    obtain ⟨-, -, hbC, -, -⟩ := mem_chainFinset.1 hC
    exact ⟨⟨x, C.erase b⟩, mem_sigma.2 ⟨hx, hD⟩, insert_erase hbC⟩

omit [DecidableEq P] in
/-- A finite poset `P` has no chain of length `#P`, since a chain has at most `#P` elements. -/
theorem numChains_card_eq_zero [Fintype P] (a b : P) : numChains P (Fintype.card P) a b = 0 := by
  classical
  rw [numChains_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
  intro C hC
  obtain ⟨-, -, -, -, hcard⟩ := mem_chainFinset.1 hC
  have := card_le_univ C
  rw [hcard] at this
  omega

end Chains

section Multichains

variable (P : Type*) [Preorder P] [LocallyFiniteOrder P]

/-- The number of multichains `a = t₀ ≤ t₁ ≤ ... ≤ t_m = b` with `m` steps from `a` to `b`. Each
element of such a multichain lies in the interval `[a, b]`. -/
noncomputable def numMultichains (m : ℕ) (a b : P) : ℕ :=
  Nat.card {f : Fin (m + 1) → Icc a b // Monotone f ∧ (f 0 : P) = a ∧ (f (Fin.last m) : P) = b}

variable {P}

theorem numMultichains_def (m : ℕ) (a b : P) :
    numMultichains P m a b = Nat.card
      {f : Fin (m + 1) → Icc a b // Monotone f ∧ (f 0 : P) = a ∧ (f (Fin.last m) : P) = b} :=
  (rfl)

/-- `numMultichains P m a b` is the number of monotone maps `f : Fin (m + 1) → P` with
`f 0 = a` and `f (Fin.last m) = b`. -/
theorem numMultichains_eq_natCard (m : ℕ) (a b : P) :
    numMultichains P m a b =
      Nat.card {f : Fin (m + 1) → P // Monotone f ∧ f 0 = a ∧ f (Fin.last m) = b} := by
  rw [numMultichains_def, ← Nat.card_congr (monotoneIccEquiv m a b)]
  exact Nat.card_congr
    { toFun f := ⟨fun i ↦ ⟨f.val i, mem_Icc.1 (f.val i).property⟩, fun _ _ h ↦ f.property.1 h,
        f.property.2⟩
      invFun f := ⟨fun i ↦ ⟨f.val i, mem_Icc.2 (f.val i).property⟩, fun _ _ h ↦ f.property.1 h,
        f.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- There is one `0`-step multichain from `a` to `b` if `a = b`, and none otherwise. -/
@[simp]
theorem numMultichains_zero [DecidableEq P] (a b : P) :
    numMultichains P 0 a b = if a = b then 1 else 0 := by
  rw [numMultichains_eq_natCard]
  split_ifs with h
  · subst h
    exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g ↦ Subtype.ext <| _root_.funext fun i ↦ by
      rw [Fin.fin_one_eq_zero i, f.property.2.1, g.property.2.1]⟩,
      ⟨⟨fun _ ↦ a, monotone_const, rfl, rfl⟩⟩⟩
  · exact Nat.card_eq_zero.2 (.inl ⟨fun f ↦ h (f.property.2.1.symm.trans f.property.2.2)⟩)

/-- The multichain recursion: an `(m + 1)`-step multichain from `a` to `b` is an `m`-step
multichain from `a` to some `x ∈ [a, b]` followed by `b`. -/
theorem numMultichains_succ (m : ℕ) (a b : P) :
    numMultichains P (m + 1) a b = ∑ x ∈ Icc a b, numMultichains P m a x := by
  simp only [numMultichains_eq_natCard]
  rw [Nat.card_congr (monotoneInitEquiv m a b), Nat.card_sigma,
    sum_subtype (Icc a b) fun _ ↦ mem_Icc.trans Set.mem_Icc.symm]

end Multichains

end TauCeti
