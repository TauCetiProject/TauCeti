/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Height
import Mathlib.Order.SuccPred.ENat
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Order.Preorder.Finite

/-!
# Marked points in a partially ordered family

Each marked point has a finite flag of candidates with intermediate values.
Every other candidate comparable to the whole flag has large value.
This is the marking condition in Kleinbock's *An extension of quantitative
nondivergence and applications to Diophantine exponents*, §2.
-/

@[expose] public section

open Set

namespace Set

variable {J : Type*} [Preorder J] {S : Set J}
  {X R : Type*} [LinearOrder R] {F : J → X → R}
  {k : ℕ} {δ ρ : R} {t : X} {i : J}

/-- To bound the height of an arbitrary relation by a natural number,
it suffices to check finite chains. -/
theorem chainHeight_le_natCast_iff {α : Type*} {s : Set α} {r : α → α → Prop} :
    s.chainHeight r ≤ k ↔
      ∀ C : Finset α, (C : Set α) ⊆ s → IsChain r (C : Set α) → C.card ≤ k := by
  constructor
  · intro h C hs hc
    simpa using (encard_le_chainHeight_of_isChain s C hs hc).trans h
  intro h
  by_contra! hlt
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ s.chainHeight r := by
    rw [Nat.cast_succ, ENat.add_one_le_iff (ENat.natCast_lt_top k).ne]
    exact hlt
  obtain ⟨t, hs, ht, hc⟩ := exists_isChain_of_le_chainHeight (k + 1) hle
  have hf : t.Finite := encard_ne_top_iff.mp (ht.trans_ne (ENat.natCast_lt_top _).ne)
  obtain ⟨C, rfl⟩ := hf.exists_finset_coe
  rw [encard_coe_eq_coe_finsetCard, Nat.cast_inj] at ht
  have hb := h C hs hc
  omega

/-- A point is marked if some finite flag has intermediate values there
and every other element comparable to the whole flag has large value. -/
def IsMarked (S : Set J) (F : J → X → R) (δ ρ : R) (t : X) : Prop :=
  ∃ C : Finset J, (C : Set J) ⊆ S ∧ IsChain (· ≤ ·) (C : Set J) ∧
    (∀ i ∈ C, F i t ∈ Icc δ ρ) ∧
    ∀ j ∈ S, j ∉ C → (∀ i ∈ C, i ≤ j ∨ j ≤ i) → ρ ≤ F j t

/-- Candidates other than `i` comparable to `i`. -/
def comparableSet (S : Set J) (i : J) : Set J :=
  {j ∈ S | j ≠ i ∧ (i ≤ j ∨ j ≤ i)}

private theorem insert_comparable {C : Finset J} (hi : i ∈ S)
    (hs : (C : Set J) ⊆ comparableSet S i) (hc : IsChain (· ≤ ·) (C : Set J)) :
    i ∉ C ∧ insert i (C : Set J) ⊆ S ∧ IsChain (· ≤ ·) (insert i (C : Set J)) :=
  ⟨fun h ↦ (hs h).2.1 rfl, insert_subset hi fun _ h ↦ (hs h).1,
    hc.insert fun _ h _ ↦ (hs h).2.2⟩

/-- Removing one element and retaining only comparable elements lowers the height bound. -/
theorem chainHeight_comparableSet_le (h : S.chainHeight (· ≤ ·) ≤ ↑(k + 1 : ℕ)) (hi : i ∈ S) :
    (comparableSet S i).chainHeight (· ≤ ·) ≤ k := by
  classical
  rw [chainHeight_le_natCast_iff] at h ⊢
  intro C hs hc
  obtain ⟨hn, hsub, hchain⟩ := insert_comparable hi hs hc
  have hh := h (insert i C) (by rwa [Finset.coe_insert]) (by rwa [Finset.coe_insert])
  rwa [Finset.card_insert_of_notMem hn, Nat.add_le_add_iff_right] at hh

/-- Add one element to a flag obtained for its comparable candidates. -/
theorem IsMarked.insert_of_comparable (hi : i ∈ S) (ht : F i t ∈ Icc δ ρ)
    (h : IsMarked (comparableSet S i) F δ ρ t) : IsMarked S F δ ρ t := by
  classical
  obtain ⟨C, hs, hc, hC, hlarge⟩ := h
  obtain ⟨_, hsub, hchain⟩ := insert_comparable hi hs hc
  refine ⟨insert i C, by rwa [Finset.coe_insert], by rwa [Finset.coe_insert], ?_, ?_⟩
  · simpa only [Finset.forall_mem_insert] using And.intro ht hC
  intro j hj hn hcomp
  simp only [Finset.mem_insert, not_or] at hn
  simp only [Finset.forall_mem_insert] at hcomp
  exact hlarge j ⟨hj, hn.1, hcomp.1⟩ hn.2 hcomp.2

/-- If every candidate is large, the empty flag works. -/
theorem isMarked_empty (h : ∀ i ∈ S, ρ ≤ F i t) : IsMarked S F δ ρ t := by
  refine ⟨∅, by simp, by simp, by simp, ?_⟩
  exact fun i hi _ _ ↦ h i hi

/-- An unmarked point must have at least one small value. -/
theorem exists_lt_of_not_isMarked (hk : S.chainHeight (· ≤ ·) ≤ k)
    (h : ¬IsMarked S F δ ρ t) : ∃ i ∈ S, F i t < δ := by
  induction k generalizing S with
  | zero =>
    simp only [Nat.cast_zero, nonpos_iff_eq_zero, chainHeight_eq_zero_iff] at hk
    exact (h (isMarked_empty (by simp [hk]))).elim
  | succ k ih =>
    by_cases hlarge : ∀ i ∈ S, ρ ≤ F i t
    · exact (h (isMarked_empty hlarge)).elim
    push Not at hlarge
    obtain ⟨i, hi, hi'⟩ := hlarge
    by_cases hsmall : F i t < δ
    · exact ⟨i, hi, hsmall⟩
    obtain ⟨j, hj, hj'⟩ := ih (chainHeight_comparableSet_le hk hi)
      (fun hj ↦ h (hj.insert_of_comparable hi ⟨le_of_not_gt hsmall, hi'.le⟩))
    exact ⟨j, hj.1, hj'⟩

/-- An integer rank from `1` to `k` bounds the size of every flag if
strict inclusion strictly increases rank. -/
theorem chainHeight_le_of_rank {A : Type*} [PartialOrder A] {P : Set A}
    (r : A → ℕ) (h : StrictMonoOn r P) (hb : ∀ i ∈ P, r i ∈ Icc 1 k) :
    P.chainHeight (· ≤ ·) ≤ k := by
  apply chainHeight_le_natCast_iff.mpr
  intro C hs hc
  rw [← Finset.card_range k]
  refine Finset.card_le_card_of_injOn (fun i ↦ r i - 1) ?_ ?_
  · intro i hi
    have ⟨_, _⟩ := hb i (hs hi)
    change r i - 1 ∈ Finset.range k
    rw [Finset.mem_range]
    omega
  intro i hi j hj he
  have hri := (hb i (hs hi)).1
  have hrj := (hb j (hs hj)).1
  change r i - 1 = r j - 1 at he
  by_contra hne
  rcases hc.total hi hj with hle | hle
  · have := h (hs hi) (hs hj) (lt_of_le_of_ne hle hne)
    omega
  · have := h (hs hj) (hs hi) (lt_of_le_of_ne hle (Ne.symm hne))
    omega

/-- A marked point bounds the value of every candidate comparable to the flag.
An extension rule lets us apply this bound to an arbitrary candidate.
For each flag element that does not contain the candidate, the rule must
produce a small element between it and every common upper bound. -/
theorem IsMarked.le_of_extension (h : IsMarked S F δ ρ t) (hδ : δ ≤ ρ) {j : J} (hj : j ∈ S)
    (hext : F j t < δ → ∀ i ∈ S, F i t ∈ Icc δ ρ → ¬j ≤ i →
      ∃ u ∈ S, F u t < δ ∧ i ≤ u ∧ ∀ l ∈ S, i ≤ l → j ≤ l → u ≤ l) :
    δ ≤ F j t := by
  classical
  obtain ⟨C, hs, hc, hC, hlarge⟩ := h
  have hbound (u : J) (hu : u ∈ S) (hcomp : ∀ l ∈ C, l ≤ u ∨ u ≤ l) : δ ≤ F u t := by
    by_cases hm : u ∈ C
    · exact (hC u hm).1
    exact hδ.trans (hlarge u hu hm hcomp)
  by_cases hall : ∀ i ∈ C, j ≤ i
  · exact hbound j hj fun i hi ↦ Or.inr (hall i hi)
  push Not at hall
  obtain ⟨i, hi, hmax⟩ := Finset.exists_maximal (Finset.filter_nonempty_iff.mpr hall)
  obtain ⟨hi, hj'⟩ := Finset.mem_filter.mp hi
  by_contra! hsmall
  obtain ⟨u, hu, hsmall', hiu, hup⟩ := hext hsmall i (hs hi) (hC i hi) hj'
  apply hsmall'.not_ge (hbound u hu ?_)
  intro l hl
  rcases hc.total hl hi with hli | hil
  · exact Or.inl (hli.trans hiu)
  by_cases hjl : j ≤ l
  · exact Or.inr (hup l (hs hl) hil hjl)
  exact Or.inl ((hmax (Finset.mem_filter.mpr ⟨hl, hjl⟩) hil).trans hiu)

/-- A marked point excludes a small candidate if adjoining it to any
intermediate candidate that does not contain it would give a small join. -/
theorem IsMarked.not_lt_of_sup {A : Type*} [SemilatticeSup A] {P : Set A}
    {f : A → X → R} (h : IsMarked P f δ ρ t) (hδ : δ ≤ ρ) {j : A} (hj : j ∈ P)
    (hsmall : f j t < δ)
    (hext : ∀ i ∈ P, f i t ∈ Icc δ ρ → ¬j ≤ i → i ⊔ j ∈ P ∧ f (i ⊔ j) t < δ) :
    False := by
  apply hsmall.not_ge (h.le_of_extension hδ hj ?_)
  intro _ i hi hfi hji
  obtain ⟨hm, hs⟩ := hext i hi hfi hji
  exact ⟨i ⊔ j, hm, hs, le_sup_left, fun _ _ hi' hj' ↦ sup_le hi' hj'⟩

end Set
