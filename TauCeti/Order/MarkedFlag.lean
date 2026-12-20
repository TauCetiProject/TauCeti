/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Height
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Preorder.Finite

/-!
# Marked points in a partially ordered family

Each marked point has a finite flag of candidates with intermediate values.
Every other candidate comparable to the whole flag has large value.
This is the marking condition in Kleinbock's *An extension of quantitative
nondivergence and applications to Diophantine exponents*, Trans. Amer. Math. Soc. 360 (2008), §2.
-/

public section

open Set

namespace TauCeti

variable {J : Type*} [Preorder J] {S : Set J}
  {X R : Type*} [LinearOrder R] {F : J → X → R}
  {k : ℕ} {δ ρ : R} {t : X} {i : J}

/-- A point is marked if some finite flag has intermediate values there
and every other element comparable to the whole flag has large value. -/
def IsMarked (S : Set J) (F : J → X → R) (δ ρ : R) (t : X) : Prop :=
  ∃ C : Finset J, (C : Set J) ⊆ S ∧ IsChain (· ≤ ·) (C : Set J) ∧
    (∀ i ∈ C, F i t ∈ Icc δ ρ) ∧
    ∀ j ∈ S, j ∉ C → (∀ i ∈ C, i ≤ j ∨ j ≤ i) → ρ ≤ F j t

theorem isMarked_iff : IsMarked S F δ ρ t ↔
  ∃ C : Finset J, (C : Set J) ⊆ S ∧ IsChain (· ≤ ·) (C : Set J) ∧
    (∀ i ∈ C, F i t ∈ Icc δ ρ) ∧
    ∀ j ∈ S, j ∉ C → (∀ i ∈ C, i ≤ j ∨ j ≤ i) → ρ ≤ F j t := Iff.rfl

/-- Candidates other than `i` comparable to `i`. -/
def comparableSet (S : Set J) (i : J) : Set J :=
  {j ∈ S | j ≠ i ∧ (i ≤ j ∨ j ≤ i)}

@[simp] theorem mem_comparableSet {j : J} :
    j ∈ comparableSet S i ↔ j ∈ S ∧ j ≠ i ∧ (i ≤ j ∨ j ≤ i) := Iff.rfl

/-- Every candidate comparable to `i` in `S` belongs to `S`. -/
theorem comparableSet_subset : comparableSet S i ⊆ S := fun _ h ↦ h.1

private theorem insert_comparable {C : Finset J} (hi : i ∈ S)
    (hs : (C : Set J) ⊆ comparableSet S i) (hc : IsChain (· ≤ ·) (C : Set J)) :
    i ∉ C ∧ insert i (C : Set J) ⊆ S ∧ IsChain (· ≤ ·) (insert i (C : Set J)) :=
  ⟨fun h ↦ (hs h).2.1 rfl, insert_subset hi (hs.trans comparableSet_subset),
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
theorem IsMarked.of_comparableSet (hi : i ∈ S) (ht : F i t ∈ Icc δ ρ)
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
theorem isMarked_of_forall_le (h : ∀ i ∈ S, ρ ≤ F i t) : IsMarked S F δ ρ t := by
  refine ⟨∅, by simp, by simp, by simp, ?_⟩
  exact fun i hi _ _ ↦ h i hi

/-- At height zero the family is empty, so every point is marked. -/
theorem isMarked_of_chainHeight_le_zero (hk : S.chainHeight (· ≤ ·) ≤ (0 : ℕ)) :
    IsMarked S F δ ρ t := by
  simp only [Nat.cast_zero, nonpos_iff_eq_zero, chainHeight_eq_zero_iff] at hk
  exact isMarked_of_forall_le (by simp [hk])

/-- If every chain in `S` has at most `k` elements, an unmarked point
must have at least one value below `δ`. -/
theorem exists_lt_of_not_isMarked (hk : S.chainHeight (· ≤ ·) ≤ k)
    (h : ¬IsMarked S F δ ρ t) : ∃ i ∈ S, F i t < δ := by
  induction k generalizing S with
  | zero => exact (h (isMarked_of_chainHeight_le_zero hk)).elim
  | succ k ih =>
    by_cases hlarge : ∀ i ∈ S, ρ ≤ F i t
    · exact (h (isMarked_of_forall_le hlarge)).elim
    push Not at hlarge
    obtain ⟨i, hi, hi'⟩ := hlarge
    by_cases hsmall : F i t < δ
    · exact ⟨i, hi, hsmall⟩
    obtain ⟨j, hj, hj'⟩ := ih (chainHeight_comparableSet_le hk hi)
      (fun hj ↦ h (hj.of_comparableSet hi ⟨le_of_not_gt hsmall, hi'.le⟩))
    exact ⟨j, comparableSet_subset hj, hj'⟩

/-- A marked point bounds the value of every candidate comparable to the flag.
An extension rule lets us apply this bound to an arbitrary candidate.
For each candidate with value in `[δ, ρ]` that does not lie above `j`,
the rule must give a small element above it and below every common upper bound. -/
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
theorem IsMarked.le_of_sup {A : Type*} [SemilatticeSup A] {P : Set A}
    {f : A → X → R} (h : IsMarked P f δ ρ t) (hδ : δ ≤ ρ) {j : A} (hj : j ∈ P)
    (hext : ∀ i ∈ P, f i t ∈ Icc δ ρ → ¬j ≤ i → i ⊔ j ∈ P ∧ f (i ⊔ j) t < δ) :
    δ ≤ f j t := by
  refine h.le_of_extension hδ hj ?_
  intro _ i hi hfi hji
  obtain ⟨hm, hs⟩ := hext i hi hfi hji
  exact ⟨i ⊔ j, hm, hs, le_sup_left, fun _ _ hi' hj' ↦ sup_le hi' hj'⟩

end TauCeti
