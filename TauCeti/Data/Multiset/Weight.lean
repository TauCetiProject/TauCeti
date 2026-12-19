/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Data.Sym.Basic

/-!
# Multisets of total weight two

When every entry has positive weight, a multiset of total weight two consists of either a pair
of weight-one entries or a single weight-two entry.
-/

public section

namespace Multiset

variable {α : Type*} (w : α → ℕ)

private theorem weight_two_cases (s : Multiset α) (hpos : ∀ a, 0 < w a)
    (hs : (s.map w).sum = 2) :
    (∃ a b, s = {a, b} ∧ w a = 1 ∧ w b = 1) ∨ (∃ a, s = {a} ∧ w a = 2) := by
  rcases s.empty_or_exists_mem with rfl | ⟨a, ha⟩
  · simp at hs
  obtain ⟨t, rfl⟩ := exists_cons_of_mem ha
  rcases t.empty_or_exists_mem with rfl | ⟨b, hb⟩
  · exact Or.inr ⟨a, rfl, by simpa using hs⟩
  obtain ⟨u, rfl⟩ := exists_cons_of_mem hb
  have hu : u = 0 := by
    rcases u.empty_or_exists_mem with hu | ⟨c, hc⟩
    · exact hu
    obtain ⟨v, rfl⟩ := exists_cons_of_mem hc
    simp only [map_cons, sum_cons] at hs
    have := hpos a
    have := hpos b
    have := hpos c
    omega
  subst u
  simp only [map_cons, map_zero, sum_cons, sum_zero, add_zero] at hs
  have := hpos a
  have := hpos b
  exact Or.inl ⟨a, b, rfl, by omega, by omega⟩

private def pairWeightTwo (s : Sym {a // w a = 1} 2) :
    {t : Multiset α // (t.map w).sum = 2} :=
  ⟨(s : Multiset {a // w a = 1}).map Subtype.val, by
    have h : w ∘ (Subtype.val : {a // w a = 1} → α) = (fun _ ↦ 1) :=
      funext Subtype.property
    rw [map_map, h, map_const', sum_replicate, Sym.card_coe]
    simp⟩

private def singletonWeightTwo (a : {a // w a = 2}) :
    {t : Multiset α // (t.map w).sum = 2} :=
  ⟨{a.val}, by simp [a.property]⟩

private theorem pairWeightTwo_ne_singletonWeightTwo (s : Sym {a // w a = 1} 2)
    (a : {a // w a = 2}) : pairWeightTwo w s ≠ singletonWeightTwo w a := by
  intro h
  have hcard := congrArg (fun t : {t : Multiset α // (t.map w).sum = 2} ↦ t.val.card) h
  simp [pairWeightTwo, singletonWeightTwo, Sym.card_coe] at hcard

/-- A multiset of weight two is uniquely a pair of weight-one entries or a singleton of weight
two when all weights are positive. The pair retains multiplicities. -/
noncomputable def weightTwoEquiv (hpos : ∀ a, 0 < w a) :
    Sym {a // w a = 1} 2 ⊕ {a // w a = 2} ≃ {t : Multiset α // (t.map w).sum = 2} :=
  Equiv.ofBijective (Sum.elim (pairWeightTwo w) (singletonWeightTwo w)) ⟨by
    intro x y hxy
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        congr 1
        exact Sym.coe_injective <| map_injective Subtype.val_injective
          (congrArg Subtype.val hxy)
      | inr y => exact (pairWeightTwo_ne_singletonWeightTwo w x y hxy).elim
    | inr x =>
      cases y with
      | inl y => exact ((pairWeightTwo_ne_singletonWeightTwo w y x).symm hxy).elim
      | inr y =>
        congr 1
        apply Subtype.ext
        simpa [singletonWeightTwo] using congrArg Subtype.val hxy, by
    rintro ⟨s, hs⟩
    rcases weight_two_cases w s hpos hs with ⟨a, b, rfl, ha, hb⟩ | ⟨a, rfl, ha⟩
    · let pair : Sym {a // w a = 1} 2 := ⟨{⟨a, ha⟩, ⟨b, hb⟩}, by simp⟩
      refine ⟨Sum.inl pair, Subtype.ext ?_⟩
      rw [Sum.elim_inl]
      simp [pairWeightTwo, pair]
    · exact ⟨Sum.inr ⟨a, ha⟩, Subtype.ext rfl⟩⟩

/-- The pair branch has the two entries of the unordered pair, with multiplicity. -/
@[simp]
theorem weightTwoEquiv_inl_coe (hpos : ∀ a, 0 < w a) (s : Sym {a // w a = 1} 2) :
    (weightTwoEquiv w hpos (.inl s)).val = s.val.map Subtype.val := by
  unfold weightTwoEquiv pairWeightTwo
  rfl

/-- The weight-two branch has its single entry. -/
@[simp]
theorem weightTwoEquiv_inr_coe (hpos : ∀ a, 0 < w a) (a : {a // w a = 2}) :
    (weightTwoEquiv w hpos (.inr a)).val = {a.val} := by
  unfold weightTwoEquiv singletonWeightTwo
  rfl

end Multiset
