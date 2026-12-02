/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.Grade

import Mathlib.Data.Finset.Max

/-!
# Greatest and least elements of finite chains

A chain need not have a greatest element, and a finite set need not have one either, but a finite
chain always does: comparability upgrades a maximal element to a greatest one. Dually, a minimal
element of a finite chain is least.

The order is an arbitrary reflexive transitive `≤` rather than a `Preorder`, matching the level of
`Set.Finite.exists_maximal` and `Set.Finite.exists_minimal`, so these results also apply to a
relation carrying no `Preorder` instance. Every preorder supplies both instances.

## Main results

* `IsChain.exists_isGreatest`: a nonempty finite chain has a greatest element.
* `IsChain.exists_isLeast`: a nonempty finite chain has a least element.
* `IsChain.decidableFinset`: being a chain for a decidable relation is decidable on finite sets.
* `IsChain.injOn_of_strictMonoOn`: a strictly monotone function is injective on a chain.
* `Finset.exists_mem_grade_eq_of_covBy`: along a saturated finite set in an `ℕ`-graded order, the
  grade takes every value between the grades of two comparable elements.
* `Finset.exists_max_image_of_forall_comparable`: a nonempty finite set on which a function to a
  reflexive transitive order takes pairwise comparable values has a point where the value is
  greatest.
-/

public section

namespace IsChain

/-- Whether a finite set is a chain for a decidable relation is decidable. -/
instance decidableFinset {α : Type*} [DecidableEq α] {r : α → α → Prop} [DecidableRel r]
    {s : Finset α} : Decidable (IsChain r (s : Set α)) :=
  decidable_of_iff' (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r x y ∨ r y x) Iff.rfl

variable {α : Type*} [LE α] [IsTrans α (· ≤ ·)] [Std.Refl (· ≤ · : α → α → Prop)] {s : Set α}

/-- A nonempty finite chain has a greatest element. -/
theorem exists_isGreatest (hchain : IsChain (· ≤ ·) s) (hfin : s.Finite) (hne : s.Nonempty) :
    ∃ a, IsGreatest s a := by
  obtain ⟨a, hmax⟩ := hfin.exists_maximal hne
  exact ⟨a, hmax.prop, fun b hb => (hchain.total hb hmax.prop).elim id (hmax.le_of_ge hb)⟩

/-- A nonempty finite chain has a least element. -/
theorem exists_isLeast (hchain : IsChain (· ≤ ·) s) (hfin : s.Finite) (hne : s.Nonempty) :
    ∃ a, IsLeast s a := by
  obtain ⟨a, hmin⟩ := hfin.exists_minimal hne
  exact ⟨a, hmin.prop, fun b hb => (hchain.total hmin.prop hb).elim id (hmin.le_of_le hb)⟩

end IsChain

/-- A function that is strictly monotone on a chain is injective on it. -/
theorem IsChain.injOn_of_strictMonoOn {α β : Type*} [PartialOrder α] [Preorder β] {s : Set α}
    {f : α → β} (hs : IsChain (· ≤ ·) s) (hf : StrictMonoOn f s) : s.InjOn f := by
  intro x hx y hy hxy
  rcases hs.total hx hy with h | h
  · exact h.eq_of_not_lt fun h' ↦ (hf hx hy h').ne hxy
  · exact (h.eq_of_not_lt fun h' ↦ (hf hy hx h').ne hxy.symm).symm

namespace Finset

/-- On a nonempty finite set on which the values of `C` are pairwise comparable, some point has the
greatest value. -/
theorem exists_max_image_of_forall_comparable {α γ : Type*} [LE γ] [IsTrans γ (· ≤ ·)]
    [Std.Refl (· ≤ · : γ → γ → Prop)] (B : Finset α) (C : α → γ)
    (hC : ∀ a ∈ B, ∀ b ∈ B, C a ≤ C b ∨ C b ≤ C a) (hB : B.Nonempty) :
    ∃ t ∈ B, ∀ a ∈ B, C a ≤ C t := by
  have hchain : IsChain (· ≤ ·) (C '' (B : Set α)) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ -
    exact hC a ha b hb
  obtain ⟨_, ⟨t, ht, rfl⟩, hgreat⟩ :=
    hchain.exists_isGreatest (B.finite_toSet.image C) ((coe_nonempty.mpr hB).image C)
  exact ⟨t, ht, fun a ha => hgreat ⟨a, ha, rfl⟩⟩

/-- Let `c` be a finite set in an `ℕ`-graded order that is saturated: two of its elements with no
element of `c` strictly between them are related by `⋖`. Then the grade takes every value between
the grades of two comparable elements of `c`, since it goes up by exactly one at each step. -/
theorem exists_mem_grade_eq_of_covBy {α : Type*} [PartialOrder α] [GradeOrder ℕ α]
    {c : Finset α} (hc : ∀ x ∈ c, ∀ y ∈ c, x < y → (∀ z ∈ c, x < z → ¬z < y) → x ⋖ y)
    {x y : α} {k : ℕ} (hx : x ∈ c) (hy : y ∈ c) (hxy : x ≤ y) (hxk : grade ℕ x ≤ k)
    (hky : k ≤ grade ℕ y) : ∃ z ∈ c, grade ℕ z = k := by
  classical
  -- `a` is the highest element of `c` below `y` with grade at most `k`.
  obtain ⟨a, ha, hamax⟩ := exists_max_image {z ∈ c | z ≤ y ∧ grade ℕ z ≤ k} (grade ℕ)
    ⟨x, mem_filter.2 ⟨hx, hxy, hxk⟩⟩
  obtain ⟨hac, hay, hak⟩ := mem_filter.1 ha
  refine ⟨a, hac, hak.antisymm (not_lt.1 fun hak' ↦ ?_)⟩
  have hay' : a < y := hay.lt_of_ne fun h ↦ hak'.not_ge (h ▸ hky)
  -- `b` is the next element of `c` after `a`, so `a ⋖ b` and `b` has grade at most `k`.
  obtain ⟨b, hb, hbmin⟩ := exists_min_image {z ∈ c | a < z ∧ z ≤ y} (grade ℕ)
    ⟨y, mem_filter.2 ⟨hy, hay', le_rfl⟩⟩
  obtain ⟨hbc, hab, hby⟩ := mem_filter.1 hb
  have hcov : a ⋖ b := hc a hac b hbc hab fun z hz haz hzb ↦
    (grade_strictMono hzb).not_ge (hbmin z (mem_filter.2 ⟨hz, haz, hzb.le.trans hby⟩))
  have hgrade : grade ℕ a + 1 = grade ℕ b := Nat.covBy_iff_add_one_eq.1 (hcov.grade ℕ)
  have := hamax b (mem_filter.2 ⟨hbc, hby, by omega⟩)
  omega

end Finset
