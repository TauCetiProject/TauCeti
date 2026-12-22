/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Set.Image

/-!
# Collapsing disjoint closed intervals in a linear order

Represent each interval by its right endpoint, leaving the points outside the family fixed.
The resulting monotone map models the ordered quotient inside the original order. Its range
need not be an interval. The fibre description below also applies after reparametrising the range.
-/

public section

open Set Function

namespace TauCeti

variable {α ι : Type*} [LinearOrder α] {a b : ι → α}

/-- Pairwise disjoint closed intervals can be collapsed by a monotone self-map that identifies
no other distinct points. Empty and singleton intervals are harmless. -/
theorem exists_monotone_eq_iff_mem_Icc
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i))) :
    ∃ p : α → α, Monotone p ∧ ∀ s t, s < t → (p s = p t ↔ ∃ i, a i ≤ s ∧ t ≤ b i) := by
  have rep (x : α) : ∃ y, x ≤ y ∧ (x = y ∨ ∃ i, a i ≤ x ∧ y = b i) ∧
      ∀ i, x ∈ Icc (a i) (b i) → y = b i := by
    by_cases h : ∃ i, x ∈ Icc (a i) (b i)
    · obtain ⟨i, hi⟩ := h
      refine ⟨b i, hi.2, .inr ⟨i, hi.1, rfl⟩, fun j hj ↦ ?_⟩
      exact congrArg b (hd.eq (not_disjoint_iff.mpr ⟨x, hi, hj⟩))
    · exact ⟨x, le_rfl, .inl rfl, fun i hi ↦ (h ⟨i, hi⟩).elim⟩
  choose p hp hrep hmem using rep
  refine ⟨p, ?_, ?_⟩
  · intro s t hst
    rcases hrep s with h | ⟨i, hi, he⟩
    · exact h.ge.trans (hst.trans (hp t))
    by_cases ht : t ≤ b i
    · exact (he.trans (hmem t i ⟨hi.trans hst, ht⟩).symm).le
    · exact he.le.trans ((lt_of_not_ge ht).le.trans (hp t))
  · intro s t hst
    constructor
    · intro he
      have hlt := hst.trans_le ((hp t).trans he.ge)
      obtain ⟨i, hi, hi'⟩ := (hrep s).resolve_left hlt.ne
      exact ⟨i, hi, (hp t).trans (he.ge.trans hi'.le)⟩
    · rintro ⟨i, hi, hi'⟩
      exact (hmem s i ⟨hi, hst.le.trans hi'⟩).trans (hmem t i ⟨hi.trans hst.le, hi'⟩).symm

/-- Each nonempty fibre of a map collapsing exactly the given disjoint intervals is a singleton
or a whole interval of the family. -/
theorem preimage_singleton_eq_singleton_or_Icc {β : Type*} {q : α → β}
    (hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i)))
    (hq : ∀ s t, s < t → (q s = q t ↔ ∃ i, a i ≤ s ∧ t ≤ b i)) (x : α) :
    q ⁻¹' {q x} = {x} ∨ ∃ i, q ⁻¹' {q x} = Icc (a i) (b i) := by
  have same {s t : α} (hst : s < t) :
      q s = q t ↔ ∃ i, s ∈ Icc (a i) (b i) ∧ t ∈ Icc (a i) (b i) := by
    rw [hq s t hst]
    exact exists_congr fun i ↦
      ⟨fun h ↦ ⟨⟨h.1, hst.le.trans h.2⟩, h.1.trans hst.le, h.2⟩, fun h ↦ ⟨h.1.1, h.2.2⟩⟩
  have fibre (y : α) : q y = q x ↔ y = x ∨ ∃ i, x ∈ Icc (a i) (b i) ∧ y ∈ Icc (a i) (b i) := by
    rcases lt_trichotomy x y with h | rfl | h
    · rw [or_iff_right h.ne', eq_comm, same h]
    · simp
    · rw [or_iff_right h.ne, same h]
      exact exists_congr fun _ ↦ and_comm
  by_cases hx : ∃ i, x ∈ Icc (a i) (b i)
  · obtain ⟨i, hi⟩ := hx
    right
    refine ⟨i, Set.ext fun y ↦ (fibre y).trans ⟨?_, fun hy ↦ .inr ⟨i, hi, hy⟩⟩⟩
    rintro (rfl | ⟨j, hj, hy⟩)
    · exact hi
    · have : j = i := hd.eq (not_disjoint_iff.mpr ⟨x, hj, hi⟩)
      exact this ▸ hy
  · left
    exact Set.ext fun y ↦ (fibre y).trans (or_iff_left fun ⟨i, hi, _⟩ ↦ hx ⟨i, hi⟩)

end TauCeti
