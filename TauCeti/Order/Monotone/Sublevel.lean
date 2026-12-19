/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Interval.Set.Basic

/-!
# Sublevel sets on an interval
-/

public section
open Set
namespace TauCeti

section

/-- Every sublevel set of a monotone function on a nonempty closed interval is an
initial interval. Its supremum may be included even when the function has a jump. -/
theorem monotoneOn_sublevel_eq_Ico_or_Icc {α β : Type*} [ConditionallyCompleteLinearOrder α]
    [Preorder β] {a b : α} (hab : a ≤ b) {f : α → β} (hf : MonotoneOn f (Icc a b)) (t : β) :
    ∃ c ∈ Icc a b, (Icc a b ∩ {x | f x ≤ t} = Ico a c ∨
      Icc a b ∩ {x | f x ≤ t} = Icc a c) := by
  let S := Icc a b ∩ {x | f x ≤ t}
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨a, ⟨le_rfl, hab⟩, Or.inl (h.trans (by simp))⟩
  have upper : ∀ x ∈ S, x ≤ b := fun _ hx ↦ hx.1.2
  have bounded : BddAbove S := ⟨b, upper⟩
  have right : sSup S ≤ b := csSup_le h upper
  have left : a ≤ sSup S := h.choose_spec.1.1.trans (le_csSup bounded h.choose_spec)
  have below : Ico a (sSup S) ⊆ S := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup h hx.2
    have hI : x ∈ Icc a b := ⟨hx.1, hx.2.le.trans right⟩
    exact ⟨hI, (hf hI hy.1 hxy.le).trans hy.2⟩
  refine ⟨sSup S, ⟨left, right⟩, ?_⟩
  by_cases ha : sSup S ∈ S
  · refine Or.inr (Subset.antisymm (fun x hx ↦ ⟨hx.1.1, le_csSup bounded hx⟩) ?_)
    intro x hx
    rcases hx.2.lt_or_eq with hlt | rfl
    · exact below ⟨hx.1, hlt⟩
    exact ha
  · exact Or.inl (Subset.antisymm (fun x hx ↦ ⟨hx.1.1, lt_of_le_of_ne (le_csSup bounded hx)
      (fun he ↦ ha (he ▸ hx))⟩) below)

end
end TauCeti
