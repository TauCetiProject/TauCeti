/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Order.Filter.Map

/-!
# Basic facts about filters

A filter is closed under binary intersections, so its members, ordered by inclusion, are
codirected.  Together with Mathlib's `Filter.inhabitedMem`, this lets the members of a filter
index a colimit, for instance the neighbourhoods `{U // U ∈ 𝓝ˢ A}ᵒᵈ` of a set ordered by reverse
inclusion.

## Main results

* `Filter.isCodirectedOrder_mem`: the members of a filter are codirected under inclusion.
* `Filter.le_of_eventually_le_and_le`: bounds `a ≤ f x ≤ b` holding eventually along a nontrivial
  filter force `a ≤ b`.
* `Filter.EventuallyLE.natCast_sub`: when one natural-valued function is eventually bounded by
  another along a filter, casting their subtraction agrees eventually with subtracting their casts.
* `Filter.Eventually.monotone_apply_le`: if a family `f · x` is eventually monotone along a
  filter, then `f s x ≤ f t x` holds eventually for any `s ≤ t`.
* `Filter.eventually_mem_map_val`: along the image of a filter on a subtype `s`, points eventually
  lie in `s`.
* `Equiv.symm_comp_eventuallyEq_iff`: the eventual form of `Equiv.symm_comp_eq`, which moves an
  equivalence to the other side of an eventual equality.
-/

public section

namespace Filter

variable {α : Type*}

/-- The members of a filter are codirected under inclusion: the intersection of two members is a
member contained in both. -/
instance isCodirectedOrder_mem (f : Filter α) : IsCodirectedOrder {s : Set α // s ∈ f} :=
  ⟨fun s t ↦ ⟨⟨_, inter_mem s.property t.property⟩, Set.inter_subset_left, Set.inter_subset_right⟩⟩

/-- Bounds `a ≤ f x ≤ b` holding eventually along a nontrivial filter force `a ≤ b`. -/
theorem le_of_eventually_le_and_le {β : Type*} [Preorder β] {l : Filter α} [l.NeBot]
    {f : α → β} {a b : β} (h : ∀ᶠ x in l, a ≤ f x ∧ f x ≤ b) : a ≤ b :=
  let ⟨_, hx⟩ := h.exists
  hx.1.trans hx.2

/-- If a family `f · x` is eventually monotone along a filter `l`, then for every ordered pair
`s ≤ t`, `f s x ≤ f t x` holds eventually along `l`. -/
theorem Eventually.monotone_apply_le {β γ : Type*} [Preorder β] [Preorder γ]
    {l : Filter α} {f : β → α → γ} (h : ∀ᶠ x in l, Monotone (f · x))
    (s t : β) (hst : s ≤ t) :
    ∀ᶠ x in l, f s x ≤ f t x :=
  h.mono fun _ hx ↦ hx hst

/-- Along the image in `α` of a filter on the subtype `s`, points eventually lie in `s`. -/
theorem eventually_mem_map_val {s : Set α} (l : Filter s) : ∀ᶠ x in map ((↑) : s → α) l, x ∈ s :=
  eventually_map.2 (Eventually.of_forall Subtype.property)

namespace EventuallyLE

/-- When one natural-valued function is eventually bounded by another along a filter, casting
their subtraction to an `AddGroupWithOne` agrees eventually with subtracting their casts. -/
theorem natCast_sub {R : Type*} [AddGroupWithOne R] {l : Filter α}
    {f g : α → ℕ} (h : f ≤ᶠ[l] g) :
    (fun x ↦ ((g x - f x : ℕ) : R)) =ᶠ[l] fun x ↦ (g x : R) - (f x : R) :=
  h.mono fun _ hx ↦ Nat.cast_sub hx

end EventuallyLE

end Filter

namespace Equiv

variable {α β γ : Type*}

/-- The eventual form of `Equiv.symm_comp_eq`: `e.symm ∘ g` agrees with `f` along a filter exactly
when `g` agrees with `e ∘ f` there. -/
theorem symm_comp_eventuallyEq_iff (e : β ≃ γ) {l : Filter α} {f : α → β} {g : α → γ} :
    e.symm ∘ g =ᶠ[l] f ↔ g =ᶠ[l] e ∘ f :=
  Filter.eventually_congr <| .of_forall fun _ ↦ e.symm_apply_eq

end Equiv
