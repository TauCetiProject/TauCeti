/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Image
public import Mathlib.Data.Sum.Basic

/-!
# Gluing a set into a disjoint sum

Given a map from a subset of a type into another type, the glue map sends the elements of the
subset to their images and sends the elements outside the subset to a second summand.

## Main definitions

* `Set.glue`: the glue map, with the elements outside the subset sent along a further map.

## Main results

* `Set.glue_injective`: the glue map is injective when both component maps are injective.
* `Set.range_inl_inter_range_glue`: the left summand meets the image of the glue map exactly in
  the image of the glued subset.
-/

public section

namespace Set

variable {α β γ : Type*} (s : Set α) (f : s → β) (k : ↥sᶜ → γ)

open Classical in
/-- The map sending elements of `s` to the left summand through `f`, and elements outside `s` to
the right summand through `k`. With `k` the identity, the elements outside `s` are retained. -/
noncomputable def glue (x : α) : β ⊕ γ :=
  if h : x ∈ s then Sum.inl (f ⟨x, h⟩) else Sum.inr (k ⟨x, h⟩)

/-- On the glued subset, the glue map applies the given map. -/
theorem glue_of_mem {x : α} (h : x ∈ s) : s.glue f k x = Sum.inl (f ⟨x, h⟩) :=
  dite_eq_left h

/-- Outside the glued subset, the glue map sends the element to the right summand. -/
theorem glue_of_notMem {x : α} (h : x ∉ s) : s.glue f k x = Sum.inr (k ⟨x, h⟩) :=
  dite_eq_right h

/-- The glue map is injective if both of its component maps are injective. -/
theorem glue_injective (hf : Function.Injective f) (hk : Function.Injective k) :
    Function.Injective (s.glue f k) := by
  intro x y h
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
  · rw [s.glue_of_mem f k hx, s.glue_of_mem f k hy] at h
    exact congrArg Subtype.val (hf (Sum.inl_injective h))
  · rw [s.glue_of_mem f k hx, s.glue_of_notMem f k hy] at h
    cases h
  · rw [s.glue_of_notMem f k hx, s.glue_of_mem f k hy] at h
    cases h
  · rw [s.glue_of_notMem f k hx, s.glue_of_notMem f k hy] at h
    exact congrArg Subtype.val (hk (Sum.inr_injective h))

/-- The left summand and the image of the glue map meet exactly in the image of the glued
subset. -/
theorem range_inl_inter_range_glue :
    range (Sum.inl : β → β ⊕ γ) ∩ range (s.glue f k) =
      range (fun x : s => (Sum.inl (f x) : β ⊕ γ)) := by
  ext z
  constructor
  · rintro ⟨⟨b, rfl⟩, ⟨x, hx⟩⟩
    by_cases h : x ∈ s
    · rw [s.glue_of_mem f k h] at hx
      exact ⟨⟨x, h⟩, hx⟩
    · rw [s.glue_of_notMem f k h] at hx
      cases hx
  · rintro ⟨x, rfl⟩
    exact ⟨⟨f x, rfl⟩, ⟨x, s.glue_of_mem f k x.property⟩⟩

end Set
