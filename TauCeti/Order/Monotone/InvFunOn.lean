/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Basic

/-!
# The inverse of a strictly monotone function on a set

A function strictly monotone on a set `s` of a linear order is injective there, so
`Function.invFunOn f s` inverts it on `s`; this inverse is strictly monotone on the image `f '' s`
(`StrictMonoOn.invFunOn`).

If every point of `[f a, f b]` is the value of `f` at a point of `[a, b]`, then
`invFunOn f (Icc a b)` maps the open interval `(f a, f b)` into `(a, b)`
(`Set.SurjOn.mapsTo_invFunOn_Ioo`). The function may take other values on `[a, b]` too.
-/

public section

open Function Set

/-- The inverse `invFunOn f s` of a function strictly monotone on `s` is strictly monotone on the
image `f '' s`. -/
theorem StrictMonoOn.invFunOn {α β : Type*} [LinearOrder α] [Preorder β] [Nonempty α]
    {f : α → β} {s : Set α} (hf : StrictMonoOn f s) : StrictMonoOn (invFunOn f s) (f '' s) := by
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ h
  rw [hf.injOn.leftInvOn_invFunOn hx₁, hf.injOn.leftInvOn_invFunOn hx₂]
  exact (hf.lt_iff_lt hx₁ hx₂).1 h

/-- If every point of `[f a, f b]` is the value of `f` at a point of `[a, b]`, then
`invFunOn f (Icc a b)` maps `(f a, f b)` into `(a, b)`: a value strictly between `f a` and `f b` is
not taken at an end. The function may take values outside `[f a, f b]` on `[a, b]`. -/
theorem Set.SurjOn.mapsTo_invFunOn_Ioo {α β : Type*} [PartialOrder α] [Preorder β] [Nonempty α]
    {f : α → β} {a b : α} (h : SurjOn f (Icc a b) (Icc (f a) (f b))) :
    MapsTo (invFunOn f (Icc a b)) (Ioo (f a) (f b)) (Ioo a b) := fun y hy ↦ by
  have hm := h.mapsTo_invFunOn (Ioo_subset_Icc_self hy)
  have hfy := h.rightInvOn_invFunOn (Ioo_subset_Icc_self hy)
  refine ⟨lt_of_le_of_ne hm.1 fun hab ↦ hy.1.ne ?_, lt_of_le_of_ne hm.2 fun hab ↦ hy.2.ne' ?_⟩
  · rwa [← hab] at hfy
  · rwa [hab] at hfy
