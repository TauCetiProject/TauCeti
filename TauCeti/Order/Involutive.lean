/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.Sum.Basic
import Mathlib.Tactic.Order

/-!
# Involutions of a linear order

An involution `s` of a linearly ordered type has three kinds of points `x`, according to whether
`s x = x`, `x < s x` or `s x < x`, and it exchanges the last two kinds. So the type is the disjoint
union of the fixed points and of two copies of the points with `x < s x`, the second copy mapped
by `s`. This chooses one representative in each orbit with two elements.

## Main results

* `Function.Involutive.bijective_sumElim`: the resulting decomposition of the type.
-/

public section

/-- **An involution splits a linear order** into the fixed points, the elements `x` with `x < s x`,
and the images of the latter under `s`. -/
theorem Function.Involutive.bijective_sumElim {ι : Type*} [LinearOrder ι] {s : ι → ι}
    (hs : Function.Involutive s) :
    Function.Bijective (Sum.elim Subtype.val (Sum.elim Subtype.val fun x ↦ s x) :
      {x // s x = x} ⊕ {x // x < s x} ⊕ {x // x < s x} → ι) := by
  refine ⟨Subtype.val_injective.sumElim (Subtype.val_injective.sumElim
    (hs.injective.comp Subtype.val_injective) ?_) ?_, fun x ↦ ?_⟩
  · -- If `x = s y` with `x < s x` and `y < s y`, then `s x = y < s y = x`.
    rintro ⟨x, hx⟩ ⟨y, hy⟩ rfl
    rw [hs] at hx
    exact lt_asymm hx hy
  · -- A fixed point is neither a point `y` with `y < s y` nor the image `s y` of one.
    rintro ⟨x, hx⟩ (⟨y, hy⟩ | ⟨y, hy⟩) rfl
    · exact hy.ne' hx
    · exact hy.ne (hs.injective hx).symm
  · obtain hx | hx | hx := lt_trichotomy (s x) x
    · exact ⟨.inr (.inr ⟨s x, by rwa [hs]⟩), hs x⟩
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨.inr (.inl ⟨x, hx⟩), rfl⟩
