/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Set

/-!
# The equivalence of subtypes given by a bijection between sets

A bijection `f` from `s` onto `t` gives the equivalence `Set.BijOn.equiv f h : s ≃ t` of the
subtypes. This file records that this equivalence acts as `f`.

## Main statements

* `Set.BijOn.equiv_apply`: `(h.equiv f x : β) = f x` for every `x : s`.
-/

public section

namespace Set.BijOn

variable {α β : Type*} {s : Set α} {t : Set β} {f : α → β}

/-- The equivalence `h.equiv f : s ≃ t` given by a bijection `f` from `s` onto `t` acts as `f`. -/
@[simp]
theorem equiv_apply (h : BijOn f s t) (x : s) : (h.equiv f x : β) = f x := by
  simp only [BijOn.equiv, Equiv.ofBijective_apply, MapsTo.val_restrict_apply]

end Set.BijOn
