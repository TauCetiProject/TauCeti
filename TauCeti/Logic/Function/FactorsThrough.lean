/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Operations

/-!
# Descent to a range

A function constant on the fibres of a map has a unique factor on its range. This
includes an empty domain and an empty target, without a choice of default value off
the range.
-/

public section

open Set

namespace Function

/-- Factoring through the range is equivalent to constancy on the fibres. -/
theorem existsUnique_rangeFactorization_iff_factorsThrough {α β γ : Type*}
    (f : α → β) (g : α → γ) :
    (∃! H : range f → γ, ∀ x, H (rangeFactorization f x) = g x) ↔ g.FactorsThrough f := by
  constructor
  · rintro ⟨H, hH, -⟩ x y h
    rw [← hH x, ← hH y, (rangeFactorization_eq_rangeFactorization_iff x y).mpr h]
  · intro h
    let H := g ∘ rangeSplitting f
    have hH (x) : H (rangeFactorization f x) = g x := h (apply_rangeSplitting _ _)
    refine ⟨H, hH, fun K hK ↦ ?_⟩
    funext z
    obtain ⟨x, rfl⟩ := rangeFactorization_surjective z
    exact (hK x).trans (hH x).symm

end Function
