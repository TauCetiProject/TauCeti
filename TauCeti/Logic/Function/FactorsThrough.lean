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
theorem existsUnique_comp_rangeFactorization_eq_iff_factorsThrough {α γ : Sort*} {β : Type*}
    (f : α → β) (g : α → γ) :
    (∃! H : range f → γ, H ∘ rangeFactorization f = g) ↔ g.FactorsThrough f := by
  constructor
  · rintro ⟨H, rfl, -⟩ x y h
    exact congrArg H ((rangeFactorization_eq_rangeFactorization_iff x y).mpr h)
  · intro h
    let s : range f → α := surjInv rangeFactorization_surjective
    have hs (z : range f) : rangeFactorization f (s z) = z :=
      surjInv_eq rangeFactorization_surjective z
    refine ⟨g ∘ s, ?_, fun K hK ↦ ?_⟩
    · funext x
      exact h ((rangeFactorization_eq_rangeFactorization_iff _ x).mp (hs _))
    · funext z
      simpa only [comp_apply, hs] using congrFun hK (s z)

end Function
