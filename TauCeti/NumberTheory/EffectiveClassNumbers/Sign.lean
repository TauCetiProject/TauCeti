/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Discriminant sign of quadratic number fields

`NumberField.isTotallyComplex_iff_discr_lt_zero_of_finrank_eq_two` combines the discriminant-sign
criteria from `TauCeti.NumberTheory.NumberField.InfinitePlace.Basic`.
-/

public section

namespace NumberField

/-- A number field of degree `2` is totally complex exactly when its discriminant is negative. -/
theorem isTotallyComplex_iff_discr_lt_zero_of_finrank_eq_two {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) : IsTotallyComplex K ↔ discr K < 0 := by
  have hneg (h : IsTotallyComplex K) : discr K < 0 :=
    @IsTotallyComplex.discr_lt_zero K _ _ h hK
  exact ⟨hneg, fun hd ↦ IsTotallyComplex.of_discr_lt_zero hd hK⟩

end NumberField
