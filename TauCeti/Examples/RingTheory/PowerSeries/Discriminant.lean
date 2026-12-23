/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Discriminant
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# The discriminant criterion on `Y ^ 2 - (1 + t)` and `Y ^ 2 - t`

Two quadratics over `K⟦t⟧` test the criterion that a polynomial whose leading coefficient and
discriminant have nonzero constant terms, and whose reduction modulo `t` splits, has all its roots
in `K⟦t⟧`.

* In characteristic other than `2`, `Y ^ 2 - (1 + t)` has discriminant `4 (1 + t)` and reduction
  `(Y - 1) (Y + 1)`, so it splits over `K⟦t⟧`: `1 + t` has a power-series square root.
* `Y ^ 2 - t` is monic with split reduction `Y ^ 2`, but its discriminant `4 t` vanishes at `t = 0`,
  and it does not split over `K⟦t⟧`. So the hypothesis on the discriminant cannot be dropped.
-/

public section

open Polynomial
open scoped PowerSeries

namespace TauCeti.PowerSeriesDiscriminantExample

variable {K : Type*} [Field K]

/-- In characteristic other than `2`, the polynomial `Y ^ 2 - (1 + t)` splits over `K⟦t⟧`. -/
theorem splits_X_sq_sub_C_one_add_X (h2 : (2 : K) ≠ 0) :
    (X ^ 2 - C (1 + PowerSeries.X) : K⟦X⟧[X]).Splits := by
  have hred : (X ^ 2 - C (1 + PowerSeries.X) : K⟦X⟧[X]).map PowerSeries.constantCoeff =
      (X - C 1) * (X + C 1) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_add, map_one,
      PowerSeries.constantCoeff_X, add_zero, C_1]
    ring
  refine Splits.of_constantCoeff_discr_ne_zero (hred ▸ (Splits.X_sub_C 1).mul (.X_add_C 1)) ?_ ?_
  · rw [(monic_X_pow_sub_C _ two_ne_zero).leadingCoeff, map_one]
    exact one_ne_zero
  · have h4 : PowerSeries.constantCoeff (2 : K⟦X⟧) ≠ 0 := by rwa [map_ofNat]
    rw [discr_X_pow_sub_C]
    simpa using h4

/-- The discriminant `4 t` of `Y ^ 2 - t` has constant term zero. -/
theorem constantCoeff_discr_X_sq_sub_C_X :
    PowerSeries.constantCoeff (X ^ 2 - C PowerSeries.X : K⟦X⟧[X]).discr = 0 := by
  simp [discr_X_pow_sub_C]

/-- The polynomial `Y ^ 2 - t` does not split over `K⟦t⟧`, although it is monic and its reduction
`Y ^ 2` modulo `t` splits: a square root of `t` would have order `1 / 2`. -/
theorem not_splits_X_sq_sub_C_X : ¬ (X ^ 2 - C PowerSeries.X : K⟦X⟧[X]).Splits := by
  intro h
  obtain ⟨s, hs⟩ := h.exists_eval_eq_zero (by rw [degree_X_pow_sub_C two_pos]; decide)
  rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hs
  exact PowerSeries.prime_X.irreducible.not_isSquare ⟨s, by rw [← hs, sq]⟩

end TauCeti.PowerSeriesDiscriminantExample
