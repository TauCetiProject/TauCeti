/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.TaylorProduct.Graded

/-!
# The Taylor graded equivalence: reference values

The Taylor graded equivalence `P_{R,N} / P_{R,N+1} ≃ ∏_{m ∣ N} A_m(R)` reads off, in each order `m`
dividing `N`, the coefficient of `u ^ (N / m - 1)`, whose weight `m (N / m)` is `N`. A constant in
order one has weight one, a constant in order two has weight two, and the coefficient of `u` in
order two has weight four. Each lies in the filtration step of its weight and maps to itself in the
component of its order.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, (308)–(309), p. 61.
-/

public section

open Polynomial TauCeti TaylorProduct

namespace TauCeti.Examples

/-- The weight-one constant `7` in order one maps to `7`. -/
example : gradedEquiv ℤ 1 (Submodule.Quotient.mk
    ⟨fun m ↦ if m = 1 then PowerSeries.C 7 else 0, by simp⟩) ⟨1, one_dvd 1⟩ = 7 := by
  rw [gradedEquiv_mk, weightCoeff_apply]
  change PowerSeries.coeff 0 (PowerSeries.C (7 : AdjoinRoot (cyclotomic 1 ℤ))) = 7
  rw [PowerSeries.coeff_zero_C]

/-- The weight-two constant `-3` in order two maps to `-3`. -/
example : gradedEquiv ℤ 2 (Submodule.Quotient.mk ⟨fun m ↦ if m = 2 then PowerSeries.C (-3) else 0,
    mem_weightIdeal_iff_coeff_eq_zero.2 fun m k hk ↦ by
      have hm : m ≠ 2 := by
        rintro rfl
        simp at hk
        omega
      simp [hm]⟩) ⟨2, dvd_refl 2⟩ = -3 := by
  rw [gradedEquiv_mk, weightCoeff_apply]
  change PowerSeries.coeff 0 (PowerSeries.C (-3 : AdjoinRoot (cyclotomic 2 ℤ))) = -3
  rw [PowerSeries.coeff_zero_C]

/-- The weight-four coefficient `5` of `u` in order two maps to `5`. -/
example : gradedEquiv ℤ 4 (Submodule.Quotient.mk
    ⟨fun m ↦ if m = 2 then PowerSeries.monomial 1 5 else 0,
      mem_weightIdeal_iff_coeff_eq_zero.2 fun m k hk ↦ by
        rcases eq_or_ne m 2 with rfl | hm
        · obtain rfl : k = 0 := by simp at hk; omega
          change PowerSeries.coeff 0 (PowerSeries.monomial 1 (5 : AdjoinRoot (cyclotomic 2 ℤ))) = 0
          rw [PowerSeries.coeff_monomial, ite_eq_right zero_ne_one]
        · simp [hm]⟩) ⟨2, by norm_num⟩ = 5 := by
  rw [gradedEquiv_mk, weightCoeff_apply]
  change PowerSeries.coeff 1 (PowerSeries.monomial 1 (5 : AdjoinRoot (cyclotomic 2 ℤ))) = 5
  rw [PowerSeries.coeff_monomial_same]

end TauCeti.Examples
