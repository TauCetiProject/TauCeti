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
    ⟨Pi.single 1 (PowerSeries.monomial 0 7), single_monomial_mem_weightIdeal (by simp) _⟩)
      ⟨1, one_dvd 1⟩ = 7 := by
  rw [gradedEquiv_mk, weightCoeff_apply]
  -- Reduce the order `↑⟨1, _⟩` to `1`, so that `Pi.single_eq_same` applies.
  dsimp only
  rw [Pi.single_eq_same, PowerSeries.coeff_monomial, ite_eq_left]
  norm_num

/-- The weight-two constant `-3` in order two maps to `-3`. -/
example : gradedEquiv ℤ 2 (Submodule.Quotient.mk
    ⟨Pi.single 2 (PowerSeries.monomial 0 (-3)), single_monomial_mem_weightIdeal (by simp) _⟩)
      ⟨2, dvd_refl 2⟩ = -3 := by
  rw [gradedEquiv_mk, weightCoeff_apply]
  dsimp only
  rw [Pi.single_eq_same, PowerSeries.coeff_monomial, ite_eq_left]
  norm_num

/-- The weight-four coefficient `5` of `u` in order two maps to `5`. -/
example : gradedEquiv ℤ 4 (Submodule.Quotient.mk
    ⟨Pi.single 2 (PowerSeries.monomial 1 5), single_monomial_mem_weightIdeal (by simp) _⟩)
      ⟨2, by norm_num⟩ = 5 := by
  rw [gradedEquiv_mk, weightCoeff_apply]
  dsimp only
  rw [Pi.single_eq_same, PowerSeries.coeff_monomial, ite_eq_left]
  norm_num

end TauCeti.Examples
