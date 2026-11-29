/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.LSeries.Term

/-!
# Specializations of ideal convolution with `1`

Using `TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates` together with the general
convolution results of `Convolution/Analytic.lean`, this file records the norm-regrouped
consequences of convolving with `1`:

* `TauCeti.LSeries_normCoeff_convolution_one_eq_dedekindZeta_mul`: on `Re s > 1`, when
  `LSeriesSummable (normCoeff K f) s`, `L(1 * f, s) = ζ_K(s) L(f, s)`;
* `TauCeti.LSeriesSummable_normCoeff_convolution_one_of_bounded` and
  `TauCeti.abscissaOfAbsConv_normCoeff_convolution_one_le_one_of_bounded`: uniform boundedness on
  nonzero ideals bounds the abscissa of `1 * f` by `1`;
* `TauCeti.abscissaOfAbsConv_normCoeff_convolution_one_one`: the ideal divisor series `1 * 1` has
  exact abscissa of absolute convergence `1`.

## References

* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Chapter II.1.
-/

public section

namespace TauCeti

open scoped nonZeroDivisors NumberField ComplexOrder

variable {K : Type*} [Field K] [NumberField K]

/-- **Product identity on `Re s > 1`.** Whenever the regrouped `L`-series of `f` converges
absolutely at `s` with `1 < Re s`, the regrouped `L`-series of `1 * f` is `ζ_K(s) L(f, s)`. -/
theorem LSeries_normCoeff_convolution_one_eq_dedekindZeta_mul {f : IdealArithmeticFunction K}
    {s : ℂ} (hs : 1 < s.re) (hf : LSeriesSummable (normCoeff K f) s) :
    LSeries (normCoeff K (IdealArithmeticFunction.convolution 1 f)) s =
      NumberField.dedekindZeta K s * LSeries (normCoeff K f) s := by
  rw [LSeries_normCoeff_convolution ((LSeriesSummable_normCoeff_one_iff K).mpr hs) hf,
    dedekindZeta_eq_LSeries_normCoeff_one]

/-- The Dirichlet series of `1 * f` converges absolutely on `Re s > 1` whenever `f` is uniformly
bounded on nonzero ideals. -/
theorem LSeriesSummable_normCoeff_convolution_one_of_bounded {f : IdealArithmeticFunction K} {C : ℝ}
    (hf : ∀ I : (Ideal (𝓞 K))⁰, ‖f I‖ ≤ C) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (normCoeff K (IdealArithmeticFunction.convolution 1 f)) s :=
  LSeriesSummable_normCoeff_convolution ((LSeriesSummable_normCoeff_one_iff K).mpr hs)
    (LSeriesSummable_normCoeff K (summable_idealTerm_of_bounded_of_one_lt_re hf hs))

/-- The abscissa of absolute convergence of `1 * f` is at most `1` whenever `f` is uniformly
bounded on nonzero ideals. -/
theorem abscissaOfAbsConv_normCoeff_convolution_one_le_one_of_bounded
    {f : IdealArithmeticFunction K} {C : ℝ} (hf : ∀ I : (Ideal (𝓞 K))⁰, ‖f I‖ ≤ C) :
    LSeries.abscissaOfAbsConv (normCoeff K (IdealArithmeticFunction.convolution 1 f)) ≤ 1 := by
  refine (abscissaOfAbsConv_normCoeff_convolution_le 1 f).trans (max_le ?_ ?_)
  · exact (abscissaOfAbsConv_normCoeff_one K).le
  · exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hy ↦
      LSeriesSummable_normCoeff K
        (summable_idealTerm_of_bounded_of_one_lt_re hf (by simpa using hy))

/-- The ideal divisor series `1 * 1` has exact abscissa of absolute convergence `1`. -/
theorem abscissaOfAbsConv_normCoeff_convolution_one_one :
    LSeries.abscissaOfAbsConv (normCoeff K (IdealArithmeticFunction.convolution 1
      (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction)) = 1 := by
  refine le_antisymm
    (abscissaOfAbsConv_normCoeff_convolution_one_le_one_of_bounded (C := 1) fun _ ↦ by
      rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_one, Pi.one_apply, norm_one]) ?_
  by_contra hlt
  have hsum : LSeriesSummable (normCoeff K (IdealArithmeticFunction.convolution 1
      (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction)) 1 :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using not_le.mp hlt)
  apply not_LSeriesSummable_normCoeff_one K
  rw [LSeriesSummable, ← summable_norm_iff] at hsum ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum
  refine TauCeti.LSeries.norm_term_le_of_nonneg_of_le (normCoeff_one_nonneg K n) ?_
  rw [normCoeff_eq_sum_normFiber, normCoeff_eq_sum_normFiber]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  rw [Pi.one_apply, MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
    IdealArithmeticFunction.convolution_one_one_apply]
  exact_mod_cast (Finset.one_le_card.mpr ⟨(1, A), by simp⟩ :
    1 ≤ (Ideal.divisorsAntidiagonal A).card)

end TauCeti
