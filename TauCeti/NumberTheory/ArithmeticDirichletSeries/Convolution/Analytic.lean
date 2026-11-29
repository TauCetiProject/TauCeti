/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.LSeries.Convolution

/-!
# Absolute convergence of ideal convolution

The product of two absolutely convergent ideal-indexed Dirichlet series is the Dirichlet
series of their ideal convolution. This statement retains absolute convergence before
regrouping by norm: convergence of the grouped series alone can conceal cancellation among
ideals of the same norm, and does not suffice for ideal Euler products.

`TauCeti.hasSum_idealTerm_convolution` gives the product formula with specified sums;
`TauCeti.summable_idealTerm_convolution` supplies absolute convergence, including at a common
boundary point when both factors converge there. The ideal-indexed abscissa of the convolution
is at most the maximum of the two original abscissae, with infinite abscissae allowed.
For norm-regrouped series, `TauCeti.LSeries_normCoeff_convolution`,
`TauCeti.LSeriesSummable_normCoeff_convolution`, and
`TauCeti.abscissaOfAbsConv_normCoeff_convolution_le` give the general product formula,
preservation of absolute convergence, and max-of-abscissae bound (for the Dedekind zeta and
bounded-weight specializations, see `Convolution/Estimates.lean`).

The argument follows Mathlib's `LSeriesHasSum.convolution`: form the absolutely convergent
product family and regroup it by multiplication. Here the fibres are the finite factorizations
of a nonzero ideal, rather than the factorizations of a positive integer.

## References

* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Chapter II.1.
-/

public section

namespace TauCeti

open scoped nonZeroDivisors NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Multiplying coefficients by `N(I) ^ (-s)` commutes with ideal convolution. -/
@[simp]
theorem idealTerm_convolution (f g : IdealArithmeticFunction K) (s : ℂ) :
    idealTerm K (f.convolution g) s =
      IdealArithmeticFunction.convolution (idealTerm K f s) (idealTerm K g s) := by
  funext A
  simp only [idealTerm_def, IdealArithmeticFunction.convolution_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hA := congrArg (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K)))
    (Ideal.mem_divisorsAntidiagonal.mp hp)
  simp only [Submonoid.coe_mul, map_mul] at hA
  rw [← hA, Nat.cast_mul, Complex.natCast_mul_cpow]
  exact mul_div_mul_comm _ _ _ _

/-- The ideal-indexed Dirichlet series of a convolution has the product of the sums of
the two factors. The hypotheses assert absolute convergence of the ungrouped ideal series. -/
theorem hasSum_idealTerm_convolution {f g : IdealArithmeticFunction K} {s a b : ℂ}
    (hf : HasSum (idealTerm K f s) a) (hg : HasSum (idealTerm K g s) b) :
    HasSum (idealTerm K (f.convolution g) s) (a * b) := by
  have hprod := summable_mul_of_summable_norm hf.summable.norm hg.summable.norm
  have h := (hf.mul hg hprod).tsum_fiberwise
    (fun p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰ ↦ p.1 * p.2)
  refine h.congr_fun fun A ↦ ?_
  have hfiber : (fun p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰ ↦ p.1 * p.2) ⁻¹' {A} =
      (Ideal.divisorsAntidiagonal A : Set ((Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰)) := by
    ext p
    simp
  rw [hfiber, Finset.tsum_subtype' (Ideal.divisorsAntidiagonal A)
    (fun p ↦ idealTerm K f s p.1 * idealTerm K g s p.2), idealTerm_convolution,
    IdealArithmeticFunction.convolution_apply]

/-- Ideal convolution preserves absolute convergence at every common point of absolute
convergence of its factors. No multiplicativity or sign condition is required. -/
theorem summable_idealTerm_convolution {f g : IdealArithmeticFunction K} {s : ℂ}
    (hf : Summable (idealTerm K f s)) (hg : Summable (idealTerm K g s)) :
    Summable (idealTerm K (f.convolution g) s) :=
  (hasSum_idealTerm_convolution hf.hasSum hg.hasSum).summable

/-- The sum of the ideal-indexed convolution series is the product of the two ideal-indexed
sums wherever both factors converge absolutely. -/
theorem tsum_idealTerm_convolution {f g : IdealArithmeticFunction K} {s : ℂ}
    (hf : Summable (idealTerm K f s)) (hg : Summable (idealTerm K g s)) :
    ∑' I, idealTerm K (f.convolution g) s I =
      (∑' I, idealTerm K f s I) * ∑' I, idealTerm K g s I :=
  (hasSum_idealTerm_convolution hf.hasSum hg.hasSum).tsum_eq

/-- The ideal-indexed abscissa of absolute convergence of a convolution is at most the maximum
of the two original abscissae. This includes the values `⊥` and `⊤`. -/
theorem idealAbscissaOfAbsConv_convolution_le (f g : IdealArithmeticFunction K) :
    idealAbscissaOfAbsConv K (f.convolution g) ≤
      max (idealAbscissaOfAbsConv K f) (idealAbscissaOfAbsConv K g) := by
  refine EReal.le_of_forall_lt_iff_le.mp fun x hx ↦ ?_
  have hf : Summable (idealTerm K f (x : ℂ)) :=
    summable_idealTerm_of_idealAbscissaOfAbsConv_lt_re K
      (by simpa using (le_max_left ..).trans_lt hx)
  have hg : Summable (idealTerm K g (x : ℂ)) :=
    summable_idealTerm_of_idealAbscissaOfAbsConv_lt_re K
      (by simpa using (le_max_right ..).trans_lt hx)
  simpa using idealAbscissaOfAbsConv_le K (summable_idealTerm_convolution hf hg)

/-! ### Norm-regrouped convolution series -/

/-- **Product identity for norm-regrouped ideal convolution.** Whenever the norm-regrouped
`L`-series of `f` and `g` both converge absolutely at `s`, the norm-regrouped `L`-series of
`f.convolution g` equals `L(f, s) * L(g, s)`. -/
theorem LSeries_normCoeff_convolution {f g : IdealArithmeticFunction K} {s : ℂ}
    (hf : LSeriesSummable (normCoeff K f) s) (hg : LSeriesSummable (normCoeff K g) s) :
    LSeries (normCoeff K (f.convolution g)) s =
      LSeries (normCoeff K f) s * LSeries (normCoeff K g) s := by
  rw [normCoeff_convolution, ArithmeticFunction.LSeries_mul' hf hg]

/-- Ideal convolution preserves absolute convergence of the norm-regrouped `L`-series at every
common point of absolute convergence of its factors. -/
theorem LSeriesSummable_normCoeff_convolution {f g : IdealArithmeticFunction K} {s : ℂ}
    (hf : LSeriesSummable (normCoeff K f) s) (hg : LSeriesSummable (normCoeff K g) s) :
    LSeriesSummable (normCoeff K (f.convolution g)) s := by
  rw [normCoeff_convolution]
  exact ArithmeticFunction.LSeriesSummable_mul hf hg

/-- The abscissa of absolute convergence of a norm-regrouped ideal convolution is at most the
maximum of the abscissae of its two factors. -/
theorem abscissaOfAbsConv_normCoeff_convolution_le (f g : IdealArithmeticFunction K) :
    LSeries.abscissaOfAbsConv (normCoeff K (f.convolution g)) ≤
      max (LSeries.abscissaOfAbsConv (normCoeff K f))
        (LSeries.abscissaOfAbsConv (normCoeff K g)) := by
  rw [normCoeff_convolution, ← ArithmeticFunction.coe_mul]
  exact LSeries.abscissaOfAbsConv_convolution_le (normCoeff K f) (normCoeff K g)

end TauCeti
