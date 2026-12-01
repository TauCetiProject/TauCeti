/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Probability.Distributions.Dirac
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gamma.CharFun
public import TauCeti.Probability.Distributions.Gamma.Measurability
public import TauCeti.Probability.Distributions.Gamma.PDF
public import Mathlib.Probability.Distributions.Exponential

import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# The chi-squared distribution

The chi-squared law with `k` degrees of freedom is the gamma law of shape `k / 2` and rate `1 / 2`.
This file defines it for every real `k`, records its three parameter regimes, and transports the
elementary theory of the gamma law across the bridge: the density, the cumulative distribution
function, the mean `k`, the variance `2 * k`, the exponential-moment domain `Set.Iio (1 / 2)`, the
moment- and cumulant-generating functions there, and the characteristic function. It also proves
that the family is additive in its degrees of freedom.

**The three regimes.** Only `0 < k` gives a gamma law. At `k = 0` the shape would degenerate, and
the law is *defined* to be `Measure.dirac 0`: that is the value forced by additivity, since a
convolution unit must be a point mass at the origin, and it is the law of an empty sum of squared
standard Gaussians. Below `0` there is no law at all, and the measure is `0`. The boundary at
`k = 0` is singular with respect to Lebesgue measure, so it carries its own moment and transform
formulas rather than a density.

## Main definitions

* `TauCeti.Probability.chiSquaredPDFReal` — the real-valued candidate density formula,
  `x ^ (k / 2 - 1) * exp (-x / 2) / (2 ^ (k / 2) * Γ (k / 2))` on `[0, ∞)`,
  which is a probability density when `0 < k`;
* `TauCeti.Probability.chiSquaredPDF` — its `ℝ≥0∞`-valued companion, which is a probability
  density when `0 < k`;
* `TauCeti.Probability.chiSquaredMeasure` — the law.

## Main results

* `TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure` — the bridge to the gamma law;
* `TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure` and
  `TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure_nat` — it is a probability measure
  for every `0 ≤ k` (the boundary `k = 0` included), with an instance for natural degrees of
  freedom;
* `TauCeti.Probability.chiSquaredMeasure_eq_withDensity`,
  `TauCeti.Probability.hasPDF_of_hasLaw_chiSquaredMeasure` and
  `TauCeti.Probability.rnDeriv_chiSquaredMeasure` — the density, as a `withDensity`
  presentation, a `MeasureTheory.HasPDF` bridge and a Radon–Nikodym derivative;
* `TauCeti.Probability.measurable_chiSquaredMeasure` — measurability in the degrees of freedom,
  so the family can be used as a kernel;
* `TauCeti.Probability.cdf_chiSquaredMeasure_eq` — the cdf is `P (k / 2, x / 2)`;
* `TauCeti.Probability.integral_id_chiSquaredMeasure` and
  `TauCeti.Probability.variance_id_chiSquaredMeasure` — the mean `k` and the variance `2 * k`;
* `TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure`,
  `TauCeti.Probability.mgf_id_chiSquaredMeasure` and
  `TauCeti.Probability.cgf_id_chiSquaredMeasure` — for `0 < k` the exponential moments exist
  exactly below `1 / 2`; on that half-line the mgf is `(1 - 2 * t) ^ (-(k / 2))` for every
  `0 ≤ k`;
* `TauCeti.Probability.charFun_chiSquaredMeasure` — the characteristic function is
  `(1 - 2 * I * t) ^ (-k / 2)`, for every real `t`;
* the corresponding results in `ProbabilityTheory.HasLaw` transfer the almost-sure carrier,
  real-power moments, mean, variance, exponential transforms, cdf, and characteristic function to
  random variables with a chi-squared law;
* `TauCeti.Probability.integral_id_chiSquaredMeasure_zero`,
  `TauCeti.Probability.variance_id_chiSquaredMeasure_zero` and
  `TauCeti.Probability.charFun_chiSquaredMeasure_zero` — at the Dirac boundary `k = 0` the mean
  and variance vanish and the characteristic function is identically `1`;
* `TauCeti.Probability.chiSquaredMeasure_conv_chiSquaredMeasure` — degrees of freedom add under
  convolution;
* `TauCeti.Probability.chiSquaredMeasure_two` — two degrees of freedom give the exponential law of
  rate `1 / 2`.

## Implementation

Every positive-parameter statement is the gamma statement of shape `k / 2` and rate `1 / 2`, read
through `chiSquaredMeasure_eq_gammaMeasure`; nothing is recomputed. The arithmetic that remains is
the substitution `r = 1 / 2` in the gamma formulas: it turns `a / r` into `k`, `a / r ^ 2` into
`2 * k`, and `(1 - t / r) ^ (-a)` into `(1 - 2 * t) ^ (-(k / 2))`.

The density is stated in the textbook normalisation `2 ^ (k / 2) * Γ (k / 2)` rather than as
`gammaPDFReal (k / 2) (1 / 2)`, and `chiSquaredPDFReal_eq_gammaPDFReal` identifies the two; the
only content of that identification is `(1 / 2) ^ (k / 2) = (2 ^ (k / 2))⁻¹`.

The boundary `k = 0` uses the Dirac formulas of `TauCeti/Probability/Distributions/Dirac.lean`
together with Mathlib's `ProbabilityTheory.mgf_dirac'`, `ProbabilityTheory.variance_dirac` and
`MeasureTheory.charFun_dirac`. Its exponential-moment domain is all of `ℝ`, strictly larger than
the positive-parameter domain `Set.Iio (1 / 2)`, which is why the two regimes cannot share a
statement.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 1, 2nd ed.,
  Wiley (1994), ch. 18.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal MeasureTheory

namespace TauCeti

namespace Probability

variable {k l : ℝ}

/-! ### The density -/

/-- The candidate density formula for the chi-squared law with `k` degrees of freedom, in the
textbook normalisation: `x ^ (k / 2 - 1) * exp (-x / 2) / (2 ^ (k / 2) * Γ (k / 2))` on the
nonnegative half-line, and `0` below it. It is a probability density when `0 < k`. -/
def chiSquaredPDFReal (k x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (k / 2 - 1) * exp (-x / 2) / (2 ^ (k / 2) * Real.Gamma (k / 2)) else 0

/-- The `ℝ≥0∞`-valued companion to `chiSquaredPDFReal`. It is a probability density when
`0 < k`. -/
def chiSquaredPDF (k x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (chiSquaredPDFReal k x)

/-- The extended candidate density is obtained from its real companion. -/
theorem chiSquaredPDF_eq_ofReal (k x : ℝ) :
    chiSquaredPDF k x = ENNReal.ofReal (chiSquaredPDFReal k x) := (rfl)

/-- On the nonnegative half-line, the candidate real-valued chi-squared density is given by its
textbook formula. -/
@[simp]
theorem chiSquaredPDFReal_of_nonneg (hx : 0 ≤ x) :
    chiSquaredPDFReal k x =
      x ^ (k / 2 - 1) * exp (-x / 2) / (2 ^ (k / 2) * Real.Gamma (k / 2)) := by
  rw [chiSquaredPDFReal, ite_eq_left hx]

/-- Below zero, the candidate real-valued chi-squared density vanishes. -/
@[simp]
theorem chiSquaredPDFReal_of_neg (hx : x < 0) : chiSquaredPDFReal k x = 0 := by
  rw [chiSquaredPDFReal, ite_eq_right (not_le.mpr hx)]

/-- On the nonnegative half-line, the `ℝ≥0∞`-valued candidate chi-squared density is given by its
textbook formula. -/
@[simp]
theorem chiSquaredPDF_of_nonneg (hx : 0 ≤ x) :
    chiSquaredPDF k x = ENNReal.ofReal
      (x ^ (k / 2 - 1) * exp (-x / 2) / (2 ^ (k / 2) * Real.Gamma (k / 2))) := by
  rw [chiSquaredPDF, chiSquaredPDFReal_of_nonneg hx]

/-- Below zero, the `ℝ≥0∞`-valued candidate chi-squared density vanishes. -/
@[simp]
theorem chiSquaredPDF_of_neg (hx : x < 0) : chiSquaredPDF k x = 0 := by
  rw [chiSquaredPDF, chiSquaredPDFReal_of_neg hx, ENNReal.ofReal_zero]

/-- At zero degrees of freedom the real candidate density vanishes identically. -/
@[simp]
theorem chiSquaredPDFReal_zero_degree : chiSquaredPDFReal 0 = 0 := by
  funext x
  simp [chiSquaredPDFReal]

/-- At zero degrees of freedom the extended candidate density vanishes identically. -/
@[simp]
theorem chiSquaredPDF_zero_degree : chiSquaredPDF 0 = 0 := by
  funext x
  simp [chiSquaredPDF]

/-- The chi-squared density is the gamma density of shape `k / 2` and rate `1 / 2`. -/
theorem chiSquaredPDFReal_eq_gammaPDFReal (k x : ℝ) :
    chiSquaredPDFReal k x = gammaPDFReal (k / 2) (1 / 2) x := by
  rw [chiSquaredPDFReal, gammaPDFReal]
  split_ifs with hx
  · have hneg : -((1 : ℝ) / 2 * x) = -x / 2 := by ring
    rw [hneg, Real.div_rpow zero_le_one (by norm_num), Real.one_rpow]
    ring
  · rfl

/-- The `ℝ≥0∞`-valued chi-squared density is the gamma density of shape `k / 2` and rate
`1 / 2`. -/
theorem chiSquaredPDF_eq_gammaPDF (k x : ℝ) : chiSquaredPDF k x = gammaPDF (k / 2) (1 / 2) x := by
  rw [chiSquaredPDF, gammaPDF, chiSquaredPDFReal_eq_gammaPDFReal]

/-- The chi-squared density is nonnegative for nonnegative degrees of freedom. -/
theorem chiSquaredPDFReal_nonneg (hk : 0 ≤ k) (x : ℝ) : 0 ≤ chiSquaredPDFReal k x := by
  rcases hk.eq_or_lt' with rfl | hk
  · simp
  · rw [chiSquaredPDFReal_eq_gammaPDFReal]
    exact gammaPDFReal_nonneg (by positivity) one_half_pos x

/-- The real-valued chi-squared density is measurable. -/
@[fun_prop]
theorem measurable_chiSquaredPDFReal (k : ℝ) : Measurable (chiSquaredPDFReal k) := by
  have h : chiSquaredPDFReal k = gammaPDFReal (k / 2) (1 / 2) :=
    funext (chiSquaredPDFReal_eq_gammaPDFReal k)
  rw [h]
  exact measurable_gammaPDFReal _ _

/-- The chi-squared density is measurable. -/
@[fun_prop]
theorem measurable_chiSquaredPDF (k : ℝ) : Measurable (chiSquaredPDF k) := by
  have h : chiSquaredPDF k = gammaPDF (k / 2) (1 / 2) := funext (chiSquaredPDF_eq_gammaPDF k)
  rw [h]
  exact measurable_gammaPDF _ _

/-! ### The measure and its three regimes -/

/-- The chi-squared law with `k` degrees of freedom: the gamma law of shape `k / 2` and rate
`1 / 2` for `0 < k`, the point mass at the origin for `k = 0`, and the zero measure for `k < 0`. -/
def chiSquaredMeasure (k : ℝ) : Measure ℝ :=
  if k = 0 then Measure.dirac 0 else if 0 < k then gammaMeasure (k / 2) (1 / 2) else 0

/-- For positive degrees of freedom the chi-squared law is a gamma law. -/
theorem chiSquaredMeasure_eq_gammaMeasure (hk : 0 < k) :
    chiSquaredMeasure k = gammaMeasure (k / 2) (1 / 2) := by
  rw [chiSquaredMeasure, ite_eq_right hk.ne', ite_eq_left hk]

/-- At zero degrees of freedom the chi-squared law is the point mass at the origin. -/
@[simp]
theorem chiSquaredMeasure_zero : chiSquaredMeasure 0 = Measure.dirac 0 := by
  rw [chiSquaredMeasure, ite_eq_left rfl]

/-- There is no chi-squared law with negative degrees of freedom: the measure is zero. -/
@[simp]
theorem chiSquaredMeasure_of_neg (hk : k < 0) : chiSquaredMeasure k = 0 := by
  rw [chiSquaredMeasure, ite_eq_right hk.ne, ite_eq_right (not_lt.mpr hk.le)]

/-- The chi-squared law is a probability measure for every nonnegative number of degrees of
freedom, the boundary `k = 0` included. -/
theorem isProbabilityMeasure_chiSquaredMeasure (hk : 0 ≤ k) :
    IsProbabilityMeasure (chiSquaredMeasure k) := by
  rcases hk.eq_or_lt' with rfl | h
  · rw [chiSquaredMeasure_zero]
    infer_instance
  · rw [chiSquaredMeasure_eq_gammaMeasure h]
    exact isProbabilityMeasure_gammaMeasure (by positivity) one_half_pos

/-- The chi-squared law with a natural number of degrees of freedom is a probability measure. -/
instance isProbabilityMeasure_chiSquaredMeasure_nat (k : ℕ) :
    IsProbabilityMeasure (chiSquaredMeasure (k : ℝ)) :=
  isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)

/-- A chi-squared law of positive degree has no atoms. -/
theorem nullSingletonClass_chiSquaredMeasure {k : ℝ} (hk : 0 < k) :
    NullSingletonClass (chiSquaredMeasure k) := by
  rw [chiSquaredMeasure_eq_gammaMeasure hk]
  infer_instance

/-- A chi-squared law of positive degree gives zero mass to every singleton. -/
@[simp]
theorem chiSquaredMeasure_singleton {k : ℝ} (hk : 0 < k) (x : ℝ) :
    chiSquaredMeasure k {x} = 0 := by
  let _ := nullSingletonClass_chiSquaredMeasure hk
  exact measure_singleton x

/-- A chi-squared variable of positive degree is positive almost surely. -/
theorem ae_pos_chiSquaredMeasure {k : ℝ} (hk : 0 < k) :
    ∀ᵐ x ∂chiSquaredMeasure k, 0 < x := by
  rw [chiSquaredMeasure_eq_gammaMeasure hk]
  exact ae_pos_gammaMeasure _ _

/-- For a chi-squared variable `V` with `k > 0` degrees of freedom, the normalized square root
`√(V / k)`, the denominator of Student-type ratios, is positive almost surely. -/
theorem ae_pos_sqrt_div_chiSquaredMeasure {k : ℝ} (hk : 0 < k) :
    ∀ᵐ x ∂chiSquaredMeasure k, 0 < √(x / k) :=
  (ae_pos_chiSquaredMeasure hk).mono fun _ hx ↦ sqrt_pos.2 (div_pos hx hk)

/-- Every chi-squared measure is carried by the nonnegative half-line, including its Dirac
and invalid zero-measure cases. -/
theorem ae_nonneg_chiSquaredMeasure (k : ℝ) :
    ∀ᵐ x ∂chiSquaredMeasure k, 0 ≤ x := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [chiSquaredMeasure_of_neg hk]
  · simp [chiSquaredMeasure_zero]
  · exact (ae_pos_chiSquaredMeasure hk).mono fun _ hx ↦ hx.le

/-- For positive degrees of freedom the chi-squared law has the chi-squared density with respect
to Lebesgue measure. -/
theorem chiSquaredMeasure_eq_withDensity (hk : 0 < k) :
    chiSquaredMeasure k = volume.withDensity (chiSquaredPDF k) := by
  rw [chiSquaredMeasure_eq_gammaMeasure hk, gammaMeasure,
    funext (chiSquaredPDF_eq_gammaPDF k)]

/-- The chi-squared family is measurable in its degrees of freedom, so it can be used as a
kernel. -/
@[fun_prop]
theorem measurable_chiSquaredMeasure : Measurable fun k : ℝ ↦ chiSquaredMeasure k := by
  have h : (fun k : ℝ ↦ gammaMeasure (k / 2) (1 / 2)) =
      (fun p : ℝ × ℝ ↦ gammaMeasure p.1 p.2) ∘ fun k : ℝ ↦ (k / 2, 1 / 2) := rfl
  unfold chiSquaredMeasure
  refine Measurable.ite (by simp) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  rw [h]
  exact measurable_gammaMeasure.comp (by fun_prop)

/-! ### Densities of random variables -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- A variable with a chi-squared law of positive degrees of freedom has a density. -/
theorem hasPDF_of_hasLaw_chiSquaredMeasure (hk : 0 < k)
    (hX : HasLaw X (chiSquaredMeasure k) P) : HasPDF X P := by
  rw [chiSquaredMeasure_eq_gammaMeasure hk] at hX
  exact hasPDF_of_hasLaw_gammaMeasure hX

/-- The density of a chi-squared law of positive degrees of freedom is `chiSquaredPDF`. -/
theorem pdf_eq_chiSquaredPDF_of_hasLaw_chiSquaredMeasure (hk : 0 < k)
    (hX : HasLaw X (chiSquaredMeasure k) P) : pdf X P =ᵐ[volume] chiSquaredPDF k := by
  rw [chiSquaredMeasure_eq_gammaMeasure hk] at hX
  refine (pdf_eq_gammaPDF_of_hasLaw_gammaMeasure hX).trans (.of_forall fun x ↦ ?_)
  rw [chiSquaredPDF_eq_gammaPDF]

/-- The Radon–Nikodym derivative of a chi-squared law of positive degrees of freedom is
`chiSquaredPDF`. -/
theorem rnDeriv_chiSquaredMeasure (hk : 0 < k) :
    (chiSquaredMeasure k).rnDeriv volume =ᵐ[volume] chiSquaredPDF k := by
  rw [chiSquaredMeasure_eq_gammaMeasure hk]
  refine (rnDeriv_gammaMeasure _ _).trans (.of_forall fun x ↦ ?_)
  rw [chiSquaredPDF_eq_gammaPDF]

/-! ### The cumulative distribution function -/

/-- The cumulative distribution function of a chi-squared law with positive degrees of freedom is
the regularized lower incomplete gamma function `P (k / 2, x / 2)`. -/
@[simp]
theorem cdf_chiSquaredMeasure_eq (hk : 0 < k) (x : ℝ) :
    cdf (chiSquaredMeasure k) x = regularizedGamma (k / 2) (x / 2) := by
  rw [chiSquaredMeasure_eq_gammaMeasure hk, cdf_gammaMeasure_eq (by positivity) one_half_pos]
  ring_nf

/-- At zero degrees of freedom the cumulative distribution function is the unit step at the
origin. -/
theorem cdf_chiSquaredMeasure_zero (x : ℝ) :
    cdf (chiSquaredMeasure 0) x = if 0 ≤ x then 1 else 0 := by
  rw [chiSquaredMeasure_zero, cdf_dirac]

/-! ### Moments -/

/-- At zero degrees of freedom the mean is `0`. -/
theorem integral_id_chiSquaredMeasure_zero : ∫ x, x ∂chiSquaredMeasure 0 = 0 := by
  rw [chiSquaredMeasure_zero, integral_dirac]

/-- At zero degrees of freedom the variance is `0`. -/
theorem variance_id_chiSquaredMeasure_zero : variance id (chiSquaredMeasure 0) = 0 := by
  rw [chiSquaredMeasure_zero, variance_dirac]

/-- The mean of a chi-squared law with nonnegative degrees of freedom is its number of degrees of
freedom. -/
@[simp]
theorem integral_id_chiSquaredMeasure (hk : 0 ≤ k) : ∫ x, x ∂chiSquaredMeasure k = k := by
  rcases hk.eq_or_lt' with rfl | hk
  · exact integral_id_chiSquaredMeasure_zero
  · rw [chiSquaredMeasure_eq_gammaMeasure hk,
      integral_id_gammaMeasure (by positivity) one_half_pos]
    ring

/-- The variance of a chi-squared law with nonnegative degrees of freedom is twice its number of
degrees of freedom. -/
@[simp]
theorem variance_id_chiSquaredMeasure (hk : 0 ≤ k) :
    variance id (chiSquaredMeasure k) = 2 * k := by
  rcases hk.eq_or_lt' with rfl | hk
  · rw [variance_id_chiSquaredMeasure_zero, mul_zero]
  · rw [chiSquaredMeasure_eq_gammaMeasure hk,
      variance_id_gammaMeasure (by positivity) one_half_pos]
    ring

/-- A real power is integrable under a positive-degree chi-squared law exactly when its exponent
is greater than minus half the number of degrees of freedom. -/
@[simp]
theorem integrable_rpow_chiSquaredMeasure_iff (hk : 0 < k) (q : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ q) (chiSquaredMeasure k) ↔ -(k / 2) < q := by
  rw [chiSquaredMeasure_eq_gammaMeasure hk,
    integrable_rpow_gammaMeasure_iff (half_pos hk) one_half_pos]

/-- The real-power moment of a positive-degree chi-squared law, on its exact integrability
domain. -/
theorem integral_rpow_chiSquaredMeasure (hk : 0 < k) (hq : -(k / 2) < q) :
    ∫ x : ℝ, x ^ q ∂chiSquaredMeasure k =
      2 ^ q * Real.Gamma (k / 2 + q) / Real.Gamma (k / 2) := by
  rw [chiSquaredMeasure_eq_gammaMeasure hk,
    integral_rpow_gammaMeasure (half_pos hk) one_half_pos hq]
  congr 2
  rw [Real.div_rpow zero_le_one (by norm_num), Real.one_rpow, one_div,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]

/-- A product of real powers of independent positive-degree chi-squared coordinates is integrable
exactly when the exponent is greater than minus half of every coordinate's degrees of freedom. -/
theorem integrable_prod_rpow_pi_chiSquaredMeasure_iff {ι : Type*} [Fintype ι]
    {k : ι → ℝ} (hk : ∀ i, 0 < k i) (q : ℝ) :
    Integrable (fun x : ι → ℝ ↦ ∏ i, x i ^ q) (Measure.pi fun i ↦ chiSquaredMeasure (k i)) ↔
      ∀ i, -(k i / 2) < q := by
  have _ (i : ι) : IsProbabilityMeasure (chiSquaredMeasure (k i)) :=
    isProbabilityMeasure_chiSquaredMeasure (hk i).le
  let L : ι → ℝ≥0∞ := fun i ↦ ∫⁻ x, ENNReal.ofReal (x ^ q) ∂chiSquaredMeasure (k i)
  have hae_pos : ∀ᵐ x ∂Measure.pi fun i ↦ chiSquaredMeasure (k i), ∀ i, 0 < x i :=
    Filter.eventually_all.2 fun i ↦
      Measure.tendsto_eval_ae_ae.eventually (ae_pos_chiSquaredMeasure (hk i))
  have hae_nonneg : ∀ᵐ x ∂Measure.pi fun i ↦ chiSquaredMeasure (k i), 0 ≤ ∏ i, x i ^ q :=
    hae_pos.mono fun x hx ↦ Finset.prod_nonneg fun i _ ↦ (rpow_pos_of_pos (hx i) q).le
  have hlintegral : (∫⁻ x : ι → ℝ, ENNReal.ofReal (∏ i, x i ^ q)
      ∂Measure.pi fun i ↦ chiSquaredMeasure (k i)) = ∏ i, L i := by
    rw [lintegral_congr_ae (hae_pos.mono fun x hx ↦
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (rpow_pos_of_pos (hx i) q).le)]
    exact TauCeti.lintegral_fintype_prod_eq_prod (fun i ↦ chiSquaredMeasure (k i))
      (f := fun _ x ↦ ENNReal.ofReal (x ^ q)) fun _ ↦ by fun_prop
  have hpos (i : ι) : 0 < L i := by
    rw [lintegral_pos_iff_support (by fun_prop)]
    calc
      chiSquaredMeasure (k i) (Function.support fun x ↦ ENNReal.ofReal (x ^ q)) =
          chiSquaredMeasure (k i) Set.univ :=
        measure_congr ((ae_pos_chiSquaredMeasure (hk i)).mono fun x hx ↦ by
          simp only [Function.mem_support, Set.mem_univ]
          exact (iff_true_intro (ENNReal.ofReal_ne_zero_iff.mpr (rpow_pos_of_pos hx q))))
      _ = 1 := measure_univ
      _ > 0 := zero_lt_one
  classical
  constructor
  · intro hint i
    apply (integrable_rpow_chiSquaredMeasure_iff (hk i) q).mp
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      ((ae_pos_chiSquaredMeasure (hk i)).mono fun x hx ↦ (rpow_pos_of_pos hx q).le)]
    have hfinite : (∏ j, L j) < ⊤ := by
      rw [← hlintegral, ← hasFiniteIntegral_iff_ofReal hae_nonneg]
      exact hint.hasFiniteIntegral
    by_contra hi
    have hitop : L i = ⊤ := top_unique (not_lt.mp hi)
    have hrest : (∏ j ∈ Finset.univ.erase i, L j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hpos j).ne'
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hitop, ENNReal.top_mul hrest] at hfinite
    exact hfinite.false
  · intro hq
    exact Integrable.fintype_prod (f := fun _ x ↦ x ^ q) fun i ↦
      (integrable_rpow_chiSquaredMeasure_iff (hk i) q).2 (hq i)

/-! ### Exponential moments and transforms -/

/-- The exponential moments of a chi-squared law with positive degrees of freedom are exactly
those of rate `t < 1 / 2`. -/
@[simp]
theorem integrableExpSet_id_chiSquaredMeasure (hk : 0 < k) :
    integrableExpSet id (chiSquaredMeasure k) = Iio (1 / 2) := by
  rw [chiSquaredMeasure_eq_gammaMeasure hk,
    integrableExpSet_id_gammaMeasure (by positivity) one_half_pos]

/-- The moment-generating function of a chi-squared law with nonnegative degrees of freedom on the
half-line `t < 2⁻¹`. -/
@[simp]
theorem mgf_id_chiSquaredMeasure (hk : 0 ≤ k) {t : ℝ} (ht : t < 2⁻¹) :
    mgf id (chiSquaredMeasure k) t = (1 - 2 * t) ^ (-(k / 2)) := by
  rcases hk.eq_or_lt' with rfl | hk
  · rw [chiSquaredMeasure_zero, mgf_dirac']
    simp
  · rw [chiSquaredMeasure_eq_gammaMeasure hk,
      mgf_id_gammaMeasure (by positivity) one_half_pos (by rwa [one_div])]
    congr 1
    ring

/-- The cumulant-generating function of a chi-squared law with nonnegative degrees of freedom on
the half-line `t < 2⁻¹`. It is the real logarithm of
`TauCeti.Probability.mgf_id_chiSquaredMeasure`. -/
@[simp]
theorem cgf_id_chiSquaredMeasure (hk : 0 ≤ k) {t : ℝ} (ht : t < 2⁻¹) :
    cgf id (chiSquaredMeasure k) t = -(k / 2) * Real.log (1 - 2 * t) := by
  rcases hk.eq_or_lt' with rfl | hk
  · rw [chiSquaredMeasure_zero, cgf_dirac']
    simp
  · rw [chiSquaredMeasure_eq_gammaMeasure hk,
      cgf_id_gammaMeasure (by positivity) one_half_pos (by rwa [one_div])]
    congr 2
    ring

/-- At zero degrees of freedom the characteristic function is identically `1`. -/
theorem charFun_chiSquaredMeasure_zero (t : ℝ) : charFun (chiSquaredMeasure 0) t = 1 := by
  rw [chiSquaredMeasure_zero, charFun_dirac]
  simp

/-- The characteristic function of a chi-squared law with nonnegative degrees of freedom, at every
real `t`. The base has real part `1`, so the principal power does not meet the branch cut. -/
@[simp]
theorem charFun_chiSquaredMeasure (hk : 0 ≤ k) (t : ℝ) :
    charFun (chiSquaredMeasure k) t = (1 - 2 * Complex.I * t) ^ (-(k : ℂ) / 2) := by
  rcases hk.eq_or_lt' with rfl | hk
  · rw [charFun_chiSquaredMeasure_zero]
    simp
  · rw [chiSquaredMeasure_eq_gammaMeasure hk, charFun_gammaMeasure (by positivity) one_half_pos]
    push_cast
    congr 1 <;> ring

/-- At zero degrees of freedom every exponential moment exists. -/
theorem integrableExpSet_id_chiSquaredMeasure_zero :
    integrableExpSet id (chiSquaredMeasure 0) = univ := by
  rw [chiSquaredMeasure_zero, integrableExpSet_dirac]

/-- At zero degrees of freedom the moment-generating function is identically `1`. -/
theorem mgf_id_chiSquaredMeasure_zero (t : ℝ) : mgf id (chiSquaredMeasure 0) t = 1 := by
  rw [chiSquaredMeasure_zero, mgf_dirac']
  simp

/-- At zero degrees of freedom the cumulant-generating function is identically `0`. -/
theorem cgf_id_chiSquaredMeasure_zero (t : ℝ) : cgf id (chiSquaredMeasure 0) t = 0 := by
  rw [chiSquaredMeasure_zero, cgf_dirac']
  simp

/-! ### Additivity and the exponential law -/

/-- Degrees of freedom add under convolution, including at the boundary `k = 0`, where the
chi-squared law is the convolution unit. -/
theorem chiSquaredMeasure_conv_chiSquaredMeasure (hk : 0 ≤ k) (hl : 0 ≤ l) :
    chiSquaredMeasure k ∗ chiSquaredMeasure l = chiSquaredMeasure (k + l) := by
  -- At a zero factor the law is the point mass at the origin, the convolution unit; the
  -- probability measure instance is what makes the other factor `SFinite`.
  rcases hk.eq_or_lt' with rfl | hk'
  · have := isProbabilityMeasure_chiSquaredMeasure hl
    rw [chiSquaredMeasure_zero, zero_add]
    simp
  rcases hl.eq_or_lt' with rfl | hl'
  · have := isProbabilityMeasure_chiSquaredMeasure hk
    rw [chiSquaredMeasure_zero, add_zero]
    simp
  rw [chiSquaredMeasure_eq_gammaMeasure hk', chiSquaredMeasure_eq_gammaMeasure hl',
    chiSquaredMeasure_eq_gammaMeasure (by linarith),
    gammaMeasure_conv_gammaMeasure (by positivity) (by positivity) one_half_pos]
  ring_nf

/-- A finite sum of independent chi-squared variables has the chi-squared law whose degrees of
freedom are the sum of the individual degrees of freedom. -/
theorem iIndepFun.hasLaw_sum_chiSquared {ι : Type*} [Fintype ι]
    {Y : ι → Ω → ℝ} {k : ι → ℝ} (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) (chiSquaredMeasure (k i)) P) :
    HasLaw (fun ω ↦ ∑ i, Y i ω) (chiSquaredMeasure (∑ i, k i)) P := by
  classical
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hk (i : ι) : 0 ≤ k i := by
    by_contra h
    have hp : P.map (Y i) univ = 1 := by
      rw [Measure.map_apply_of_aemeasurable (hlaw i).aemeasurable MeasurableSet.univ]
      simp
    rw [(hlaw i).map_eq, chiSquaredMeasure_of_neg (not_le.1 h)] at hp
    simp at hp
  have hsum (s : Finset ι) :
      HasLaw (∑ i ∈ s, Y i) (chiSquaredMeasure (∑ i ∈ s, k i)) P := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        rw [chiSquaredMeasure_zero]
        exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    | @insert i s hi ih =>
        let _ : IsProbabilityMeasure (chiSquaredMeasure (k i)) :=
          isProbabilityMeasure_chiSquaredMeasure (hk i)
        let _ : IsProbabilityMeasure (chiSquaredMeasure (∑ j ∈ s, k j)) :=
          isProbabilityMeasure_chiSquaredMeasure (Finset.sum_nonneg fun j _ ↦ hk j)
        have hadd :=
          (hindep.indepFun_finsetSum_of_notMem₀
            (fun j ↦ (hlaw j).aemeasurable) hi).symm.hasLaw_add
            (hlaw i) ih
        rw [chiSquaredMeasure_conv_chiSquaredMeasure (hk i)
          (Finset.sum_nonneg fun j _ ↦ hk j)] at hadd
        simpa only [Finset.sum_insert hi] using hadd
  have hY : (fun ω ↦ ∑ i, Y i ω) = ∑ i, Y i := by
    funext ω
    exact (Fintype.sum_apply ω Y).symm
  rw [hY]
  exact hsum Finset.univ

/-- Two degrees of freedom give the exponential law of rate `1 / 2`. -/
theorem chiSquaredMeasure_two : chiSquaredMeasure 2 = expMeasure (1 / 2) := by
  rw [chiSquaredMeasure_eq_gammaMeasure two_pos, expMeasure]
  norm_num

end Probability

end TauCeti

namespace ProbabilityTheory.HasLaw

open MeasureTheory TauCeti.Probability

variable {k q t : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- A random variable with a positive-degree chi-squared law is positive almost surely. -/
theorem ae_pos_chiSquaredMeasure (hX : HasLaw X (chiSquaredMeasure k) P) (hk : 0 < k) :
    ∀ᵐ ω ∂P, 0 < X ω :=
  hX.ae (TauCeti.Probability.ae_pos_chiSquaredMeasure hk)

/-- Every random variable with a chi-squared law is nonnegative almost surely, including at zero
and invalid degrees of freedom. -/
theorem ae_nonneg_chiSquaredMeasure (hX : HasLaw X (chiSquaredMeasure k) P) :
    ∀ᵐ ω ∂P, 0 ≤ X ω :=
  hX.ae (TauCeti.Probability.ae_nonneg_chiSquaredMeasure k)

/-- For positive degrees of freedom, a real power of a chi-squared random variable is integrable
exactly when its exponent is greater than minus half the number of degrees of freedom. -/
theorem integrable_rpow_chiSquaredMeasure_iff
    (hX : HasLaw X (chiSquaredMeasure k) P) (hk : 0 < k) (q : ℝ) :
    Integrable (fun ω ↦ X ω ^ q) P ↔ -(k / 2) < q := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ x ^ q) (by fun_prop)).trans
      (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hk q)

/-- The real-power moment of a positive-degree chi-squared random variable, on its exact
integrability domain. -/
theorem integral_rpow_chiSquaredMeasure
    (hX : HasLaw X (chiSquaredMeasure k) P) (hk : 0 < k) (hq : -(k / 2) < q) :
    ∫ ω, X ω ^ q ∂P =
      2 ^ q * Real.Gamma (k / 2 + q) / Real.Gamma (k / 2) := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ q), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_rpow_chiSquaredMeasure hk hq]

/-- The expectation of a chi-squared random variable with nonnegative degrees of freedom is its
number of degrees of freedom. -/
theorem integral_chiSquaredMeasure
    (hX : HasLaw X (chiSquaredMeasure k) P) (hk : 0 ≤ k) :
    ∫ ω, X ω ∂P = k := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_chiSquaredMeasure hk]

/-- The variance of a chi-squared random variable with nonnegative degrees of freedom is twice its
number of degrees of freedom. -/
theorem variance_chiSquaredMeasure
    (hX : HasLaw X (chiSquaredMeasure k) P) (hk : 0 ≤ k) :
    variance X P = 2 * k := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_chiSquaredMeasure hk]

/-- The cdf of a positive-degree chi-squared random variable is the regularized lower incomplete
gamma function `P (k / 2, x / 2)`. -/
theorem measureReal_le_chiSquaredMeasure
    (hX : HasLaw X (chiSquaredMeasure k) P) (hk : 0 < k) (x : ℝ) :
    P.real {ω | X ω ≤ x} = TauCeti.regularizedGamma (k / 2) (x / 2) := by
  have : IsProbabilityMeasure (chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y ≤ x) measurableSet_Iic, Set.Iic_def,
    ← cdf_eq_real, TauCeti.Probability.cdf_chiSquaredMeasure_eq hk]

/-- At zero degrees of freedom, the cdf of a chi-squared random variable is the unit step at the
origin. -/
theorem measureReal_le_chiSquaredMeasure_zero
    (hX : HasLaw X (chiSquaredMeasure 0) P) (x : ℝ) :
    P.real {ω | X ω ≤ x} = if 0 ≤ x then 1 else 0 := by
  have : IsProbabilityMeasure (chiSquaredMeasure 0) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure le_rfl
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y ≤ x) measurableSet_Iic, Set.Iic_def,
    ← cdf_eq_real, TauCeti.Probability.cdf_chiSquaredMeasure_zero]

/-- A positive-degree chi-squared random variable has an exponential moment exactly at rates below
`1 / 2`. -/
theorem integrable_exp_mul_chiSquaredMeasure_iff
    (hX : HasLaw X (chiSquaredMeasure k) P) (hk : 0 < k) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P ↔ t < 1 / 2 := by
  have hmem := Set.ext_iff.mp
    (TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk) t
  have hmeasure : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (chiSquaredMeasure k) ↔
      t < 1 / 2 := by
    simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq, Set.mem_Iio] using hmem
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop)).trans hmeasure

/-- The exact exponential-integrability domain of a positive-degree chi-squared random variable is
`(-∞, 1 / 2)`. -/
theorem integrableExpSet_chiSquaredMeasure
    (hX : HasLaw X (chiSquaredMeasure k) P) (hk : 0 < k) :
    integrableExpSet X P = Set.Iio (1 / 2) :=
  hX.integrableExpSet_eq.trans
    (TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk)

/-- The moment-generating function of a chi-squared random variable with nonnegative degrees of
freedom, at a rate below `1 / 2`. -/
theorem mgf_chiSquaredMeasure
    (hX : HasLaw X (chiSquaredMeasure k) P) (hk : 0 ≤ k) (ht : t < 2⁻¹) :
    mgf X P t = (1 - 2 * t) ^ (-(k / 2)) := by
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq,
    TauCeti.Probability.mgf_id_chiSquaredMeasure hk ht]

/-- The cumulant-generating function of a chi-squared random variable with nonnegative degrees of
freedom, at a rate below `1 / 2`. -/
theorem cgf_chiSquaredMeasure
    (hX : HasLaw X (chiSquaredMeasure k) P) (hk : 0 ≤ k) (ht : t < 2⁻¹) :
    cgf X P t = -(k / 2) * Real.log (1 - 2 * t) := by
  calc
    cgf X P t = cgf id (chiSquaredMeasure k) t := by
      simp only [cgf]
      rw [← mgf_id_map hX.aemeasurable, hX.map_eq]
    _ = -(k / 2) * Real.log (1 - 2 * t) :=
      TauCeti.Probability.cgf_id_chiSquaredMeasure hk ht

/-- The characteristic function of a chi-squared random variable with nonnegative degrees of
freedom. -/
theorem charFun_map_chiSquaredMeasure
    (hX : HasLaw X (chiSquaredMeasure k) P) (hk : 0 ≤ k) (t : ℝ) :
    charFun (P.map X) t = (1 - 2 * Complex.I * t) ^ (-(k : ℂ) / 2) := by
  rw [hX.map_eq, TauCeti.Probability.charFun_chiSquaredMeasure hk]

/-- At zero degrees of freedom, every exponential moment of a chi-squared random variable
exists. -/
theorem integrableExpSet_chiSquaredMeasure_zero
    (hX : HasLaw X (chiSquaredMeasure 0) P) :
    integrableExpSet X P = Set.univ :=
  hX.integrableExpSet_eq.trans
    TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure_zero

/-- At zero degrees of freedom, the moment-generating function of a chi-squared random variable is
identically one. -/
theorem mgf_chiSquaredMeasure_zero
    (hX : HasLaw X (chiSquaredMeasure 0) P) (t : ℝ) : mgf X P t = 1 := by
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq,
    TauCeti.Probability.mgf_id_chiSquaredMeasure_zero]

/-- At zero degrees of freedom, the cumulant-generating function of a chi-squared random variable
is identically zero. -/
theorem cgf_chiSquaredMeasure_zero
    (hX : HasLaw X (chiSquaredMeasure 0) P) (t : ℝ) : cgf X P t = 0 := by
  simp only [cgf, hX.mgf_chiSquaredMeasure_zero t, Real.log_one]

end ProbabilityTheory.HasLaw
