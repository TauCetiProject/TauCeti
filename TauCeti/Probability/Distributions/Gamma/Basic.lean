/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Elementary theory of the gamma distribution

This file develops the elementary moment theory of Mathlib's gamma distribution. For a positive
shape `a` and a positive rate `r` it computes every real-power moment that exists, the mean and the
variance, the exact set of rates at which an exponential moment exists, and the moment- and
cumulant-generating functions on that set. It also identifies the law of a positive rescaling:
only the rate moves, and it moves by the scaling factor. Finally, it proves that the convolution
of two gamma laws with the same rate adds their shape parameters.

The moment and transform computations go through the same two reductions. The measure
`gammaMeasure a r` is
`volume.withDensity` of a density carried by `[0, ∞)`, so an integral against it is a set integral
of the weighted integrand over `(0, ∞)`, and integrability against it is integrability of that same
weighted integrand over `(0, ∞)`. Real-power and exponential moments then both reduce to Euler's
integral through `Real.integral_rpow_mul_exp_neg_mul_Ioi`, whose shape
`x ^ (s - 1) * exp (-(b * x))` they match after collecting exponents. A factor `x ^ q` shifts the
shape from `a` to `a + q`; Euler's integral gives the moment formula when `a + q > 0`, while the
near-zero real-power integrability test gives the converse, so the exact threshold is `-a < q`.
The natural moments specialize this at `q = n`, and the inverse moments at `q = -n`. A factor
`exp (t * x)` shifts the rate from `r` to `r - t`, explaining why the exponential moment domain is
exactly the half-line on which the shifted rate is still positive.

## Main results

* `TauCeti.Probability.integrable_gammaMeasure_iff`,
  `TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi`, and
  `TauCeti.Probability.integral_gammaMeasure_eq` — integrability
  and integration against the gamma law, transferred to the real density and the positive
  half-line;
* `TauCeti.Probability.integrable_rpow_gammaMeasure_iff` and
  `TauCeti.Probability.integral_rpow_gammaMeasure` — the exact real-power moment criterion and
  formula;
* `TauCeti.Probability.integral_pow_gammaMeasure` — the natural raw moments,
  `Γ (a + n) / (Γ a * r ^ n)`, with
  `TauCeti.Probability.integral_id_gammaMeasure` and `TauCeti.Probability.integral_sq_gammaMeasure`
  as the first two cases;
* `TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff` — the `n`th inverse power is integrable
  exactly
  below the shape, `n < a`, and `TauCeti.Probability.integral_inv_pow_gammaMeasure` — that inverse
  moment is
  `r ^ n * Γ (a - n) / Γ a`;
* `TauCeti.Probability.variance_id_gammaMeasure` — the variance is `a / r ^ 2`;
* `TauCeti.Probability.integrable_exp_mul_id_gammaMeasure` and
  `TauCeti.Probability.not_integrable_exp_mul_id_gammaMeasure` —
  the exponential moment of rate `t` exists exactly when `t < r`, recorded as an equality of sets
  in `TauCeti.Probability.integrableExpSet_id_gammaMeasure`;
* `TauCeti.Probability.mgf_id_gammaMeasure` — the moment-generating function is `(1 - t / r) ^ (-a)`
  there;
* `TauCeti.Probability.cgf_id_gammaMeasure` — the cumulant-generating function is
  `-a * log (1 - t / r)`
  there, the real logarithm of the previous formula;
* `TauCeti.Probability.gammaMeasure_conv_gammaMeasure` — convolution at a common rate adds the shape
  parameters;
* `TauCeti.Probability.gammaMeasure_map_const_mul` — scaling by `c > 0` sends the rate `r` to
  `r / c`;
* the results in `ProbabilityTheory.HasLaw` with the same moment or transform name transfer the
  real-power and inverse moments, natural moments, mean, variance, exact exponential-moment
  criterion, MGF, and CGF to every random variable with a gamma law;
* `ProbabilityTheory.HasLaw.const_mul_gammaMeasure` — the corresponding transport theorem for a
  gamma random variable;
* `TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi` — the law is its density against
  Lebesgue
  measure on `Ioi 0`;
* `TauCeti.Probability.hasLaw_gammaMeasure_of_cgf_eq` — conversely, an almost surely nonnegative
  random variable whose cumulant-generating function on `(-∞, 0)` is `-a * log (1 - t / r)` has
  the gamma law of shape `a` and rate `r`;

The cumulative distribution function is computed in
`TauCeti/Probability/Distributions/Gamma/Cdf.lean`.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 1,
  2nd ed., Wiley, 1994, ch. 17.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped MeasureTheory Topology

namespace TauCeti.Probability

variable {a r : ℝ}

/-- A Gamma measure is sigma-finite for all parameter values. -/
instance (a r : ℝ) : SigmaFinite (gammaMeasure a r) := by
  rw [gammaMeasure]
  exact SigmaFinite.withDensity_of_ne_top' fun x ↦ by
    rw [gammaPDF_eq]
    exact ENNReal.ofReal_ne_top

/-! ### Reduction to the positive half-line -/

/-- A gamma measure is almost everywhere strictly positive, for all parameter values. -/
theorem ae_pos_gammaMeasure (a r : ℝ) :
    ∀ᵐ x ∂gammaMeasure a r, 0 < x := by
  rw [gammaMeasure, ae_withDensity_iff (Probability.measurable_gammaPDF a r)]
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx hpdf
  by_contra hxpos
  exact hpdf (gammaPDF_of_neg (lt_of_le_of_ne (le_of_not_gt hxpos) hx))

/-- The negative exponential of a nonnegative multiple of the reciprocal is integrable
against a gamma law with positive shape and rate. -/
theorem integrable_exp_neg_div_gammaMeasure (ha : 0 < a) (hr : 0 < r) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun u ↦ exp (-(c / u))) (gammaMeasure a r) := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  refine TauCeti.MeasureTheory.integrable_exp_neg_of_ae_nonneg (by fun_prop) ?_
  filter_upwards [ae_pos_gammaMeasure a r] with u hu
  exact div_nonneg hc hu.le

/-- The gamma law is its density against Lebesgue measure on the open positive half-line: the
density vanishes below the origin, and the origin itself is null. -/
theorem gammaMeasure_eq_withDensity_restrict_Ioi (a r : ℝ) :
    gammaMeasure a r = (volume.restrict (Ioi (0 : ℝ))).withDensity (gammaPDF a r) := by
  have hae : ∀ᵐ x ∂gammaMeasure a r, x ∈ Ioi (0 : ℝ) := ae_pos_gammaMeasure a r
  rw [← restrict_withDensity measurableSet_Ioi, ← gammaMeasure,
    Measure.restrict_eq_self_of_ae_mem hae]

/-- Almost every point of a product of two gamma laws lies in the open positive quadrant. -/
theorem ae_mem_prod_Ioi_gammaMeasure {b s : ℝ} :
    ∀ᵐ z ∂(gammaMeasure a r).prod (gammaMeasure b s), z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
  filter_upwards [ae_pos_gammaMeasure a r] with x hx
  filter_upwards [ae_pos_gammaMeasure b s] with y hy
  exact ⟨hx, hy⟩

/-- Off the negative half-line the gamma density is given by its closed formula. -/
@[simp]
theorem gammaPDFReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    gammaPDFReal a r x = r ^ a / Real.Gamma a * x ^ (a - 1) * exp (-(r * x)) := by
  rw [gammaPDFReal, ite_eq_left hx]

/-- The gamma law presented by its real-valued density. -/
theorem gammaMeasure_eq_withDensity_ofReal (a r : ℝ) :
    gammaMeasure a r = volume.withDensity fun x ↦ ENNReal.ofReal (gammaPDFReal a r x) :=
  (rfl)

/-- A Gamma measure has null singletons for all parameter values. -/
instance (a r : ℝ) : NullSingletonClass (gammaMeasure a r) := by
  rw [gammaMeasure_eq_withDensity_ofReal]
  infer_instance

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer.** A function is integrable against a gamma law with positive shape
and rate exactly when its density-weighted version is Lebesgue integrable. -/
theorem integrable_gammaMeasure_iff (ha : 0 < a) (hr : 0 < r) {g : ℝ → E} :
    Integrable g (gammaMeasure a r) ↔ Integrable fun x ↦ gammaPDFReal a r x • g x := by
  rw [gammaMeasure_eq_withDensity_ofReal]
  exact MeasureTheory.integrable_withDensity_ofReal_iff
    (ProbabilityTheory.measurable_gammaPDFReal a r).aemeasurable
    (ae_of_all _ (gammaPDFReal_nonneg ha hr))

/-- Integrability against the gamma law is integrability of the weighted integrand over
`(0, ∞)`. -/
theorem integrable_gammaMeasure_iff_integrableOn_Ioi (ha : 0 < a) (hr : 0 < r) (f : ℝ → E) :
    Integrable f (gammaMeasure a r) ↔
      IntegrableOn
        (fun x ↦ (r ^ a / Real.Gamma a * x ^ (a - 1) * exp (-(r * x))) • f x) (Ioi 0) := by
  have hpos : ∀ x ∈ Ioi (0 : ℝ), gammaPDFReal a r x • f x =
      (r ^ a / Real.Gamma a * x ^ (a - 1) * exp (-(r * x))) • f x := fun x hx ↦ by
    rw [gammaPDFReal_of_nonneg hx.le]
  have hneg : IntegrableOn (fun x ↦ gammaPDFReal a r x • f x) (Iio 0) := by
    refine integrableOn_zero.congr_fun (fun x hx ↦ ?_) measurableSet_Iio
    rw [gammaPDFReal, ite_eq_right (not_le.mpr hx), zero_smul]
  rw [integrable_gammaMeasure_iff ha hr, ← integrableOn_univ,
    ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union, integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨fun h ↦ h.2.congr_fun hpos measurableSet_Ioi,
    fun h ↦ ⟨hneg, h.congr_fun (fun x hx ↦ (hpos x hx).symm) measurableSet_Ioi⟩⟩

/-- **Integral transfer.** An integral against a gamma law with positive shape and rate is the
density-weighted Lebesgue integral. -/
theorem integral_gammaMeasure_eq (ha : 0 < a) (hr : 0 < r) (g : ℝ → E) :
    ∫ x, g x ∂gammaMeasure a r = ∫ x, gammaPDFReal a r x • g x := by
  rw [gammaMeasure_eq_withDensity_ofReal]
  exact MeasureTheory.integral_withDensity_ofReal
    (ProbabilityTheory.measurable_gammaPDFReal a r).aemeasurable
    (ae_of_all _ (gammaPDFReal_nonneg ha hr)) g

/-- An integral against the gamma law is the set integral of the weighted integrand over
`(0, ∞)`. -/
theorem integral_gammaMeasure_eq_integral_Ioi (ha : 0 < a) (hr : 0 < r) (f : ℝ → E) :
    ∫ x, f x ∂gammaMeasure a r =
      ∫ x in Ioi 0, (r ^ a / Real.Gamma a * x ^ (a - 1) * exp (-(r * x))) • f x := by
  have hcompl : ∀ x ∉ Ici (0 : ℝ), gammaPDFReal a r x • f x = 0 := by
    intro x hx
    rw [gammaPDFReal, ite_eq_right (by simpa using hx), zero_smul]
  rw [integral_gammaMeasure_eq ha hr,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Ici_eq_integral_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [gammaPDFReal_of_nonneg hx.le]

end Transfer

/-- A constant multiple of Euler's Gamma integral, in quotient form. -/
private lemma integral_const_mul_gammaKernel (C s b : ℝ) (hs : 0 < s) (hb : 0 < b) :
    ∫ x in Ioi 0, C * (x ^ (s - 1) * exp (-(b * x))) = C * Real.Gamma s / b ^ s := by
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs hb, one_div,
    Real.inv_rpow hb.le, div_eq_mul_inv]
  ring

/-! ### Raw moments, mean and variance -/

/-- Multiplying a Gamma density by a real power shifts its shape by that exponent. -/
private lemma gammaWeight_mul_rpow (q : ℝ) {x : ℝ} (hx : 0 < x) :
    r ^ a / Real.Gamma a * x ^ (a - 1) * exp (-(r * x)) * x ^ q =
      r ^ a / Real.Gamma a * (x ^ (a + q - 1) * exp (-(r * x))) := by
  have hpow : x ^ (a - 1) * x ^ q = x ^ (a + q - 1) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  calc
    r ^ a / Real.Gamma a * x ^ (a - 1) * exp (-(r * x)) * x ^ q =
        r ^ a / Real.Gamma a * (x ^ (a - 1) * x ^ q * exp (-(r * x))) := by ring
    _ = r ^ a / Real.Gamma a * (x ^ (a + q - 1) * exp (-(r * x))) := by rw [hpow]

/-- A real power is integrable under a Gamma law exactly when its exponent is greater than the
negative shape parameter. -/
@[simp]
theorem integrable_rpow_gammaMeasure_iff (ha : 0 < a) (hr : 0 < r) (q : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ q) (gammaMeasure a r) ↔ -a < q := by
  rw [integrable_gammaMeasure_iff_integrableOn_Ioi ha hr]
  simp only [smul_eq_mul]
  constructor
  · intro hint
    by_contra hq
    have hsmall := hint.mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0)
    have hscaled : IntegrableOn
        (fun x : ℝ ↦ (r ^ a / Real.Gamma a * exp (-r)) * x ^ (a + q - 1))
        (Ioo 0 1) := by
      refine Integrable.mono' hsmall (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hexp : exp (-r) ≤ exp (-(r * x)) :=
        Real.exp_le_exp.mpr (by nlinarith [hx.2, hr])
      have hxpow : 0 ≤ x ^ (a + q - 1) := Real.rpow_nonneg hx.1.le _
      rw [gammaWeight_mul_rpow q hx.1]
      have hconst : 0 ≤ r ^ a / Real.Gamma a := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hconst
        (Real.exp_pos _).le) hxpow)]
      calc
        (r ^ a / Real.Gamma a * exp (-r)) * x ^ (a + q - 1) =
            (r ^ a / Real.Gamma a * x ^ (a + q - 1)) * exp (-r) := by ring
        _ ≤ (r ^ a / Real.Gamma a * x ^ (a + q - 1)) * exp (-(r * x)) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hconst hxpow)
        _ = r ^ a / Real.Gamma a * (x ^ (a + q - 1) * exp (-(r * x))) := by ring
    have hunit : IsUnit (r ^ a / Real.Gamma a * exp (-r)) :=
      isUnit_iff_ne_zero.mpr (mul_ne_zero (div_ne_zero (Real.rpow_pos_of_pos hr _).ne'
        (Real.Gamma_pos_of_pos ha).ne') (Real.exp_ne_zero _))
    have hpow : IntegrableOn (fun x : ℝ ↦ x ^ (a + q - 1)) (Ioo 0 1) := by
      simpa only [IntegrableOn, integrable_const_mul_iff hunit] using hscaled
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at hpow
    linarith
  · intro hq
    have haq : -1 < a + q - 1 := by linarith
    refine IntegrableOn.congr_fun ?_ (fun x hx ↦ (gammaWeight_mul_rpow q hx).symm)
      measurableSet_Ioi
    have hkernel : IntegrableOn
        (fun x : ℝ ↦ x ^ (a + q - 1) * exp (-(r * x))) (Ioi 0) := by
      simpa only [Real.rpow_one, neg_mul] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ))
          (s := a + q - 1) (b := r) haq one_pos hr)
    exact hkernel.const_mul _

/-- The `q`-th real-power moment of a Gamma law, on its exact integrability domain. -/
theorem integral_rpow_gammaMeasure (ha : 0 < a) (hr : 0 < r) (hq : -a < q) :
    ∫ x : ℝ, x ^ q ∂gammaMeasure a r =
      r ^ (-q) * Real.Gamma (a + q) / Real.Gamma a := by
  have haq : 0 < a + q := by linarith
  rw [integral_gammaMeasure_eq_integral_Ioi ha hr]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ gammaWeight_mul_rpow q hx),
    integral_const_mul_gammaKernel _ _ _ haq hr, Real.rpow_add hr, Real.rpow_neg hr.le]
  field_simp [Real.Gamma_ne_zero, (Real.rpow_pos_of_pos hr a).ne',
    (Real.rpow_pos_of_pos hr q).ne']

/-- The `n`th raw moment of a gamma law with positive shape and rate. -/
@[simp]
theorem integral_pow_gammaMeasure (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    ∫ x, x ^ n ∂gammaMeasure a r = Real.Gamma (a + n) / (Real.Gamma a * r ^ n) := by
  have h := integral_rpow_gammaMeasure ha hr (q := (n : ℝ)) (by
    linarith)
  simp only [Real.rpow_natCast] at h
  rw [h, Real.rpow_neg hr.le, Real.rpow_natCast]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (pow_pos hr n).ne']

private lemma inv_pow_ae_eq_rpow_neg_gammaMeasure (n : ℕ) :
    (fun x : ℝ ↦ (x ^ n)⁻¹) =ᵐ[gammaMeasure a r] fun x ↦ x ^ (-(n : ℝ)) := by
  filter_upwards [ae_pos_gammaMeasure a r] with x hx
  rw [← Real.rpow_natCast, ← Real.rpow_neg hx.le]

/-- The `n`th inverse power is integrable under a Gamma law exactly when `n` is below the
shape. -/
@[simp]
theorem integrable_inv_pow_gammaMeasure_iff (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    Integrable (fun x : ℝ ↦ (x ^ n)⁻¹) (gammaMeasure a r) ↔ (n : ℝ) < a := by
  rw [integrable_congr (inv_pow_ae_eq_rpow_neg_gammaMeasure n),
    integrable_rpow_gammaMeasure_iff ha hr]
  constructor <;> intro h <;> linarith

/-- The `n`th inverse moment of a Gamma law, when `n` is below the shape. -/
@[simp]
theorem integral_inv_pow_gammaMeasure (hr : 0 < r) (n : ℕ)
    (hn : (n : ℝ) < a) :
    ∫ x, (x ^ n)⁻¹ ∂gammaMeasure a r = r ^ n * Real.Gamma (a - n) / Real.Gamma a := by
  have ha : 0 < a := lt_of_le_of_lt (Nat.cast_nonneg n) hn
  rw [integral_congr_ae (inv_pow_ae_eq_rpow_neg_gammaMeasure n),
    integral_rpow_gammaMeasure ha hr (q := -(n : ℝ)) (by linarith)]
  simp only [neg_neg, Real.rpow_natCast, sub_eq_add_neg]

/-- The mean of a gamma law with positive shape and rate is `a / r`. -/
@[simp]
theorem integral_id_gammaMeasure (ha : 0 < a) (hr : 0 < r) :
    ∫ x, x ∂gammaMeasure a r = a / r := by
  have h := integral_pow_gammaMeasure ha hr 1
  simp only [pow_one, Nat.cast_one] at h
  rw [h, Real.Gamma_add_one ha.ne']
  field_simp [(Real.Gamma_pos_of_pos ha).ne']

/-- The second raw moment of a gamma law with positive shape and rate is `a * (a + 1) / r ^ 2`. -/
@[simp high]
theorem integral_sq_gammaMeasure (ha : 0 < a) (hr : 0 < r) :
    ∫ x, x ^ 2 ∂gammaMeasure a r = a * (a + 1) / r ^ 2 := by
  have hGa := (Real.Gamma_pos_of_pos ha).ne'
  have h := integral_pow_gammaMeasure ha hr 2
  have hGamma_arg : a + 2 = a + 1 + 1 := by ring
  norm_num only [Nat.cast_ofNat] at h
  rw [h, hGamma_arg, Real.Gamma_add_one (by positivity : a + 1 ≠ 0),
    Real.Gamma_add_one ha.ne']
  field_simp

/-! ### Exponential moments -/

/-- Multiplying the gamma integrand by `exp (t * x)` shifts the rate from `r` to `r - t`. -/
private lemma gammaWeight_mul_exp (a r t x : ℝ) :
    r ^ a / Real.Gamma a * x ^ (a - 1) * exp (-(r * x)) * exp (t * x) =
      r ^ a / Real.Gamma a * (x ^ (a - 1) * exp (-((r - t) * x))) := by
  have hexponent : -(r * x) + t * x = -((r - t) * x) := by ring
  rw [mul_assoc, ← Real.exp_add, hexponent]
  ring

/-- Below the rate of a gamma law, its exponential moments exist. -/
theorem integrable_exp_mul_id_gammaMeasure (ha : 0 < a) (hr : 0 < r) {t : ℝ} (ht : t < r) :
    Integrable (fun x ↦ exp (t * x)) (gammaMeasure a r) := by
  rw [integrable_gammaMeasure_iff_integrableOn_Ioi ha hr]
  simp only [smul_eq_mul]
  refine IntegrableOn.congr_fun ?_ (fun x _ ↦ (gammaWeight_mul_exp a r t x).symm)
    measurableSet_Ioi
  have h : IntegrableOn (fun x : ℝ ↦ x ^ (a - 1) * exp (-((r - t) * x))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : ℝ)) (s := a - 1) (b := r - t)
      (by linarith : (-1 : ℝ) < a - 1) one_pos (sub_pos.mpr ht)
  exact h.const_mul _

/-- Every natural power is integrable under a gamma law with positive shape and rate. -/
theorem integrable_pow_gammaMeasure (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    Integrable (fun x ↦ x ^ n) (gammaMeasure a r) :=
  integrable_pow_of_integrable_exp_mul (by positivity : (r / 2 : ℝ) ≠ 0)
    (integrable_exp_mul_id_gammaMeasure ha hr (by linarith : r / 2 < r))
    (integrable_exp_mul_id_gammaMeasure ha hr (by linarith : -(r / 2) < r)) n

/-- The identity function belongs to `L²` of a gamma law with positive shape and rate. -/
theorem memLp_id_gammaMeasure (ha : 0 < a) (hr : 0 < r) :
    MemLp id 2 (gammaMeasure a r) :=
  (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).2
    (by simpa using integrable_pow_gammaMeasure ha hr 2)

/-- At or above the rate of a gamma law, its exponential moments do not exist. -/
theorem not_integrable_exp_mul_id_gammaMeasure (ha : 0 < a) (hr : 0 < r) {t : ℝ} (ht : r ≤ t) :
    ¬ Integrable (fun x ↦ exp (t * x)) (gammaMeasure a r) := by
  have hC : (0 : ℝ) < r ^ a / Real.Gamma a := by positivity
  rw [integrable_gammaMeasure_iff_integrableOn_Ioi ha hr]
  simp only [smul_eq_mul]
  intro h
  have hmono : IntegrableOn (fun x : ℝ ↦ r ^ a / Real.Gamma a * x ^ (a - 1)) (Ioi 1) := by
    have h1 : IntegrableOn
        (fun x ↦ r ^ a / Real.Gamma a * x ^ (a - 1) * exp (-(r * x)) * exp (t * x)) (Ioi 1) :=
      h.mono_set (Ioi_subset_Ioi zero_le_one)
    refine Integrable.mono h1 (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hexp : (1 : ℝ) ≤ exp (-(r * x)) * exp (t * x) := by
      rw [← Real.exp_add]
      simpa using Real.exp_le_exp.mpr (by nlinarith : (0 : ℝ) ≤ -(r * x) + t * x)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc r ^ a / Real.Gamma a * x ^ (a - 1)
        = r ^ a / Real.Gamma a * x ^ (a - 1) * 1 := by ring
      _ ≤ r ^ a / Real.Gamma a * x ^ (a - 1) * (exp (-(r * x)) * exp (t * x)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = r ^ a / Real.Gamma a * x ^ (a - 1) * exp (-(r * x)) * exp (t * x) := by ring
  have hfinal : IntegrableOn (fun x : ℝ ↦ x ^ (a - 1)) (Ioi 1) := by
    have hscaled := hmono.const_mul (r ^ a / Real.Gamma a)⁻¹
    refine IntegrableOn.congr_fun hscaled (fun x _ ↦ ?_) measurableSet_Ioi
    rw [inv_mul_cancel_left₀ hC.ne']
  rw [integrableOn_Ioi_rpow_iff one_pos] at hfinal
  linarith

/-- The exponential moments of a gamma law of rate `r` are exactly those of rate `t < r`. -/
@[simp]
theorem integrableExpSet_id_gammaMeasure (ha : 0 < a) (hr : 0 < r) :
    integrableExpSet id (gammaMeasure a r) = Iio r := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq, mem_Iio]
  refine ⟨fun h ↦ ?_, integrable_exp_mul_id_gammaMeasure ha hr⟩
  by_contra hc
  exact not_integrable_exp_mul_id_gammaMeasure ha hr (not_lt.mp hc) h

/-- The moment-generating function of a gamma law on the half-line where its exponential moment
is integrable, namely `t < r`. -/
@[simp]
theorem mgf_id_gammaMeasure (ha : 0 < a) (hr : 0 < r) {t : ℝ} (ht : t < r) :
    mgf id (gammaMeasure a r) t = (1 - t / r) ^ (-a) := by
  have hrt : 0 < r - t := sub_pos.mpr ht
  have hGa := (Real.Gamma_pos_of_pos ha).ne'
  have hra := (Real.rpow_pos_of_pos hr a).ne'
  have hrta := (Real.rpow_pos_of_pos hrt a).ne'
  have hone_sub : (1 : ℝ) - t / r = (r - t) / r := by field_simp
  rw [mgf]
  simp only [id_eq]
  rw [integral_gammaMeasure_eq_integral_Ioi ha hr]
  -- In this real-valued specialization, scalar multiplication is ordinary multiplication.
  change (∫ x in Ioi 0,
    (r ^ a / Real.Gamma a * x ^ (a - 1) * exp (-(r * x))) * exp (t * x)) = _
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ gammaWeight_mul_exp a r t x),
    integral_const_mul_gammaKernel _ _ _ ha hrt, hone_sub,
    Real.rpow_neg (by positivity), Real.div_rpow hrt.le hr.le]
  field_simp

/-- The cumulant-generating function of a gamma law on the half-line where its exponential moment
is integrable, namely `t < r`. It is the real logarithm of
`TauCeti.Probability.mgf_id_gammaMeasure`. -/
@[simp]
theorem cgf_id_gammaMeasure (ha : 0 < a) (hr : 0 < r) {t : ℝ} (ht : t < r) :
    cgf id (gammaMeasure a r) t = -a * Real.log (1 - t / r) := by
  have h : (0 : ℝ) < 1 - t / r := by
    rw [sub_pos, div_lt_one hr]
    exact ht
  rw [cgf, mgf_id_gammaMeasure ha hr ht, Real.log_rpow h]

/-- The variance of a gamma law with positive shape and rate is `a / r ^ 2`. -/
@[simp]
theorem variance_id_gammaMeasure (ha : 0 < a) (hr : 0 < r) :
    variance id (gammaMeasure a r) = a / r ^ 2 := by
  have _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  rw [variance_eq_sub (memLp_id_gammaMeasure ha hr)]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_sq_gammaMeasure ha hr, integral_id_gammaMeasure ha hr]
  field_simp
  ring

/-! ### Convolution -/

/-- The convolution of two gamma laws with a common positive rate is a gamma law whose shape is
the sum of the two positive shapes. -/
@[simp]
theorem gammaMeasure_conv_gammaMeasure {b : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    gammaMeasure a r ∗ gammaMeasure b r = gammaMeasure (a + b) r := by
  have hab : 0 < a + b := add_pos ha hb
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  let _ := isProbabilityMeasure_gammaMeasure hb hr
  let _ := isProbabilityMeasure_gammaMeasure hab hr
  have hmgf : mgf id (gammaMeasure (a + b) r) =ᶠ[𝓝 0]
      mgf id (gammaMeasure a r ∗ gammaMeasure b r) := by
    rw [mgf_id_conv]
    filter_upwards [Iio_mem_nhds hr] with t ht
    simp only [Pi.mul_apply]
    rw [mgf_id_gammaMeasure hab hr ht, mgf_id_gammaMeasure ha hr ht,
      mgf_id_gammaMeasure hb hr ht, ← Real.rpow_add]
    · congr 1
      ring
    · rw [sub_pos, div_lt_one hr]
      exact ht
  refine (Measure.ext_of_mgf ?_ hmgf).symm
  rw [integrableExpSet_id_gammaMeasure hab hr]
  simpa using hr

/-! ### Scaling -/

/-- Scaling a gamma density by `c > 0` divides its rate by `c`: the two densities differ by the
Jacobian factor `c`. -/
private lemma ofReal_mul_gammaPDF_const_mul {c : ℝ} (hc : 0 < c) (x : ℝ) :
    ENNReal.ofReal c * gammaPDF a (r / c) (c * x) = gammaPDF a r x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg (by positivity : (0 : ℝ) ≤ c * x),
      ← ENNReal.ofReal_mul hc.le]
    congr 1
    by_cases hGa : Real.Gamma a = 0
    · simp [hGa]
    have hca := (Real.rpow_pos_of_pos hc a).ne'
    have hrate : r / c * (c * x) = r * x := by field_simp
    rw [Real.mul_rpow hc.le hx, Real.div_rpow_of_nonneg_right hc.le r a,
      hrate, Real.rpow_sub hc a 1, Real.rpow_one]
    field_simp
  · rw [gammaPDF_of_neg hx, gammaPDF_of_neg (mul_neg_of_pos_of_neg hc hx), mul_zero]

/-- Scaling a gamma variable by `c > 0` divides its rate by `c`. -/
@[simp]
theorem gammaMeasure_map_const_mul {c : ℝ} (hc : 0 < c) :
    (gammaMeasure a r).map (c * ·) = gammaMeasure a (r / c) := by
  have hT : Measurable fun x : ℝ ↦ c * x := measurable_const_mul c
  ext s hs
  rw [Measure.map_apply hT hs, gammaMeasure, gammaMeasure, withDensity_apply _ (hT hs),
    withDensity_apply _ hs]
  calc ∫⁻ x in (c * ·) ⁻¹' s, gammaPDF a r x
      = ∫⁻ x in (c * ·) ⁻¹' s, ENNReal.ofReal c * gammaPDF a (r / c) (c * x) := by
        simp_rw [ofReal_mul_gammaPDF_const_mul hc]
    _ = ENNReal.ofReal c * ∫⁻ x in (c * ·) ⁻¹' s, gammaPDF a (r / c) (c * x) :=
        lintegral_const_mul _ ((Probability.measurable_gammaPDF a (r / c)).comp hT)
    _ = ENNReal.ofReal c * ∫⁻ y in s, gammaPDF a (r / c) y ∂(volume.map (c * ·)) := by
        rw [setLIntegral_map hs (Probability.measurable_gammaPDF a (r / c)) hT]
    _ = ∫⁻ y in s, gammaPDF a (r / c) y := by
        rw [Real.map_volume_mul_left hc.ne', setLIntegral_smul_measure, smul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_mul hc.le, abs_of_pos (inv_pos.mpr hc), mul_inv_cancel₀ hc.ne',
          ENNReal.ofReal_one, one_mul]

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open MeasureTheory TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {a r : ℝ}

/-- A real power of a gamma random variable is integrable exactly when its exponent is greater
than the negative shape parameter. -/
theorem integrable_rpow_gammaMeasure_iff (hX : HasLaw X (gammaMeasure a r) P)
    (ha : 0 < a) (hr : 0 < r) (q : ℝ) : Integrable (fun ω ↦ X ω ^ q) P ↔ -a < q := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ x ^ q) (by fun_prop)).trans
      (TauCeti.Probability.integrable_rpow_gammaMeasure_iff ha hr q)

/-- The real-power moment of a gamma random variable, on its exact integrability domain. -/
theorem integral_rpow_gammaMeasure (hX : HasLaw X (gammaMeasure a r) P)
    (ha : 0 < a) (hr : 0 < r) {q : ℝ} (hq : -a < q) :
    ∫ ω, X ω ^ q ∂P = r ^ (-q) * Real.Gamma (a + q) / Real.Gamma a := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ q), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_rpow_gammaMeasure ha hr hq]

/-- Every natural power of a gamma random variable with positive shape and rate is integrable. -/
theorem integrable_pow_gammaMeasure (hX : HasLaw X (gammaMeasure a r) P)
    (ha : 0 < a) (hr : 0 < r) (n : ℕ) : Integrable (fun ω ↦ X ω ^ n) P :=
  hX.integrable_fun_comp (TauCeti.Probability.integrable_pow_gammaMeasure ha hr n)

/-- The natural raw moments of a gamma random variable. -/
theorem integral_pow_gammaMeasure (hX : HasLaw X (gammaMeasure a r) P)
    (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    ∫ ω, X ω ^ n ∂P = Real.Gamma (a + n) / (Real.Gamma a * r ^ n) := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ n), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_pow_gammaMeasure ha hr]

/-- An inverse natural power of a gamma random variable is integrable exactly when its exponent
is below the shape parameter. -/
theorem integrable_inv_pow_gammaMeasure_iff (hX : HasLaw X (gammaMeasure a r) P)
    (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    Integrable (fun ω ↦ (X ω ^ n)⁻¹) P ↔ (n : ℝ) < a := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ (x ^ n)⁻¹) (by fun_prop)).trans
      (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff ha hr n)

/-- The inverse natural moments of a gamma random variable below the shape parameter. -/
theorem integral_inv_pow_gammaMeasure (hX : HasLaw X (gammaMeasure a r) P)
    (hr : 0 < r) (n : ℕ) (hn : (n : ℝ) < a) :
    ∫ ω, (X ω ^ n)⁻¹ ∂P = r ^ n * Real.Gamma (a - n) / Real.Gamma a := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ (x ^ n)⁻¹), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_inv_pow_gammaMeasure hr n hn]

/-- The expectation of a gamma random variable is its shape divided by its rate. -/
theorem integral_gammaMeasure (hX : HasLaw X (gammaMeasure a r) P)
    (ha : 0 < a) (hr : 0 < r) : ∫ ω, X ω ∂P = a / r := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_gammaMeasure ha hr]

/-- The variance of a gamma random variable is its shape divided by the square of its rate. -/
theorem variance_gammaMeasure (hX : HasLaw X (gammaMeasure a r) P)
    (ha : 0 < a) (hr : 0 < r) : variance X P = a / r ^ 2 := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_gammaMeasure ha hr]

/-- A gamma random variable has an exponential moment of rate `t` exactly when `t` is below its
rate parameter. -/
theorem integrable_exp_mul_gammaMeasure_iff (hX : HasLaw X (gammaMeasure a r) P)
    (ha : 0 < a) (hr : 0 < r) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P ↔ t < r := by
  simpa only [Function.comp_def] using
    (hX.integrable_comp_iff (f := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop)).trans
      ⟨fun hint ↦ lt_of_not_ge fun ht ↦
          TauCeti.Probability.not_integrable_exp_mul_id_gammaMeasure ha hr ht hint,
        TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha hr⟩

/-- The exponential-integrability domain of a gamma random variable is the interval below its
rate parameter. -/
theorem integrableExpSet_gammaMeasure (hX : HasLaw X (gammaMeasure a r) P)
    (ha : 0 < a) (hr : 0 < r) : integrableExpSet X P = Set.Iio r := by
  ext t
  simpa only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_Iio] using
    hX.integrable_exp_mul_gammaMeasure_iff ha hr t

/-- The moment-generating function of a gamma random variable on its integrability domain. -/
theorem mgf_gammaMeasure (hX : HasLaw X (gammaMeasure a r) P)
    (ha : 0 < a) (hr : 0 < r) {t : ℝ} (ht : t < r) :
    mgf X P t = (1 - t / r) ^ (-a) := by
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq,
    TauCeti.Probability.mgf_id_gammaMeasure ha hr ht]

/-- The cumulant-generating function of a gamma random variable on its integrability domain. -/
theorem cgf_gammaMeasure (hX : HasLaw X (gammaMeasure a r) P)
    (ha : 0 < a) (hr : 0 < r) {t : ℝ} (ht : t < r) :
    cgf X P t = -a * Real.log (1 - t / r) := by
  have h : (0 : ℝ) < 1 - t / r := by
    rw [sub_pos, div_lt_one hr]
    exact ht
  rw [cgf, hX.mgf_gammaMeasure ha hr ht, Real.log_rpow h]

/-- Multiplying a gamma random variable by a positive constant divides its rate by that
constant. -/
theorem const_mul_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a r c : ℝ} (hX : HasLaw X (gammaMeasure a r) P) (hc : 0 < c) :
    HasLaw (fun ω ↦ c * X ω) (gammaMeasure a (r / c)) P := by
  rw [← gammaMeasure_map_const_mul hc]
  exact (hasLaw_map (measurable_const_mul c).aemeasurable).fun_comp hX

end ProbabilityTheory.HasLaw

namespace TauCeti.Probability

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
  {a r : ℝ}

/-- **Identification from the cumulant-generating function.** An almost surely nonnegative random
variable whose cumulant-generating function on `(-∞, 0)` is `t ↦ -a log (1 - t / r)` has the gamma
law of shape `a` and rate `r`: a finite measure on `[0, ∞)` is determined by its
moment-generating function on `(-∞, 0)` (`TauCeti.Measure.ext_of_mgf_eqOn_Iio`). -/
theorem hasLaw_gammaMeasure_of_cgf_eq (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (ha : 0 < a) (hr : 0 < r) (h : ∀ t < 0, cgf X P t = -a * Real.log (1 - t / r)) :
    HasLaw X (gammaMeasure a r) P := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  refine ⟨hX, Measure.ext_of_mgf_eqOn_Iio ((ae_map_iff hX measurableSet_Ici).2 hX0)
    ((ae_pos_gammaMeasure a r).mono fun _ hx ↦ hx.le) fun t (ht : t < 0) ↦ ?_⟩
  rw [mgf_id_map hX, ← exp_cgf (integrable_exp_mul_of_ge t 0 ht.le hX hX0),
    ← exp_cgf (X := id) (integrable_exp_mul_id_gammaMeasure ha hr (ht.trans hr)), h t ht,
    cgf_id_gammaMeasure ha hr (ht.trans hr)]

end TauCeti.Probability
