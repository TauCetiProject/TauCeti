/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Elementary theory of the beta distribution

This file develops the elementary moment theory of Mathlib's beta distribution. For positive
shape parameters it computes mixed real-power moments, including their sharp integrability
criterion, and obtains the natural moments, mean, and variance as special cases. It also records
that the beta law is carried by `[0, 1]`, so every exponential moment exists.

## Main results

* `TauCeti.Probability.betaPDFReal_nonneg` — nonnegativity of the density;
* `TauCeti.Probability.betaPDF_nat_add_one_eq` — the factorial formula at positive integer shapes;
* `TauCeti.Probability.integrable_betaMeasure_iff` and `TauCeti.Probability.integral_betaMeasure_eq`
  — integrability and
  integration against the beta law, transferred to the real density;
* `TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul` — the same integral as the
  reciprocal beta value times the integral of the unnormalized kernel;
* `TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo` — the law is its density against
  Lebesgue
  measure on the open unit interval;
* `TauCeti.Probability.ae_mem_Ioo_map_projIcc_betaMeasure` — pushing a beta law onto `[0, 1]` via
  `Set.projIcc` gives a measure concentrated on `(0, 1)`;
* `TauCeti.Probability.support_betaMeasure` — the exact topological support at positive shapes;
* `TauCeti.Probability.isOpenPosMeasure_map_projIcc_betaMeasure` — pushing a beta law with
  positive shapes onto `[0, 1]` via `Set.projIcc` gives a measure positive on every nonempty open
  set;
* `TauCeti.Probability.integrable_pow_betaMeasure` and
  `TauCeti.Probability.integrable_pow_abs_betaMeasure` — integrability of natural powers;
* `TauCeti.Probability.withDensity_rpow_mul_one_sub_rpow_betaMeasure` — without normalizing,
  weighting `Beta(a, b)` by `x ^ q * (1 - x) ^ r` gives `B(a + q, b + r) / B(a, b)` times
  `Beta(a + q, b + r)` whenever `0 < a + q` and `0 < b + r`. With `q = k` and `r = n - k` for
  natural `k ≤ n` this is a beta prior times a binomial likelihood, up to the factor `C(n, k)`;
* `TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff` — the exact integrability
  criterion for mixed real powers;
* `TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure` — the mixed real-power moments
  as a quotient of beta values;
* `TauCeti.Probability.betaMeasure_zero_left` and `TauCeti.Probability.betaMeasure_zero_right` —
  at a zero shape the totalized beta law is the zero measure;
* `TauCeti.Probability.betaMeasure_one_right_of_nonpos` — with second shape one, the law
  vanishes for any nonpositive first shape;
* `TauCeti.Probability.integrable_rpow_betaMeasure_iff` and
  `TauCeti.Probability.integral_rpow_betaMeasure` — the real moments `E[X ^ s]`, finite exactly
  when `0 < α + s`, as a quotient of Gamma values;
* `TauCeti.Probability.integral_pow_betaMeasure` — the natural raw moments as a quotient of Gamma
  values;
* `TauCeti.Probability.integral_id_betaMeasure` — the mean is `α / (α + β)`;
* `TauCeti.Probability.variance_id_betaMeasure` — the variance is
  `α * β / ((α + β) ^ 2 * (α + β + 1))`;
* `TauCeti.Probability.integrableExpSet_id_betaMeasure` — every exponential moment exists.
* the results in `ProbabilityTheory.HasLaw` with the same moment names transfer mixed real-power
  moments, natural moments, the mean, variance, and exponential integrability to random variables
  with a beta law.

The moment calculation rewrites the density integral as Euler's beta integral — the real-valued
`TauCeti.integral_rpow_mul_one_sub_rpow`, proved in
`TauCeti/Analysis/SpecialFunctions/Beta/Basic.lean` — and then uses the Gamma quotient.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2,
  2nd ed., Wiley, 1995.
-/

public section

namespace TauCeti.Probability

open _root_.MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-- For positive shape parameters the beta density is nonnegative: it vanishes off the open unit
interval, and on it the normalizing constant `ProbabilityTheory.beta α β` is positive. -/
theorem betaPDFReal_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    0 ≤ betaPDFReal α β x := by
  rw [betaPDFReal]
  split_ifs with hx
  · exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr (beta_pos hα hβ).le)
      (Real.rpow_nonneg hx.1.le _))
      (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
  · exact le_rfl

/-- On the open unit interval, the beta density with shapes `a + 1` and `b + 1` is
`(a + b + 1)! / (a! b!)` times `x ^ a * (1 - x) ^ b`. -/
theorem betaPDF_nat_add_one_eq {a b : ℕ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaPDF ((a : ℝ) + 1) ((b : ℝ) + 1) x =
      ENNReal.ofReal (((a + b + 1).factorial : ℝ) / (a.factorial * b.factorial) *
        x ^ a * (1 - x) ^ b) := by
  have hsum : (a : ℝ) + 1 + ((b : ℝ) + 1) = ((a + b + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  simp only [betaPDF_of_pos_lt_one hx.1 hx.2, beta, hsum, Real.Gamma_nat_eq_factorial,
    one_div_div, add_sub_cancel_right, Real.rpow_natCast]

/-- The beta law presented by its real-valued density. -/
theorem betaMeasure_eq_withDensity_ofReal (α β : ℝ) :
    betaMeasure α β = volume.withDensity fun x ↦ ENNReal.ofReal (betaPDFReal α β x) :=
  (rfl)

/-- The totalized beta law is σ-finite for all shape parameters: it has a finite density with
respect to Lebesgue measure, even when its total mass is infinite. -/
instance sigmaFinite_betaMeasure (α β : ℝ) : SigmaFinite (betaMeasure α β) := by
  rw [betaMeasure_eq_withDensity_ofReal]
  infer_instance

/-- At first shape zero the beta density vanishes identically: `Real.Gamma 0 = 0`, so the
normalizing factor `1 / ProbabilityTheory.beta 0 β` is zero. -/
@[simp]
theorem betaPDFReal_zero_left (β x : ℝ) : betaPDFReal 0 β x = 0 := by
  simp [betaPDFReal, ProbabilityTheory.beta]

/-- At first shape zero the extended beta density vanishes identically. -/
@[simp]
theorem betaPDF_zero_left (β x : ℝ) : betaPDF 0 β x = 0 := by
  simp [betaPDF]

/-- At first shape zero the totalized beta measure is the zero measure, not a point mass. -/
@[simp]
theorem betaMeasure_zero_left (β : ℝ) : betaMeasure 0 β = 0 := by
  have h : betaPDF 0 β = 0 := funext (betaPDF_zero_left β)
  rw [betaMeasure, h, withDensity_zero]

/-- At second shape zero the real beta density vanishes identically, because the
normalizing factor `1 / ProbabilityTheory.beta α 0` is zero. -/
@[simp]
theorem betaPDFReal_zero_right (α x : ℝ) : betaPDFReal α 0 x = 0 := by
  simp [betaPDFReal, ProbabilityTheory.beta]

/-- At second shape zero the extended beta density vanishes identically. -/
@[simp]
theorem betaPDF_zero_right (α x : ℝ) : betaPDF α 0 x = 0 := by
  simp [betaPDF]

/-- At second shape zero the totalized beta measure is the zero measure, not a point mass. -/
@[simp]
theorem betaMeasure_zero_right (α : ℝ) : betaMeasure α 0 = 0 := by
  have h : betaPDF α 0 = 0 := funext (betaPDF_zero_right α)
  rw [betaMeasure, h, withDensity_zero]

/-- The totalized power-function law is zero at every nonpositive shape. Away from poles
the normalizing factor is the shape itself, and the nonnegative density clips it to zero. -/
theorem betaMeasure_one_right_of_nonpos {a : ℝ} (ha : a ≤ 0) : betaMeasure a 1 = 0 := by
  rcases ha.eq_or_lt with rfl | ha
  · exact betaMeasure_zero_left _
  have hc : 1 / ProbabilityTheory.beta a 1 ≤ 0 := by
    rw [one_div, ProbabilityTheory.beta, Real.Gamma_one, mul_one, Real.Gamma_add_one ha.ne,
      inv_div]
    rcases eq_or_ne (Real.Gamma a) 0 with h | h
    · simp [h]
    rw [mul_div_cancel_right₀ _ h]
    exact ha.le
  have h : betaPDF a 1 = 0 := by
    ext x
    change ENNReal.ofReal (betaPDFReal a 1 x) = 0
    apply ENNReal.ofReal_eq_zero.mpr
    rw [betaPDFReal]
    split_ifs with hx
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hx.1.le _))
        (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
    · exact le_rfl
  rw [betaMeasure, h, withDensity_zero]

/-- Raising the first shape by one multiplies the beta density by `x * (α + β) / α`. -/
theorem betaPDFReal_add_one_left {α β : ℝ} (hα : α ≠ 0) (hαβ : α + β ≠ 0) (x : ℝ) :
    betaPDFReal (α + 1) β x = x * ((α + β) / α) * betaPDFReal α β x := by
  unfold betaPDFReal
  split_ifs with hx
  · rw [beta_add_one_left hα hαβ, add_sub_cancel_right, Real.rpow_sub_one hx.1.ne', one_div,
      mul_inv, inv_div]
    field_simp
    rw [mul_right_comm _ x, mul_div_mul_right _ _ hx.1.ne']
  · simp

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer.** A function is integrable against a beta law with positive shape
parameters exactly when its density-weighted version is Lebesgue integrable. -/
theorem integrable_betaMeasure_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {g : ℝ → E} :
    Integrable g (betaMeasure α β) ↔ Integrable fun x ↦ betaPDFReal α β x • g x := by
  rw [betaMeasure_eq_withDensity_ofReal]
  exact MeasureTheory.integrable_withDensity_ofReal_iff (measurable_betaPDFReal α β).aemeasurable
    (ae_of_all _ (betaPDFReal_nonneg hα hβ))

/-- **Integral transfer.** An integral against a beta law with positive shape parameters is the
density-weighted Lebesgue integral. -/
theorem integral_betaMeasure_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (g : ℝ → E) :
    ∫ x, g x ∂betaMeasure α β = ∫ x, betaPDFReal α β x • g x := by
  rw [betaMeasure_eq_withDensity_ofReal]
  exact MeasureTheory.integral_withDensity_ofReal (measurable_betaPDFReal α β).aemeasurable
    (ae_of_all _ (betaPDFReal_nonneg hα hβ)) g

/-- **Integral transfer, kernel form.** An integral against a beta law with positive shape
parameters is the reciprocal of the beta function times the integral of the unnormalized kernel
over the open unit interval. -/
theorem integral_betaMeasure_eq_one_div_beta_smul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : ℝ → E) :
    ∫ x, f x ∂betaMeasure a b =
      (1 / beta a b) • ∫ x in Ioo (0 : ℝ) 1, (x ^ (a - 1) * (1 - x) ^ (b - 1)) • f x := by
  rw [integral_betaMeasure_eq ha hb]
  calc
    _ = ∫ x, (Ioo (0 : ℝ) 1).indicator (fun x ↦
        (1 / beta a b) • ((x ^ (a - 1) * (1 - x) ^ (b - 1)) • f x)) x := by
      congr 1
      funext x
      by_cases hx : 0 < x ∧ x < 1 <;>
        simp [betaPDFReal, mem_Ioo, hx, smul_smul, mul_assoc]
    _ = _ := by rw [integral_indicator measurableSet_Ioo, integral_smul]

end Transfer

/-- A beta measure lies almost everywhere in the open unit interval, for all parameter values. -/
theorem ae_mem_Ioo_betaMeasure (α β : ℝ) :
    ∀ᵐ x ∂betaMeasure α β, x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpdf : betaPDF α β = ENNReal.ofReal ∘ betaPDFReal α β := rfl
  rw [betaMeasure, hpdf, ae_withDensity_iff
    (ENNReal.measurable_ofReal.comp (measurable_betaPDFReal α β))]
  filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1]
    with x _ _ hpdf
  constructor
  · by_contra hx
    exact hpdf (betaPDF_eq_zero_of_nonpos (le_of_not_gt hx))
  · by_contra hx
    exact hpdf (betaPDF_eq_zero_of_one_le (le_of_not_gt hx))

/-- The beta law is its density against Lebesgue measure on the open unit interval: the density
vanishes off the closed interval, and the two endpoints are null. -/
theorem betaMeasure_eq_withDensity_restrict_Ioo (α β : ℝ) :
    betaMeasure α β = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (betaPDF α β) := by
  rw [← restrict_withDensity measurableSet_Ioo, ← betaMeasure,
    Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioo_betaMeasure α β)]

/-- The beta distribution is carried by the unit interval. -/
theorem ae_mem_Icc_betaMeasure (α β : ℝ) :
    ∀ᵐ x ∂betaMeasure α β, x ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [ae_mem_Ioo_betaMeasure α β] with x hx
  exact ⟨hx.1.le, hx.2.le⟩

/-- Pushing a beta measure onto the closed unit interval via `Set.projIcc` yields a measure
concentrated on the open unit interval, for all parameter values. -/
theorem ae_mem_Ioo_map_projIcc_betaMeasure (α β : ℝ) :
    ∀ᵐ p ∂((betaMeasure α β).map (Set.projIcc (0 : ℝ) 1 zero_le_one)),
      p.val ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_map_iff continuous_projIcc.measurable.aemeasurable
    (continuous_subtypeVal.measurable measurableSet_Ioo)]
  filter_upwards [ae_mem_Ioo_betaMeasure α β] with x hx
  simpa [Set.projIcc_of_mem zero_le_one ⟨hx.1.le, hx.2.le⟩] using hx

/-- At positive shape parameters, the topological support of a beta law is the closed unit
interval. -/
@[simp]
theorem support_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (betaMeasure α β).support = Icc 0 1 := by
  have hsupp : Function.support (betaPDF α β) = Ioo 0 1 := by
    ext x
    rw [Function.mem_support]
    constructor
    · intro hx
      constructor
      · by_contra h
        exact hx (betaPDF_eq_zero_of_nonpos (le_of_not_gt h))
      · by_contra h
        exact hx (betaPDF_eq_zero_of_one_le (le_of_not_gt h))
    · intro hx
      rw [betaPDF, ENNReal.ofReal_ne_zero_iff]
      exact betaPDFReal_pos hx.1 hx.2 hα hβ
  rw [betaMeasure,
    Measure.support_withDensity_eq_closure (f := betaPDF α β)
      (measurable_betaPDFReal α β).ennreal_ofReal isOpen_Ioo hsupp,
    closure_Ioo zero_ne_one]

/-- Pushing a beta law with positive shape parameters onto `[0, 1]` via `Set.projIcc` gives a
measure positive on every nonempty open subset of `unitInterval`. -/
theorem isOpenPosMeasure_map_projIcc_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ((betaMeasure α β).map (Set.projIcc (0 : ℝ) 1 zero_le_one)).IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨p, hpU⟩ := hne
    have hp_supp : p ∈ ((betaMeasure α β).map (Set.projIcc (0 : ℝ) 1 zero_le_one)).support := by
      rw [← (Set.projIcc_of_mem zero_le_one p.property).trans (p.coe_eta _)]
      exact Measure.mem_support_map_of_continuousAt continuous_projIcc.measurable.aemeasurable
        continuous_projIcc.continuousAt (by rw [support_betaMeasure hα hβ]; exact p.property)
    exact ((Measure.mem_support_iff_forall p).1 hp_supp U (hU.mem_nhds hpU)).ne'

private lemma betaPDFReal_mul_rpow_mul_one_sub_rpow {α β q s x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaPDFReal α β x * (x ^ q * (1 - x) ^ s) =
      (1 / beta α β) * (x ^ (α + q - 1) * (1 - x) ^ (β + s - 1)) := by
  rw [betaPDFReal, ite_eq_left ⟨hx.1, hx.2⟩]
  calc
    (1 / beta α β) * x ^ (α - 1) * (1 - x) ^ (β - 1) *
          (x ^ q * (1 - x) ^ s) =
        (1 / beta α β) *
          ((x ^ (α - 1) * x ^ q) * ((1 - x) ^ (β - 1) * (1 - x) ^ s)) := by ring
    _ = (1 / beta α β) * (x ^ (α + q - 1) * (1 - x) ^ (β + s - 1)) := by
      rw [← Real.rpow_add hx.1, ← Real.rpow_add (sub_pos.mpr hx.2)]
      congr 3 <;> ring

/-- Weighting the beta law of shapes `a` and `b` by `x ^ q * (1 - x) ^ r`, whenever `0 < a + q`
and `0 < b + r`, gives the beta law of shapes `a + q` and `b + r`, scaled by the quotient
`B(a + q, b + r) / B(a, b)` of beta functions. -/
theorem withDensity_rpow_mul_one_sub_rpow_betaMeasure {a b q r : ℝ} (hq : 0 < a + q)
    (hr : 0 < b + r) :
    ((betaMeasure a b).withDensity fun x ↦ ENNReal.ofReal (x ^ q * (1 - x) ^ r)) =
      ENNReal.ofReal (beta (a + q) (b + r) / beta a b) • betaMeasure (a + q) (b + r) := by
  rw [betaMeasure_eq_withDensity_ofReal, betaMeasure_eq_withDensity_ofReal,
    ← withDensity_mul _ (measurable_betaPDFReal a b).ennreal_ofReal (by fun_prop),
    ← withDensity_smul _ (measurable_betaPDFReal _ _).ennreal_ofReal]
  congr 1
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : 0 < x ∧ x < 1
  · rw [← ENNReal.ofReal_mul' (mul_nonneg (Real.rpow_nonneg hx.1.le q)
        (Real.rpow_nonneg (sub_pos.2 hx.2).le r)),
      ← ENNReal.ofReal_mul' (betaPDFReal_nonneg hq hr x)]
    congr 1
    have hB := (beta_pos hq hr).ne'
    rw [betaPDFReal_mul_rpow_mul_one_sub_rpow hx, betaPDFReal, ite_eq_left hx]
    field_simp
  · simp [betaPDFReal, hx]

private lemma betaPDFReal_mul_rpow_mul_one_sub_rpow_eq_indicator (α β q s : ℝ) :
    (fun x : ℝ => betaPDFReal α β x * (x ^ q * (1 - x) ^ s)) =
      (Ioo (0 : ℝ) 1).indicator fun x =>
        (1 / beta α β) * (x ^ (α + q - 1) * (1 - x) ^ (β + s - 1)) := by
  funext x
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hx, betaPDFReal_mul_rpow_mul_one_sub_rpow hx]
  · rw [indicator_of_notMem hx, betaPDFReal]
    split_ifs with hx'
    · exact (hx hx').elim
    · simp

/-- Mixed real powers of a beta variable are integrable exactly when their exponents remain above
the two endpoint singularity thresholds. -/
@[simp]
theorem integrable_rpow_mul_one_sub_rpow_betaMeasure_iff {α β q s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun x : ℝ => x ^ q * (1 - x) ^ s) (betaMeasure α β) ↔
      0 < α + q ∧ 0 < β + s := by
  rw [integrable_betaMeasure_iff hα hβ]
  simp_rw [smul_eq_mul, betaPDFReal_mul_rpow_mul_one_sub_rpow_eq_indicator,
    integrable_indicator_iff measurableSet_Ioo, IntegrableOn]
  rw [integrable_const_mul_iff
    (isUnit_iff_ne_zero.mpr (one_div_ne_zero (beta_pos hα hβ).ne'))]
  exact TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff

/-- The mixed real-power moment of a beta variable is a quotient of beta values. -/
@[simp]
theorem integral_rpow_mul_one_sub_rpow_betaMeasure {α β q s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : 0 < α + q) (hs : 0 < β + s) :
    ∫ x, x ^ q * (1 - x) ^ s ∂betaMeasure α β =
      beta (α + q) (β + s) / beta α β := by
  rw [integral_betaMeasure_eq hα hβ]
  simp_rw [smul_eq_mul]
  rw [betaPDFReal_mul_rpow_mul_one_sub_rpow_eq_indicator, integral_indicator measurableSet_Ioo]
  calc
    ∫ x in Ioo (0 : ℝ) 1,
        (1 / beta α β) * (x ^ (α + q - 1) * (1 - x) ^ (β + s - 1)) =
        (1 / beta α β) * beta (α + q) (β + s) := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        TauCeti.integral_rpow_mul_one_sub_rpow hq hs]
    _ = beta (α + q) (β + s) / beta α β := by ring

/-- A real power `x ^ s` of a beta variable is integrable exactly when `0 < α + s`. -/
@[simp]
theorem integrable_rpow_betaMeasure_iff {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun x : ℝ ↦ x ^ s) (betaMeasure α β) ↔ 0 < α + s := by
  simpa [hβ] using integrable_rpow_mul_one_sub_rpow_betaMeasure_iff (q := s) (s := 0) hα hβ

/-- The real moment of order `s` of a beta distribution with positive shape parameters, for
`0 < α + s`, as a quotient of Gamma values. -/
@[simp]
theorem integral_rpow_betaMeasure {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < α + s) :
    ∫ x, x ^ s ∂betaMeasure α β =
      Real.Gamma (α + s) * Real.Gamma (α + β) /
        (Real.Gamma α * Real.Gamma (α + β + s)) := by
  calc
    ∫ x, x ^ s ∂betaMeasure α β = ∫ x, x ^ s * (1 - x) ^ (0 : ℝ) ∂betaMeasure α β := by
      simp only [Real.rpow_zero, mul_one]
    _ = beta (α + s) β / beta α β := by
      simpa using integral_rpow_mul_one_sub_rpow_betaMeasure (q := s) (s := 0) hα hβ hs
        (by simpa using hβ)
    _ = Real.Gamma (α + s) * Real.Gamma (α + β) /
          (Real.Gamma α * Real.Gamma (α + β + s)) := by
      have hsβ : α + β + s = α + s + β := by ring
      rw [beta, beta, hsβ]
      field_simp [(Real.Gamma_pos_of_pos hα).ne', (Real.Gamma_pos_of_pos hβ).ne',
        (Real.Gamma_pos_of_pos hs).ne', (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne',
        (Real.Gamma_pos_of_pos (add_pos hs hβ)).ne']

/-- The `n`th raw moment of a beta distribution with positive shape parameters. -/
@[simp]
theorem integral_pow_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    ∫ x, x ^ n ∂betaMeasure α β =
      Real.Gamma (α + n) * Real.Gamma (α + β) /
        (Real.Gamma α * Real.Gamma (α + β + n)) := by
  simp_rw [← Real.rpow_natCast]
  exact integral_rpow_betaMeasure hα hβ (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg n))

/-- Natural Beta moments as finite products of shape ratios. -/
theorem integral_pow_betaMeasure_eq_prod {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    ∫ x, x ^ n ∂betaMeasure α β =
      ∏ i ∈ Finset.range n, (α + i) / (α + β + i) := by
  rw [integral_pow_betaMeasure hα hβ, Finset.prod_div_distrib,
    ← Real.prod_range_add_mul_Gamma hα n,
    ← Real.prod_range_add_mul_Gamma (add_pos hα hβ) n]
  have hp : (∏ i ∈ Finset.range n, (α + β + i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (by positivity)
  field_simp [(Real.Gamma_pos_of_pos hα).ne',
    (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne']

/-- `Real.Gamma` two steps up: `Γ (x + 2) = (x + 1) * x * Γ x`. The second raw moment of a beta
law evaluates `Real.Gamma` at `α + 2` and at `α + β + 2`, and this is the shape in which those two
values are compared with `Real.Gamma α` and `Real.Gamma (α + β)`. -/
private lemma Gamma_add_two {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 2) = (x + 1) * x * Real.Gamma x := by
  have hx2 : x + 2 = x + 1 + 1 := by ring
  rw [hx2, Real.Gamma_add_one (by linarith : (0 : ℝ) < x + 1).ne',
    Real.Gamma_add_one hx.ne']
  ring

/-- The mean of a beta distribution with positive shape parameters. -/
@[simp]
theorem integral_id_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, x ∂betaMeasure α β = α / (α + β) := by
  have hmoment := integral_pow_betaMeasure hα hβ 1
  simp only [pow_one, Nat.cast_one] at hmoment
  rw [hmoment, Real.Gamma_add_one hα.ne', Real.Gamma_add_one (add_pos hα hβ).ne']
  field_simp [ne_of_gt (Real.Gamma_pos_of_pos hα),
    ne_of_gt (Real.Gamma_pos_of_pos (add_pos hα hβ)), ne_of_gt (add_pos hα hβ)]

/-- The variance of a beta distribution with positive shape parameters. -/
@[simp]
theorem variance_id_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    variance id (betaMeasure α β) =
      α * β / ((α + β) ^ 2 * (α + β + 1)) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have hmem : MemLp id 2 (betaMeasure α β) :=
    memLp_of_bounded (ae_mem_Icc_betaMeasure α β) measurable_id.aestronglyMeasurable 2
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply, id_eq, integral_pow_betaMeasure hα hβ 2,
    integral_id_betaMeasure hα hβ]
  norm_num only [Nat.cast_ofNat]
  rw [Gamma_add_two hα, Gamma_add_two (add_pos hα hβ)]
  field_simp [ne_of_gt (Real.Gamma_pos_of_pos hα),
    ne_of_gt (Real.Gamma_pos_of_pos (add_pos hα hβ)),
    ne_of_gt (add_pos hα hβ)]
  ring_nf

/-- Every exponential moment of a beta distribution with positive shape parameters exists. -/
@[simp]
theorem integrableExpSet_id_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    integrableExpSet id (betaMeasure α β) = Set.univ := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  ext t
  simp only [Set.mem_univ, iff_true, integrableExpSet, Set.mem_ofPred_eq, id_eq]
  exact integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable
    (ae_mem_Icc_betaMeasure α β)

/-- Every natural power is integrable against a beta law with positive shape parameters. -/
theorem integrable_pow_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (betaMeasure α β) := by
  apply integrable_pow_of_mem_interior_integrableExpSet (X := id) _ n
  simp only [integrableExpSet_id_betaMeasure hα hβ, interior_univ, mem_univ]

/-- Every natural power of the absolute value is integrable against a beta law with positive
shape parameters. -/
theorem integrable_pow_abs_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ n) (betaMeasure α β) := by
  apply integrable_pow_abs_of_mem_interior_integrableExpSet (X := id) _ n
  simp only [integrableExpSet_id_betaMeasure hα hβ, interior_univ, mem_univ]

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open MeasureTheory TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {α β : ℝ}

/-- Mixed real powers of a beta random variable are integrable exactly when their exponents remain
above the two endpoint singularity thresholds. -/
theorem integrable_rpow_mul_one_sub_rpow_betaMeasure_iff
    (hX : HasLaw X (betaMeasure α β) P) (hα : 0 < α) (hβ : 0 < β) (q s : ℝ) :
    Integrable (fun ω ↦ X ω ^ q * (1 - X ω) ^ s) P ↔
      0 < α + q ∧ 0 < β + s := by
  rw [← TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff hα hβ,
    ← hX.map_eq, integrable_map_measure (by fun_prop) hX.aemeasurable]
  simp only [Function.comp_def]

/-- The mixed real-power moment of a beta random variable, on its exact integrability domain. -/
theorem integral_rpow_mul_one_sub_rpow_betaMeasure
    (hX : HasLaw X (betaMeasure α β) P) (hα : 0 < α) (hβ : 0 < β)
    {q s : ℝ} (hq : 0 < α + q) (hs : 0 < β + s) :
    ∫ ω, X ω ^ q * (1 - X ω) ^ s ∂P =
      beta (α + q) (β + s) / beta α β := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ q * (1 - x) ^ s),
    hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hα hβ hq hs]

/-- Every natural power of a beta random variable is integrable. -/
theorem integrable_pow_betaMeasure (hX : HasLaw X (betaMeasure α β) P)
    (hα : 0 < α) (hβ : 0 < β) (n : ℕ) : Integrable (fun ω ↦ X ω ^ n) P :=
  hX.integrable_fun_comp (TauCeti.Probability.integrable_pow_betaMeasure hα hβ n)

/-- Every natural power of the absolute value of a beta random variable is integrable. -/
theorem integrable_pow_abs_betaMeasure (hX : HasLaw X (betaMeasure α β) P)
    (hα : 0 < α) (hβ : 0 < β) (n : ℕ) : Integrable (fun ω ↦ |X ω| ^ n) P :=
  hX.integrable_fun_comp (TauCeti.Probability.integrable_pow_abs_betaMeasure hα hβ n)

/-- The natural raw moments of a beta random variable. -/
theorem integral_pow_betaMeasure (hX : HasLaw X (betaMeasure α β) P)
    (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    ∫ ω, X ω ^ n ∂P =
      Real.Gamma (α + n) * Real.Gamma (α + β) /
        (Real.Gamma α * Real.Gamma (α + β + n)) := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ n), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_pow_betaMeasure hα hβ]

/-- The expectation of a beta random variable is its first shape divided by the sum of its
shapes. -/
theorem integral_betaMeasure (hX : HasLaw X (betaMeasure α β) P)
    (hα : 0 < α) (hβ : 0 < β) : ∫ ω, X ω ∂P = α / (α + β) := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_betaMeasure hα hβ]

/-- The variance of a beta random variable with positive shape parameters. -/
theorem variance_betaMeasure (hX : HasLaw X (betaMeasure α β) P)
    (hα : 0 < α) (hβ : 0 < β) :
    variance X P = α * β / ((α + β) ^ 2 * (α + β + 1)) := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_betaMeasure hα hβ]

/-- Every real exponential moment of a beta random variable with positive shape parameters is
integrable. -/
theorem integrable_exp_mul_betaMeasure (hX : HasLaw X (betaMeasure α β) P)
    (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P := by
  refine hX.integrable_fun_comp (f := fun x : ℝ ↦ Real.exp (t * x)) ?_
  have ht : t ∈ integrableExpSet id (betaMeasure α β) := by
    rw [TauCeti.Probability.integrableExpSet_id_betaMeasure hα hβ]
    exact Set.mem_univ t
  simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq] using ht

end ProbabilityTheory.HasLaw
