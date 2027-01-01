/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import TauCeti.MeasureTheory.Function.PolynomialMemLp

import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.MeanVariance

/-!
# Integrability and `Lᵖ` membership of polynomials against a Gaussian measure

This file collects the family-agnostic facts that a real polynomial, evaluated pointwise, is
integrable and in every finite `Lᵖ` against a real Gaussian measure `gaussianReal μ v`, together
with the companion statement that a polynomial times a Gaussian *envelope*
`exp (-(x - μ)²/(2v))`, or times the Gaussian density `gaussianPDFReal μ v`, is
Lebesgue-integrable, that a polynomial times the Gaussian density tends to `0` at infinity, and
that a Gaussian weight has finite exponential moments. These hold for **any** `q : ℝ[X]` and feed
the Hermite-specific `L²` membership in
`TauCeti.Probability.Distributions.Gaussian.Hermite.MemLp` and the Hermite-function integrability
in `TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp`.

The `Lᵖ` argument factors through the family-agnostic `memLp_eval_of_forall_integrable_pow`
(`TauCeti.MeasureTheory.Function.PolynomialMemLp`), which holds for any reference measure on `ℝ`
all of whose polynomial moments are finite.  The Gaussian instance supplies that moment hypothesis
`∀ k, Integrable (x ↦ xᵏ)` from Mathlib's `memLp_id_gaussianReal'` (all moments of a real Gaussian
are finite).  The density statement transports the polynomial's integrability against the Gaussian
measure across `gaussianReal μ v = volume.withDensity (gaussianPDF μ v)`, and the envelope
statement rescales it by the normalizing constant `√(2πv)`.

Mathlib's `memLp_id_gaussianReal'` (Fernique) and Gaussian density API
(`gaussianReal_of_var_ne_zero`, `measurable_gaussianPDF`, `gaussianPDFReal_def`) are consumed, not
re-derived.

The companion `ProbabilityTheory.HasGaussianLaw.integrable_abs_sub_pow_gaussianReal` and
`ProbabilityTheory.HasGaussianLaw.integrable_sub_pow_gaussianReal` give shifted-power
integrability for real Gaussian random variables.

`TauCeti.integrable_toLp_prodMk_sq_gaussianReal` packages the first two moments as integrability
of the vector-valued statistic `x ↦ (x, x²)`, the sufficient statistic of the Gaussian
location–scale family.
-/

public section

namespace TauCeti

open Filter MeasureTheory ProbabilityTheory Polynomial

open scoped NNReal ENNReal Topology

/-! ## Exponential moments of Gaussian weights -/

/-- **Finite exponential moments of a Gaussian weight.** For every rate `a` and every width
`b > 0`, the function `e^{a|x|}` is integrable against `e^{-bx²}·dx`, because
`a|x| ≤ a²/(2b) + bx²/2` gives the domination `e^{a|x|}e^{-bx²} ≤ e^{a²/(2b)}·e^{-bx²/2}`. -/
theorem integrable_exp_mul_abs_gaussianWeight {b : ℝ} (hb : 0 < b) (a : ℝ) :
    Integrable (fun x : ℝ => Real.exp (a * |x|))
      (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-(b * x ^ 2)))) := by
  have hgauss :
      Integrable (fun x : ℝ => Real.exp (a ^ 2 / (2 * b)) * Real.exp (-(b / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : (0:ℝ) < b / 2)).const_mul _
  have hcore : Integrable (fun x : ℝ => Real.exp (a * |x|) * Real.exp (-(b * x ^ 2))) := by
    refine hgauss.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [← Real.exp_add, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    -- Cleared of the denominator `2b`, the bound is exactly `0 ≤ (a - b|x|)²`.
    have hsq : 0 ≤ a ^ 2 - 2 * (a * b) * |x| + b ^ 2 * x ^ 2 := by
      have h : (a - b * |x|) ^ 2 = a ^ 2 - 2 * (a * b) * |x| + b ^ 2 * x ^ 2 := by
        rw [← sq_abs x]; ring
      exact h ▸ sq_nonneg _
    have hkey : a * |x| - b / 2 * x ^ 2 ≤ a ^ 2 / (2 * b) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * b)]
      nlinarith [hsq]
    linarith
  rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hfun :
      (fun x : ℝ => (ENNReal.ofReal (Real.exp (-(b * x ^ 2)))).toReal • Real.exp (a * |x|))
        = fun x : ℝ => Real.exp (a * |x|) * Real.exp (-(b * x ^ 2)) := by
    funext x
    rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
  rw [hfun]
  exact hcore

/-! ## The Gaussian instance -/

/-- Every polynomial moment of a real Gaussian measure is finite: `x ↦ xⁿ` is integrable against
`gaussianReal μ v`.  This is `memLp_id_gaussianReal'` (all moments finite) unwound to plain
integrability of the power. -/
theorem integrable_pow_gaussianReal (μ : ℝ) (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal μ v) := by
  have h : Integrable (fun x : ℝ => ‖x‖ ^ n) (gaussianReal μ v) := by
    simpa using
      (memLp_id_gaussianReal' (μ := μ) (v := v) (n : ℝ≥0∞) (by simp)).integrable_norm_pow'
  rw [← integrable_norm_iff (continuous_pow n).aestronglyMeasurable]
  simpa only [norm_pow] using h

/-- A real polynomial has finite moments of every finite order against every real Gaussian
measure: it lies in `Lᵖ(gaussianReal μ v)` for every `p ≠ ∞`. -/
theorem memLp_eval_gaussianReal (μ : ℝ) (v : ℝ≥0) (q : ℝ[X]) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun x : ℝ => q.eval x) p (gaussianReal μ v) :=
  memLp_eval_of_forall_integrable_pow (fun x _ _ => norm_pow x _) hp
    (integrable_pow_gaussianReal μ v) q

/-- The quadratic statistic `x ↦ (x, x²)`, valued in the Euclidean plane `WithLp 2 (ℝ × ℝ)`, is
integrable against every real Gaussian measure, including the point masses at `v = 0`. -/
theorem integrable_toLp_prodMk_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => WithLp.toLp 2 (x, x ^ 2)) (gaussianReal μ v) := by
  apply Integrable.of_fst_of_snd_prodLp
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  exact ⟨by simpa only [pow_one] using integrable_pow_gaussianReal μ v 1,
    integrable_pow_gaussianReal μ v 2⟩

/-! ## Polynomial times a Gaussian envelope -/

/-- A real polynomial evaluated pointwise, times the Gaussian density `gaussianPDFReal μ v`, is
Lebesgue-integrable. Transported from the polynomial's integrability against the Gaussian measure
`gaussianReal μ v` across `gaussianReal μ v = volume.withDensity (gaussianPDF μ v)`; at zero
variance the density is `0`. -/
theorem integrable_eval_mul_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) (q : ℝ[X]) :
    Integrable (fun x : ℝ => q.eval x * gaussianPDFReal μ v x) volume := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var]
  have hint : Integrable (fun x : ℝ => q.eval x) (gaussianReal μ v) :=
    integrable_eval_of_forall_integrable_pow (fun k => integrable_pow_gaussianReal μ v k) q
  rw [gaussianReal_of_var_ne_zero μ hv,
    integrable_withDensity_iff (measurable_gaussianPDF μ v)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hint
  simpa only [toReal_gaussianPDF] using hint

/-- A real polynomial evaluated pointwise, times the Gaussian density `gaussianPDFReal μ v`, tends
to `0` at infinity. At zero variance the density is `0`. -/
theorem tendsto_eval_mul_gaussianPDFReal_cocompact (μ : ℝ) (v : ℝ≥0) (q : ℝ[X]) :
    Tendsto (fun x : ℝ => q.eval x * gaussianPDFReal μ v x) (cocompact ℝ) (𝓝 0) := by
  -- Expand `q` in powers of `x - μ`.
  have hq (x : ℝ) : q.eval x * gaussianPDFReal μ v x =
      ∑ k ∈ Finset.range ((q.comp (X + C μ)).natDegree + 1),
        (q.comp (X + C μ)).coeff k * ((x - μ) ^ k * gaussianPDFReal μ v x) := by
    simp only [← mul_assoc, ← Finset.sum_mul, ← eval_eq_sum_range]
    simp
  simp_rw [hq]
  rw [← Finset.sum_const_zero (s := Finset.range ((q.comp (X + C μ)).natDegree + 1))]
  refine tendsto_finsetSum _ fun k _ => ?_
  rw [← mul_zero ((q.comp (X + C μ)).coeff k)]
  refine Tendsto.const_mul _ (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
  simpa [Real.rpow_natCast, abs_of_nonneg (gaussianPDFReal_nonneg μ v _)] using
    TauCeti.Probability.tendsto_rpow_abs_sub_mul_gaussianPDFReal_cocompact μ v k

/-- A real polynomial times a Gaussian density is bounded in absolute value. -/
theorem exists_abs_eval_mul_gaussianPDFReal_le (μ : ℝ) (v : ℝ≥0) (q : ℝ[X]) :
    ∃ B : ℝ, ∀ x, |q.eval x * gaussianPDFReal μ v x| ≤ B := by
  have hc : Continuous (gaussianPDFReal μ v) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (Probability.hasDerivAt_gaussianPDFReal μ v x).continuousAt
  have ht := (tendsto_eval_mul_gaussianPDFReal_cocompact μ v q).abs
  obtain ⟨B, hB⟩ := (ht.isCompact_insert_range_of_cocompact (q.continuous.mul hc).abs).bddAbove
  exact ⟨B, fun x ↦ hB (Set.mem_insert_of_mem _ (Set.mem_range_self x))⟩

/-- A real polynomial evaluated pointwise, times a Gaussian envelope
`exp (-(x - μ)²/(2v))` of positive variance `v` centered at `μ`, is Lebesgue-integrable:
the envelope is `√(2πv)` times the density `gaussianPDFReal μ v`. -/
theorem integrable_eval_mul_gaussianEnvelope (μ : ℝ) (q : ℝ[X]) {w : ℝ≥0} (hw : w ≠ 0) :
    Integrable (fun x : ℝ => q.eval x * Real.exp (-(x - μ) ^ 2 / (2 * (w : ℝ)))) volume := by
  have hsqrt : Real.sqrt (2 * Real.pi * (w : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ((integrable_eval_mul_gaussianPDFReal μ w q).const_mul
    (Real.sqrt (2 * Real.pi * (w : ℝ)))).congr (ae_of_all _ fun x => ?_)
  simp only [gaussianPDFReal_def]
  field_simp

end TauCeti

namespace ProbabilityTheory.HasGaussianLaw

open MeasureTheory
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- Every natural power of the deviation of a real Gaussian random variable from any fixed center
is integrable. -/
theorem integrable_sub_pow_gaussianReal (hX : HasGaussianLaw X P) (a : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ (X ω - a) ^ n) P := by
  exact (gaussianReal_sub_const hX.hasLaw_gaussianReal a).integrable_fun_comp
    (TauCeti.integrable_pow_gaussianReal _ _ n)

/-- Every natural power of the absolute deviation of a real Gaussian random variable from any
fixed center is integrable. -/
theorem integrable_abs_sub_pow_gaussianReal (hX : HasGaussianLaw X P) (a : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ |X ω - a| ^ n) P := by
  simpa only [abs_pow] using (hX.integrable_sub_pow_gaussianReal a n).abs

end ProbabilityTheory.HasGaussianLaw
