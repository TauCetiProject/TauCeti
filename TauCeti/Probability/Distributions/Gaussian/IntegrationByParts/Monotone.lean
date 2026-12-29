/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.Stieltjes.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic

/-!
# Gaussian integration by parts for monotone functions

Let `Z` have the law `N(m, v)` with density `φ`, and let `g : ℝ → ℝ` be nondecreasing. Then
`Cov(g(Z), Z) = v ∫ φ dg`, the integral of the density against the Stieltjes measure of the
right-continuous version of `g`. For differentiable `g` this is the usual Gaussian integration by
parts `E[(Z - m) g(Z)] = v E[g'(Z)]`; here `g` need not be continuous, and each jump of `g`
contributes the density at that point times the height of the jump.

The integral `∫ φ dg` is taken in `[0, ∞]`. It is finite exactly when `(Z - m) g(Z)` is
integrable, for instance when `E[g(Z)²] < ∞`. When it is infinite, both the covariance and the real
value of `∫ φ dg` are `0` by convention, so that the identity holds for every nondecreasing `g`.

## Main results

* `TauCeti.Probability.lintegral_sub_mul_sub_gaussianReal`: for a Stieltjes function `S`,
  `E[(Z - m) (S(Z) - S(m))] = v ∫ φ dS` in `[0, ∞]`.
* `TauCeti.Probability.lintegral_gaussianPDF_stieltjesFunction_lt_top_iff`:
  `∫ φ dg < ∞` if and only if `(Z - m) g(Z)` is integrable.
* `TauCeti.Probability.covariance_gaussianReal_of_monotone`: `Cov(g(Z), Z) = v ∫ φ dg`.

## References

* H. Chernoff and I. R. Savage, *Asymptotic normality and efficiency of certain nonparametric test
  statistics*, Ann. Math. Statist. 29 (1958), 972–994, where the identity is used with
  `g = F⁻¹ ∘ Φ`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal

namespace TauCeti.Probability

/-- The deviation from the mean is integrable under a Gaussian law. -/
private theorem integrable_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x ↦ x - m) (gaussianReal m v) :=
  (memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)).sub (integrable_const m)

/-- The integral of `|x - m|` under `N(m, v)` over the points `x` that `t` separates from `m` is
`v` times the density at `t`. -/
private theorem lintegral_indicator_uIoc_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    ∫⁻ x, (uIoc m x).indicator (fun _ ↦ ENNReal.ofReal |x - m|) t ∂gaussianReal m v =
      v * gaussianPDF m v t := by
  have := nullSingletonClass_gaussianReal (μ := m) hv
  have hint := integrable_sub_gaussianReal m v
  have hv0 : (v : ℝ≥0∞) * gaussianPDF m v t = ENNReal.ofReal (v * gaussianPDFReal m v t) := by
    rw [ENNReal.ofReal_mul v.coe_nonneg, ENNReal.ofReal_coe_nnreal, gaussianPDF]
  rw [hv0]
  rcases lt_or_ge m t with hmt | htm
  · -- To the right of `m`, `t` separates `x` from `m` when `t ≤ x`.
    have hind (x : ℝ) : (uIoc m x).indicator (fun _ ↦ ENNReal.ofReal |x - m|) t =
        (Ici t).indicator (fun x ↦ ENNReal.ofReal (x - m)) x := by
      by_cases hx : t ≤ x
      · rw [indicator_of_mem (mem_uIoc.2 (Or.inl ⟨hmt, hx⟩)), indicator_of_mem (mem_Ici.2 hx),
          abs_of_nonneg (by linarith)]
      · rw [indicator_of_notMem (by simp [mem_uIoc, hx, hmt.not_ge]),
          indicator_of_notMem (by simpa using hx)]
    simp only [hind]
    rw [lintegral_indicator measurableSet_Ici, ← setLIntegral_congr Ioi_ae_eq_Ici,
      ← setIntegral_Ioi_sub_gaussianReal, ofReal_integral_eq_lintegral_ofReal hint.integrableOn]
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦
      sub_nonneg.2 (hmt.trans hx).le)
  · -- To the left of `m`, `t` separates `x` from `m` when `x < t`.
    have hind (x : ℝ) : (uIoc m x).indicator (fun _ ↦ ENNReal.ofReal |x - m|) t =
        (Iio t).indicator (fun x ↦ ENNReal.ofReal (-(x - m))) x := by
      by_cases hx : x < t
      · rw [indicator_of_mem (mem_uIoc.2 (Or.inr ⟨hx, htm⟩)), indicator_of_mem (mem_Iio.2 hx),
          abs_of_nonpos (by linarith)]
      · rw [indicator_of_notMem (by simp [mem_uIoc, hx, htm.not_gt]),
          indicator_of_notMem (by simpa using hx)]
    simp only [hind]
    rw [lintegral_indicator measurableSet_Iio, setLIntegral_congr Iio_ae_eq_Iic,
      ← neg_neg ((v : ℝ) * _), ← setIntegral_Iic_sub_gaussianReal, ← integral_neg]
    refine (ofReal_integral_eq_lintegral_ofReal hint.neg.integrableOn ?_).symm
    exact (ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun x hx ↦
      neg_nonneg.2 (sub_nonpos.2 (le_trans hx htm)))

/-- **Gaussian integration by parts for Stieltjes functions**, in `[0, ∞]`: under `N(m, v)` with
density `φ`, the integral of `(x - m) (S x - S m)`, which is nonnegative, is `v ∫ φ dS`. -/
theorem lintegral_sub_mul_sub_gaussianReal (m : ℝ) (v : ℝ≥0) (S : StieltjesFunction ℝ) :
    ∫⁻ x, ENNReal.ofReal ((x - m) * (S x - S m)) ∂gaussianReal m v =
      v * ∫⁻ t, gaussianPDF m v t ∂S.measure := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  -- `(x - m) (S x - S m)` is `|x - m|` times the measure of the interval between `m` and `x`.
  have hS (x : ℝ) : ENNReal.ofReal ((x - m) * (S x - S m)) =
      ∫⁻ t, (uIoc m x).indicator (fun _ ↦ ENNReal.ofReal |x - m|) t ∂S.measure := by
    rw [lintegral_indicator_const measurableSet_uIoc]
    rcases le_total m x with hx | hx
    · rw [uIoc_of_le hx, S.measure_Ioc, abs_of_nonneg (sub_nonneg.2 hx),
        ENNReal.ofReal_mul (sub_nonneg.2 hx)]
    · rw [uIoc_of_ge hx, S.measure_Ioc, abs_of_nonpos (sub_nonpos.2 hx),
        ← ENNReal.ofReal_mul (neg_nonneg.2 (sub_nonpos.2 hx)), neg_mul, ← mul_neg, neg_sub]
  have hmeas : Measurable (Function.uncurry fun x t : ℝ ↦
      (uIoc m x).indicator (fun _ ↦ ENNReal.ofReal |x - m|) t) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ uIoc m p.1} :=
      (measurableSet_lt (measurable_const.min measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const.max measurable_fst))
    exact Measurable.indicator (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal |p.1 - m|) (by fun_prop) hset
  simp only [hS]
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  simp only [lintegral_indicator_uIoc_gaussianReal m hv]
  exact lintegral_const_mul _ (measurable_gaussianPDF m v)

/-- The product `(x - m) (S x - S m)` is nonnegative for a Stieltjes function `S`. -/
private theorem sub_mul_sub_nonneg (S : StieltjesFunction ℝ) (m x : ℝ) :
    0 ≤ (x - m) * (S x - S m) := by
  rcases le_total m x with hx | hx
  · exact mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 (S.mono hx))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hx) (sub_nonpos.2 (S.mono hx))

/-- The product `(x - m) (S x - S m)` is measurable for a Stieltjes function `S`. -/
private theorem aestronglyMeasurable_sub_mul_sub (S : StieltjesFunction ℝ) (m : ℝ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x ↦ (x - m) * (S x - S m)) μ := by
  have := S.mono.measurable
  fun_prop

/-- The integral `∫ φ dg` of the density `φ` of `N(m, v)` against the Stieltjes measure of a
nondecreasing function `g` is finite if and only if `(x - m) g(x)` is integrable under `N(m, v)`. At
zero variance both hold, since then `φ = 0` by convention. -/
theorem lintegral_gaussianPDF_stieltjesFunction_lt_top_iff (m : ℝ) (v : ℝ≥0) {g : ℝ → ℝ}
    (hg : Monotone g) :
    ∫⁻ t, gaussianPDF m v t ∂hg.stieltjesFunction.measure < ∞ ↔
      Integrable (fun x ↦ (x - m) * g x) (gaussianReal m v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [integrable_dirac]
  have := nullSingletonClass_gaussianReal (μ := m) hv
  set S := hg.stieltjesFunction
  have hF : ∫⁻ t, gaussianPDF m v t ∂S.measure < ∞ ↔
      Integrable (fun x ↦ (x - m) * (S x - S m)) (gaussianReal m v) := by
    rw [← lintegral_ofReal_ne_top_iff_integrable (aestronglyMeasurable_sub_mul_sub S m _)
      (ae_of_all _ (sub_mul_sub_nonneg S m)), lintegral_sub_mul_sub_gaussianReal, lt_top_iff_ne_top]
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hv)]
    · exact (ENNReal.mul_eq_top.1 h).elim And.right fun h ↦ absurd h.1 ENNReal.coe_ne_top
  -- The two integrands differ by a multiple of `x - m`, almost everywhere.
  have hlin := (integrable_sub_gaussianReal m v).mul_const (S m)
  rw [hF]
  refine ⟨fun h ↦ (h.add hlin).congr ?_, fun h ↦ (h.sub hlin).congr ?_⟩ <;>
    filter_upwards [hg.stieltjesFunction_ae_eq (gaussianReal m v)] with x hx
  · simp only [Pi.add_apply, S, hx]
    ring
  · simp only [Pi.sub_apply, S, hx]
    ring

/-- **Gaussian integration by parts for a nondecreasing function**: if `Z` has the law `N(m, v)`
with density `φ` and `g` is nondecreasing, then `Cov(g(Z), Z) = v ∫ φ dg`, the integral of the
density against the Stieltjes measure of the right-continuous version of `g`. When `(Z - m) g(Z)` is
not integrable, both sides are `0` by convention; otherwise the integral on the right is finite, by
`lintegral_gaussianPDF_stieltjesFunction_lt_top_iff`. -/
theorem covariance_gaussianReal_of_monotone (m : ℝ) (v : ℝ≥0) {g : ℝ → ℝ} (hg : Monotone g) :
    cov[g, id; gaussianReal m v] =
      v * (∫⁻ t, gaussianPDF m v t ∂hg.stieltjesFunction.measure).toReal := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [covariance]
  have := nullSingletonClass_gaussianReal (μ := m) hv
  set S := hg.stieltjesFunction
  set a := ∫ x, g x ∂gaussianReal m v
  let F (x : ℝ) := (x - m) * (S x - S m)
  have hlin := (integrable_sub_gaussianReal m v).mul_const (S m - a)
  have hlin0 : ∫ x, (x - m) * (S m - a) ∂gaussianReal m v = 0 := by
    have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal m v) :=
      memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
    rw [integral_mul_const, integral_sub hid (integrable_const m)]
    simp
  have hcov : cov[g, id; gaussianReal m v] =
      ∫ x, (F x + (x - m) * (S m - a)) ∂gaussianReal m v := by
    simp only [covariance, id_eq, integral_id_gaussianReal]
    refine integral_congr_ae ?_
    filter_upwards [hg.stieltjesFunction_ae_eq (gaussianReal m v)] with x hx
    simp only [F, S, hx]
    ring
  have hadd : ∫ x, (F x + (x - m) * (S m - a)) ∂gaussianReal m v = ∫ x, F x ∂gaussianReal m v := by
    by_cases hF : Integrable F (gaussianReal m v)
    · rw [integral_add hF hlin, hlin0, add_zero]
    · rw [integral_undef hF, integral_undef ((integrable_add_iff_integrable_left' hlin).not.2 hF)]
  rw [hcov, hadd, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (sub_mul_sub_nonneg S m))
    (aestronglyMeasurable_sub_mul_sub S m _),
    lintegral_sub_mul_sub_gaussianReal, ENNReal.toReal_mul, ENNReal.coe_toReal]

end TauCeti.Probability
