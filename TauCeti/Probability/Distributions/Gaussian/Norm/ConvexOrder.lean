/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.StochasticOrder.Convex
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.MeasureTheory.Function.LpSeminorm.IntegralRpow
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Norm.Stein
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Stein.StopLoss

/-!
# Gaussian seminorms and the convex order

Let `μ` be a centred Gaussian measure on a separable real Banach space, `p` a continuous seminorm,
and `v` the integral of `p ^ 2`. Among all such seminorms with a given `v`, the modulus of one real
Gaussian variable `g` of variance `v` is the most spread out: the law of `p ^ 2` is below the law
of `g ^ 2` in the convex order. For a Hilbertian seminorm `p ^ 2` is a weighted average of
independent copies of `g ^ 2`, and the statement says that averaging reduces spread; here `p` is
arbitrary.

Testing the order with powers gives the best constants in the comparison of the moments of `p`
with its second moment. With `c q` the `L^q` norm of a standard real Gaussian variable,

* `‖p‖_q ≤ c q * √v` for `2 ≤ q < ∞`, and `c r * √v ≤ ‖p‖_r` for `r ≤ 2`;
* hence `‖p‖_q ≤ (c q / c r) ‖p‖_r` for `0 < r ≤ 2 ≤ q < ∞`, with equality for `p = |·|` on `ℝ`.

## Main results

* `ProbabilityTheory.IsGaussian.convexOrderLE_map_seminorm_sq`: the convex order between the
  squares, with its stop-loss form
  `ProbabilityTheory.IsGaussian.integral_max_seminorm_sq_sub_le`.
* `ProbabilityTheory.IsGaussian.integrable_and_integral_comp_seminorm_sq_le`: for `φ` convex and
  lower semicontinuous on `[0, ∞)`, if `φ (g ^ 2)` is integrable, then so is `φ (p ^ 2)`, and its
  mean is at most that of `φ (g ^ 2)`.
* `ProbabilityTheory.IsGaussian.eLpNorm_seminorm_le` and
  `ProbabilityTheory.IsGaussian.le_eLpNorm_seminorm`: the moments above and below the second.
* `ProbabilityTheory.IsGaussian.eLpNorm_id_mul_eLpNorm_seminorm_le`: the comparison of two moments
  on either side of the second.

## Implementation notes

The stop-loss functions `(p ^ 2 - k)⁺` are compared by Stein's method: the equation of
`TauCeti.Probability.exists_nonneg_deriv_sq_sub_one_mul_sub_eq_max_sub` has a nondecreasing
solution, and the Stein inequality
`ProbabilityTheory.IsGaussian.integral_sq_sub_mul_comp_seminorm_sub_nonpos` applies to it. For two
exponents on the same side of `2` the convex order of the squares does not give the sharp
comparison, which Latała and Oleszkiewicz obtain from their theorem on dilations of symmetric convex
sets. That theorem also implies the results of this file.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Annals of Probability 27 (1999), 1922–1938, Corollary 3.
* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, §3.A.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace ProbabilityTheory.IsGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]
  {p : Seminorm ℝ E}

/-- The stop-loss comparison for a normalized seminorm. -/
private theorem integral_max_seminorm_sq_sub_le_of_integral_eq_one (hμ : μ[id] = 0)
    (hp : Continuous p) (h1 : ∫ x, p x ^ 2 ∂μ = 1) (k : ℝ) :
    ∫ x, max (p x ^ 2 - k) 0 ∂μ ≤ ∫ t, max (t ^ 2 - k) 0 ∂gaussianReal 0 1 := by
  obtain ⟨F, F', C, hF, hF₀, hC, heq⟩ :=
    TauCeti.Probability.exists_nonneg_deriv_sq_sub_one_mul_sub_eq_max_sub k
  have h := integral_sq_sub_mul_comp_seminorm_sub_nonpos (n := 0) (C := C) hμ hp hF hF₀
    (by simpa using hC)
  have hint : Integrable (fun x ↦ max (p x ^ 2 - k) 0) μ :=
    ((integrable_seminorm_pow hp 2).sub (integrable_const k)).pos_part
  simp only [h1, one_mul, heq _ (apply_nonneg p _)] at h
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul] at h
  linarith

/-- The stop-loss comparison for a positive second moment. -/
private theorem integral_max_seminorm_sq_sub_le_of_pos (hμ : μ[id] = 0) (hp : Continuous p)
    {v : ℝ≥0} (hv : ∫ x, p x ^ 2 ∂μ = v) (hv0 : 0 < v) (k : ℝ) :
    ∫ x, max (p x ^ 2 - k) 0 ∂μ ≤ ∫ t, max (t ^ 2 - k) 0 ∂gaussianReal 0 v := by
  -- Write the seminorm and the real Gaussian variable as `√v` times normalized ones.
  have hv1 : (0 : ℝ) < v := NNReal.coe_pos.2 hv0
  have hsq : √(v : ℝ) ^ 2 = v := sq_sqrt hv1.le
  let q : Seminorm ℝ E := (NNReal.sqrt v)⁻¹ • p
  have hq (x : E) : q x = (√(v : ℝ))⁻¹ * p x := by
    simp [q, NNReal.smul_def]
  have hqc : Continuous q := by
    have h : ⇑q = fun x ↦ (√(v : ℝ))⁻¹ * p x := funext hq
    rw [h]
    fun_prop
  have hq1 : ∫ x, q x ^ 2 ∂μ = 1 := by
    simp only [hq, mul_pow, inv_pow, hsq]
    rw [integral_const_mul, hv, inv_mul_cancel₀ hv1.ne']
  have hpq (x : E) : p x = √(v : ℝ) * q x := by
    rw [hq, mul_inv_cancel_left₀ (sqrt_ne_zero'.2 hv1)]
  have hscale (a : ℝ) : max ((√(v : ℝ) * a) ^ 2 - k) 0 = v * max (a ^ 2 - k / v) 0 := by
    rw [mul_max_of_nonneg _ _ hv1.le, mul_zero, mul_pow, hsq, mul_sub, mul_div_cancel₀ _ hv1.ne']
  have h := integral_max_seminorm_sq_sub_le_of_integral_eq_one hμ hqc hq1 (k / v)
  rw [← TauCeti.Probability.gaussianReal_zero_one_map_const_mul _ hsq,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [hpq, hscale, integral_const_mul]
  gcongr

/-- **Stop-loss comparison for Gaussian seminorms.** Let `μ` be a centred Gaussian measure on a
separable real Banach space and `p` a continuous seminorm with second moment `v`. For every
threshold `k`, the mean of `(p ^ 2 - k)⁺` is at most that of `(g ^ 2 - k)⁺`, where `g` is a centred
real Gaussian variable of variance `v`. -/
theorem integral_max_seminorm_sq_sub_le (hμ : μ[id] = 0) (hp : Continuous p) {v : ℝ≥0}
    (hv : ∫ x, p x ^ 2 ∂μ = v) (k : ℝ) :
    ∫ x, max (p x ^ 2 - k) 0 ∂μ ≤ ∫ t, max (t ^ 2 - k) 0 ∂gaussianReal 0 v := by
  rcases eq_zero_or_pos v with rfl | hv0
  · -- The seminorm vanishes almost everywhere, and the real Gaussian variable is zero.
    rw [NNReal.coe_zero, integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _)
      (integrable_seminorm_pow hp 2)] at hv
    have h1 : (fun x ↦ max (p x ^ 2 - k) 0) =ᵐ[μ] fun _ ↦ max (0 - k) 0 := by
      filter_upwards [hv] with x hx
      simp only [Pi.zero_apply] at hx
      rw [hx]
    rw [integral_congr_ae h1]
    simp
  exact integral_max_seminorm_sq_sub_le_of_pos hμ hp hv hv0 k

/-- **The square of a Gaussian seminorm in the convex order.** Let `μ` be a centred Gaussian
measure on a separable real Banach space and `p` a continuous seminorm with second moment `v`.
Then the law of `p ^ 2` is below the law of `g ^ 2` in the convex order, where `g` is a centred
real Gaussian variable of variance `v`. -/
theorem convexOrderLE_map_seminorm_sq (hμ : μ[id] = 0) (hp : Continuous p) {v : ℝ≥0}
    (hv : ∫ x, p x ^ 2 ∂μ = v) :
    TauCeti.ConvexOrderLE (μ.map fun x ↦ p x ^ 2) ((gaussianReal 0 v).map fun t ↦ t ^ 2) := by
  have hm : AEMeasurable (fun x ↦ p x ^ 2) μ := (by fun_prop : Continuous _).aemeasurable
  have hm' : AEMeasurable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 v) := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff hm').2 inferInstance
  refine TauCeti.convexOrderLE_iff_stopLoss.2 ⟨?_, ?_, ?_, fun k ↦ ?_⟩
  · exact (integrable_map_measure (by fun_prop) hm).2 (integrable_seminorm_pow hp 2)
  · exact (integrable_map_measure (by fun_prop) hm').2
      (TauCeti.integrable_pow_gaussianReal 0 v 2)
  · rw [integral_map hm (by fun_prop), integral_map hm' (by fun_prop), hv,
      TauCeti.Probability.integral_sq_gaussianReal]
    simp
  · rw [integral_map hm (by fun_prop), integral_map hm' (by fun_prop)]
    exact integral_max_seminorm_sq_sub_le hμ hp hv k

/-- **Convex functions of the square of a Gaussian seminorm.** Let `μ` be a centred Gaussian measure
on a separable real Banach space, `p` a continuous seminorm with second moment `v`, and `g` a
centred real Gaussian variable of variance `v`. Let `φ` be convex and lower semicontinuous on
`[0, ∞)`. If `φ (g ^ 2)` is integrable, then so is `φ (p ^ 2)`, and its mean is at most that of
`φ (g ^ 2)`. For instance, `φ u = exp (a * u)` bounds the exponential square moments of `p` by those
of `g`. -/
theorem integrable_and_integral_comp_seminorm_sq_le (hμ : μ[id] = 0) (hp : Continuous p) {v : ℝ≥0}
    (hv : ∫ x, p x ^ 2 ∂μ = v) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Ici 0) φ)
    (hφc : LowerSemicontinuousOn φ (Ici 0))
    (hφv : Integrable (fun t ↦ φ (t ^ 2)) (gaussianReal 0 v)) :
    Integrable (fun x ↦ φ (p x ^ 2)) μ ∧
      ∫ x, φ (p x ^ 2) ∂μ ≤ ∫ t, φ (t ^ 2) ∂gaussianReal 0 v := by
  have hm : AEMeasurable (fun x ↦ p x ^ 2) μ := (by fun_prop : Continuous _).aemeasurable
  have hm' : AEMeasurable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 v) := by fun_prop
  have hs : ∀ᵐ u ∂μ.map fun x ↦ p x ^ 2, u ∈ Ici 0 :=
    (ae_map_iff hm measurableSet_Ici).2 (ae_of_all _ fun x ↦ sq_nonneg (p x))
  have hs' : ∀ᵐ u ∂(gaussianReal 0 v).map fun t ↦ t ^ 2, u ∈ Ici 0 :=
    (ae_map_iff hm' measurableSet_Ici).2 (ae_of_all _ fun t ↦ sq_nonneg t)
  -- Both laws are carried by `[0, ∞)`, where `φ` is measurable.
  have hφm {m : Measure ℝ} (hu : ∀ᵐ u ∂m, u ∈ Ici 0) : AEStronglyMeasurable φ m := by
    rw [← Measure.restrict_eq_self_of_ae_mem hu]
    exact (aemeasurable_restrict_of_measurable_subtype measurableSet_Ici
      (lowerSemicontinuous_restrict_iff.2 hφc).measurable).aestronglyMeasurable
  have h := (convexOrderLE_map_seminorm_sq hμ hp hv).integrable_and_integral_le_of_convexOn
    isClosed_Ici hs hs' hφ hφc ((integrable_map_measure (hφm hs') hm').2 hφv)
  rwa [integrable_map_measure (hφm hs) hm, integral_map hm (hφm hs),
    integral_map hm' (hφm hs')] at h

/-- **Sharp upper moments of a Gaussian seminorm.** Let `μ` be a centred Gaussian measure on a
separable real Banach space and `p` a continuous seminorm with second moment `v`. For
`2 ≤ q < ∞`, the `L^q` norm of `p` is at most that of a centred real Gaussian variable of
variance `v`. -/
theorem eLpNorm_seminorm_le (hμ : μ[id] = 0) (hp : Continuous p) {v : ℝ≥0}
    (hv : ∫ x, p x ^ 2 ∂μ = v) {q : ℝ≥0∞} (hq : 2 ≤ q) (hq' : q ≠ ∞) :
    eLpNorm p q μ ≤ eLpNorm id q (gaussianReal 0 v) := by
  have hq₀ : q ≠ 0 := (zero_lt_two.trans_le hq).ne'
  have hq2 : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq' hq
  have hsq (t : ℝ) : (t ^ 2) ^ (q.toReal / 2) = ‖t‖ ^ q.toReal := by
    rw [rpow_div_two_eq_sqrt _ (sq_nonneg t), sqrt_sq_eq_abs, Real.norm_eq_abs]
  have h1 : MemLp p q μ := memLp_comp_seminorm_of_norm_le hp (G := id) (C := 1) (m := 1)
    hp.aestronglyMeasurable (fun t ht ↦ by simp [abs_of_nonneg ht]) hq'
  refine h1.eLpNorm_le_eLpNorm_of_integral_rpow_norm_le hq' ?_
  have h := (integrable_and_integral_comp_seminorm_sq_le hμ hp hv
    (φ := fun u ↦ u ^ (q.toReal / 2)) (convexOn_rpow (by linarith))
    ((continuous_rpow_const (by linarith)).lowerSemicontinuous.lowerSemicontinuousOn _) (by
      simp only [hsq]
      exact (memLp_id_gaussianReal' (μ := 0) (v := v) q hq').integrable_norm_rpow hq₀ hq')).2
  simpa only [hsq, id_eq] using h

/-- **Sharp lower moments of a Gaussian seminorm.** Let `μ` be a centred Gaussian measure on a
separable real Banach space and `p` a continuous seminorm with second moment `v`. For `q ≤ 2`,
including the exponents below one, the `L^q` norm of `p` is at least that of a centred real
Gaussian variable of variance `v`. -/
theorem le_eLpNorm_seminorm (hμ : μ[id] = 0) (hp : Continuous p) {v : ℝ≥0}
    (hv : ∫ x, p x ^ 2 ∂μ = v) {q : ℝ≥0∞} (hq : q ≤ 2) :
    eLpNorm id q (gaussianReal 0 v) ≤ eLpNorm p q μ := by
  rcases eq_or_ne q 0 with rfl | hq₀
  · simp [eLpNorm_exponent_zero aestronglyMeasurable_id]
  have hq' : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hq
  have hq2 : q.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hq
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq'
  have hsq (t : ℝ) : (t ^ 2) ^ (q.toReal / 2) = ‖t‖ ^ q.toReal := by
    rw [rpow_div_two_eq_sqrt _ (sq_nonneg t), sqrt_sq_eq_abs, Real.norm_eq_abs]
  have h1 := memLp_id_gaussianReal' (μ := 0) (v := v) q hq'
  refine h1.eLpNorm_le_eLpNorm_of_integral_rpow_norm_le hq' ?_
  have h := (integrable_and_integral_comp_seminorm_sq_le hμ hp hv
    (φ := fun u ↦ -u ^ (q.toReal / 2)) (concaveOn_rpow (by positivity) (by linarith)).neg
    ((continuous_rpow_const (by positivity)).neg.lowerSemicontinuous.lowerSemicontinuousOn _)
    (by simp only [hsq]; exact (h1.integrable_norm_rpow hq₀ hq').neg)).2
  simpa only [hsq, integral_neg, neg_le_neg_iff, id_eq] using h

/-- **Sharp comparison of the moments of a Gaussian seminorm across the second moment.** Let `μ` be
a centred Gaussian measure on a separable real Banach space, `p` a continuous seminorm and
`r ≤ 2 ≤ q < ∞`. With `c s` the `L^s` norm of a standard real Gaussian variable,
`c r * ‖p‖_q ≤ c q * ‖p‖_r`. Equality holds for the absolute value on the real line. -/
theorem eLpNorm_id_mul_eLpNorm_seminorm_le (hμ : μ[id] = 0) (hp : Continuous p) {r q : ℝ≥0∞}
    (hr : r ≤ 2) (hq : 2 ≤ q) (hq' : q ≠ ∞) :
    eLpNorm id r (gaussianReal 0 1) * eLpNorm p q μ ≤
      eLpNorm id q (gaussianReal 0 1) * eLpNorm p r μ := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, ∫ x, p x ^ 2 ∂μ = v :=
    ⟨⟨_, integral_nonneg fun _ ↦ sq_nonneg _⟩, rfl⟩
  calc eLpNorm id r (gaussianReal 0 1) * eLpNorm p q μ
      ≤ eLpNorm id r (gaussianReal 0 1) * eLpNorm id q (gaussianReal 0 v) := by
        gcongr
        exact eLpNorm_seminorm_le hμ hp hv hq hq'
    _ = eLpNorm id q (gaussianReal 0 1) * eLpNorm id r (gaussianReal 0 v) := by
        rw [TauCeti.Probability.eLpNorm_id_gaussianReal_eq_sqrt_mul v q,
          TauCeti.Probability.eLpNorm_id_gaussianReal_eq_sqrt_mul v r]
        ring
    _ ≤ _ := by
        gcongr
        exact le_eLpNorm_seminorm hμ hp hv hr

end ProbabilityTheory.IsGaussian
