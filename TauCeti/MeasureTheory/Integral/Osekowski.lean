/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Integrals.Osekowski
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm

/-!
# Fubini for Osękowski's kernels at random radii

The Mellin kernels evaluated at the norms of two `Lᵖ` functions are integrable jointly
in the underlying variable and the positive scale parameter. Their iterated integrals
therefore equal the integrals of the explicit scalar Mellin formulas. These identities
allow one to integrate scale-by-scale martingale estimates without assuming second
moments of the martingales.

The formulas are written out, as in the scalar integral module. The fibres need only be
seminormed additive groups; the measure need not be finite. The transition exponent two
is excluded because the Mellin representations are singular there.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 349–353.
* A. Osękowski, *Sharp Martingale and Semimartingale Inequalities*, Birkhäuser, 2012.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {f : Ω → E} {g : Ω → F} {p : ℝ}

/-- Below exponent two the weighted radial kernel is integrable jointly in the base
variable and the positive scale, provided both radii have finite `p`th moments. -/
theorem integrable_osekowski_prod_of_lt_two (hp : 1 < p) (h₂ : p < 2)
    (hf : MemLp f (.ofReal p) μ) (hg : MemLp g (.ofReal p) μ) :
    Integrable (fun z : Ω × ℝ ↦ z.2 ^ (p - 1) *
      (if ‖f z.1‖ + ‖g z.1‖ < z.2 then (‖g z.1‖ / z.2) ^ 2 - (‖f z.1‖ / z.2) ^ 2
        else 1 - 2 * (‖f z.1‖ / z.2))) (μ.prod (volume.restrict (Ioi 0))) := by
  have hp₀ : 0 < p := by linarith
  have hfm := hf.aestronglyMeasurable.norm.aemeasurable.comp_fst
    (ν := volume.restrict (Ioi (0 : ℝ)))
  have hgm := hg.aestronglyMeasurable.norm.aemeasurable.comp_fst
    (ν := volume.restrict (Ioi (0 : ℝ)))
  have htm : AEMeasurable (fun z : Ω × ℝ ↦ z.2)
      (μ.prod (volume.restrict (Ioi 0))) := measurable_snd.aemeasurable
  have hm : AEStronglyMeasurable (fun z : Ω × ℝ ↦ z.2 ^ (p - 1) *
      (if ‖f z.1‖ + ‖g z.1‖ < z.2 then (‖g z.1‖ / z.2) ^ 2 - (‖f z.1‖ / z.2) ^ 2
        else 1 - 2 * (‖f z.1‖ / z.2))) (μ.prod (volume.restrict (Ioi 0))) := by
    have hk : Measurable (fun z : ℝ × ℝ × ℝ ↦ z.2.2 ^ (p - 1) *
        (if z.1 + z.2.1 < z.2.2 then (z.2.1 / z.2.2) ^ 2 - (z.1 / z.2.2) ^ 2
          else 1 - 2 * (z.1 / z.2.2))) :=
      Measurable.mul (by fun_prop) (Measurable.ite
        (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))
    exact (hk.comp_aemeasurable (hfm.prodMk (hgm.prodMk htm))).aestronglyMeasurable
  obtain ⟨C, hC⟩ := exists_integral_abs_osekowski_le_of_lt_two hp h₂
  have hfn : MemLp (fun ω ↦ ‖f ω‖) (.ofReal p) μ := by
    simpa only [memLp_iff, eLpNorm_norm_of_seminormedAddGroup _ hf.aestronglyMeasurable] using hf
  have hgn : MemLp (fun ω ↦ ‖g ω‖) (.ofReal p) μ := by
    simpa only [memLp_iff, eLpNorm_norm_of_seminormedAddGroup _ hg.aestronglyMeasurable] using hg
  have hfi : Integrable (fun ω ↦ ‖f ω‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp₀.le, norm_norm] using
      hfn.integrable_norm_rpow (by simp [hp₀]) ENNReal.ofReal_ne_top
  have hgi : Integrable (fun ω ↦ ‖g ω‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp₀.le, norm_norm] using
      hgn.integrable_norm_rpow (by simp [hp₀]) ENNReal.ofReal_ne_top
  apply (integrable_prod_iff hm).2
  refine ⟨Filter.Eventually.of_forall fun ω ↦ ?_, ?_⟩
  · simpa only [IntegrableOn] using integrableOn_osekowski_lt_two
      (x := ‖f ω‖) (y := ‖g ω‖) hp h₂ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  · apply ((hfi.add hgi).const_mul (C : ℝ)).mono' hm.norm.integral_prod_right'
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simpa only [Real.norm_eq_abs, Pi.add_apply] using hC ‖f ω‖ ‖g ω‖ (norm_nonneg _) (norm_nonneg _)

/-- Above exponent two the weighted radial kernel is integrable jointly in the base
variable and the positive scale, provided both radii have finite `p`th moments. -/
theorem integrable_osekowski_prod_of_gt_two (hp : 2 < p)
    (hf : MemLp f (.ofReal p) μ) (hg : MemLp g (.ofReal p) μ) :
    Integrable (fun z : Ω × ℝ ↦ z.2 ^ (p - 1) *
      (if z.2 ≤ ‖f z.1‖ + ‖g z.1‖ then (‖g z.1‖ / z.2 - 1) ^ 2 - (‖f z.1‖ / z.2) ^ 2
        else 0)) (μ.prod (volume.restrict (Ioi 0))) := by
  have hp₀ : 0 < p := by linarith
  have hfm := hf.aestronglyMeasurable.norm.aemeasurable.comp_fst
    (ν := volume.restrict (Ioi (0 : ℝ)))
  have hgm := hg.aestronglyMeasurable.norm.aemeasurable.comp_fst
    (ν := volume.restrict (Ioi (0 : ℝ)))
  have htm : AEMeasurable (fun z : Ω × ℝ ↦ z.2)
      (μ.prod (volume.restrict (Ioi 0))) := measurable_snd.aemeasurable
  have hm : AEStronglyMeasurable (fun z : Ω × ℝ ↦ z.2 ^ (p - 1) *
      (if z.2 ≤ ‖f z.1‖ + ‖g z.1‖ then (‖g z.1‖ / z.2 - 1) ^ 2 - (‖f z.1‖ / z.2) ^ 2
        else 0)) (μ.prod (volume.restrict (Ioi 0))) := by
    have hk : Measurable (fun z : ℝ × ℝ × ℝ ↦ z.2.2 ^ (p - 1) *
        (if z.2.2 ≤ z.1 + z.2.1 then (z.2.1 / z.2.2 - 1) ^ 2 - (z.1 / z.2.2) ^ 2
          else 0)) :=
      Measurable.mul (by fun_prop) (Measurable.ite
        (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))
    exact (hk.comp_aemeasurable (hfm.prodMk (hgm.prodMk htm))).aestronglyMeasurable
  obtain ⟨C, hC⟩ := exists_integral_abs_osekowski_le_of_gt_two hp
  have hfn : MemLp (fun ω ↦ ‖f ω‖) (.ofReal p) μ := by
    simpa only [memLp_iff, eLpNorm_norm_of_seminormedAddGroup _ hf.aestronglyMeasurable] using hf
  have hgn : MemLp (fun ω ↦ ‖g ω‖) (.ofReal p) μ := by
    simpa only [memLp_iff, eLpNorm_norm_of_seminormedAddGroup _ hg.aestronglyMeasurable] using hg
  have hfi : Integrable (fun ω ↦ ‖f ω‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp₀.le, norm_norm] using
      hfn.integrable_norm_rpow (by simp [hp₀]) ENNReal.ofReal_ne_top
  have hgi : Integrable (fun ω ↦ ‖g ω‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp₀.le, norm_norm] using
      hgn.integrable_norm_rpow (by simp [hp₀]) ENNReal.ofReal_ne_top
  apply (integrable_prod_iff hm).2
  refine ⟨Filter.Eventually.of_forall fun ω ↦ ?_, ?_⟩
  · simpa only [IntegrableOn] using integrableOn_osekowski_gt_two
      (x := ‖f ω‖) (y := ‖g ω‖) hp
  · apply ((hfi.add hgi).const_mul (C : ℝ)).mono' hm.norm.integral_prod_right'
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simpa only [Real.norm_eq_abs, Pi.add_apply] using hC ‖f ω‖ ‖g ω‖ (norm_nonneg _) (norm_nonneg _)

variable [SFinite μ]

/-- Integrating the expected lower kernel over positive scales gives the expectation of
its scalar Mellin formula. Both orders of integration are absolutely convergent. -/
theorem integral_integral_osekowski_lt_two (hp : 1 < p) (h₂ : p < 2)
    (hf : MemLp f (.ofReal p) μ) (hg : MemLp g (.ofReal p) μ) :
    (∫ t in Ioi (0 : ℝ), ∫ ω, t ^ (p - 1) *
      (if ‖f ω‖ + ‖g ω‖ < t then (‖g ω‖ / t) ^ 2 - (‖f ω‖ / t) ^ 2
        else 1 - 2 * (‖f ω‖ / t)) ∂μ) =
      ∫ ω, 2 * ((p - 1) * ‖g ω‖ - ‖f ω‖) * (‖f ω‖ + ‖g ω‖) ^ (p - 1) /
        (p * (p - 1) * (2 - p)) ∂μ := by
  rw [← integral_integral_swap (integrable_osekowski_prod_of_lt_two hp h₂ hf hg)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    integral_osekowski_lt_two hp h₂ (add_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- Integrating the expected upper kernel over positive scales gives the expectation of
its scalar Mellin formula. Both orders of integration are absolutely convergent. -/
theorem integral_integral_osekowski_gt_two (hp : 2 < p)
    (hf : MemLp f (.ofReal p) μ) (hg : MemLp g (.ofReal p) μ) :
    (∫ t in Ioi (0 : ℝ), ∫ ω, t ^ (p - 1) *
      (if t ≤ ‖f ω‖ + ‖g ω‖ then (‖g ω‖ / t - 1) ^ 2 - (‖f ω‖ / t) ^ 2 else 0) ∂μ) =
      ∫ ω, 2 * (‖g ω‖ - (p - 1) * ‖f ω‖) * (‖f ω‖ + ‖g ω‖) ^ (p - 1) /
        (p * (p - 1) * (p - 2)) ∂μ := by
  rw [← integral_integral_swap (integrable_osekowski_prod_of_gt_two hp hf hg)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    integral_osekowski_gt_two hp (add_nonneg (norm_nonneg _) (norm_nonneg _)))

end TauCeti
