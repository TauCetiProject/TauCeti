/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Annular.Limits
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.ImproperGeometric
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Geometric cutoffs for the Hilbert principal value

For finite-exponent Bochner `Lᵖ` inputs, convergence of the annular Hilbert integrals
along geometric cutoffs is equivalent, almost everywhere, to convergence along arbitrary
independent positive cutoffs, with the same limit. No UMD assumption is needed for this
reduction. The dilation ratio can be any real number greater than one.

The annular integral folds onto the positive half-line as the integral of
`(πt)⁻¹ • (f(x - t) - f(x + t))`. The short-annulus estimates at Lebesgue points and
at infinity supply the endpoint control needed to pass from geometric to real cutoffs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1, proof of Theorem 5.1.13.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {f : ℝ → X}

omit [CompleteSpace X] in
/-- The odd difference defining the radial Hilbert integrand is integrable between
positive radii whenever the input and its reflection are integrable there. -/
theorem intervalIntegrable_hilbertKernel_smul_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {g : ℝ → X} (hg : IntervalIntegrable g volume a b)
    (hg' : IntervalIntegrable (fun t ↦ g (-t)) volume a b) :
    IntervalIntegrable (fun t ↦ (Real.pi * t)⁻¹ • (g t - g (-t))) volume a b := by
  apply (hg.sub hg').continuousOn_smul
  apply ContinuousOn.inv₀ (by fun_prop)
  intro t ht
  exact mul_ne_zero Real.pi_ne_zero (ne_of_gt ((lt_min ha hb).trans_le ht.1))

omit [CompleteSpace X] in
/-- Fold an annular Hilbert integral onto the positive half-line. The input and its
reflection enter with opposite signs because the Hilbert kernel is odd. -/
theorem integral_hilbertKernel_eq_integral_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g : ℝ → X} (hg : IntegrableOn g {t : ℝ | a ≤ |t| ∧ |t| ≤ b}) :
    (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b}, (Real.pi * t)⁻¹ • g t) =
      ∫ t in a..b, (Real.pi * t)⁻¹ • (g t - g (-t)) := by
  let S := {t : ℝ | a ≤ |t| ∧ |t| ≤ b}
  let h := S.indicator (fun t ↦ (Real.pi * t)⁻¹ • g t)
  have hS : MeasurableSet S := by measurability
  have hi : Integrable h := (integrableOn_hilbertKernel_smul ha hg).integrable_indicator hS
  rw [← integral_indicator hS, integral_eq_setIntegral_Ioi_add_comp_neg hi,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have heq : (fun t ↦ h t + h (-t)) =ᵐ[volume.restrict (Ioi 0)]
      (Icc a b).indicator (fun t ↦ (Real.pi * t)⁻¹ • (g t - g (-t))) := by
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    simp only [h, S, indicator_apply, mem_ofPred_eq, abs_neg, abs_of_pos ht,
      mem_Icc, mul_neg, inv_neg, neg_smul, smul_sub]
    split_ifs <;> simp [sub_eq_add_neg]
  rw [integral_congr_ae heq, setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr (show Icc a b ⊆ Ioi 0 from fun _ ht ↦ ha.trans_le ht.1)]

/-- At a Lebesgue point of a finite-exponent `Lᵖ` input, arbitrary independent Hilbert
cutoffs converge exactly when geometric cutoffs do. The limit is unchanged. -/
theorem tendsto_integral_hilbertKernel_iff_geometric_cutoffs
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hf : MemLp f p volume)
    (x : ℝ)
    (hx : Tendsto (fun r ↦ ⨍ y in Metric.ball x r, ‖f y - f x‖)
      (𝓝[>] 0) (𝓝 0)) {q : ℝ} (hq : 1 < q) (L : X) :
    Tendsto (fun u : ℝ × ℝ ↦ ∫ t in {t : ℝ | u.1 ≤ |t| ∧ |t| ≤ u.2},
        (Real.pi * t)⁻¹ • f (x - t)) (𝓝[>] 0 ×ˢ atTop) (𝓝 L) ↔
      Tendsto (fun u : ℤ × ℤ ↦ ∫ t in {t : ℝ | q ^ u.1 ≤ |t| ∧ |t| ≤ q ^ u.2},
        (Real.pi * t)⁻¹ • f (x - t)) (atBot ×ˢ atTop) (𝓝 L) := by
  let g := fun t ↦ (Real.pi * t)⁻¹ • (f (x - t) - f (x + t))
  have hloc := hf.locallyIntegrable hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hfold {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :=
    integral_hilbertKernel_eq_integral_sub ha hab
      (((hloc.comp_sub_left x).integrableOn_isCompact (isCompact_Icc (a := -b) (b := b))).mono_set
        (fun t ht ↦ abs_le.mp ht.2))
  have heq : (fun u : ℝ × ℝ ↦ ∫ t in {t : ℝ | u.1 ≤ |t| ∧ |t| ≤ u.2},
      (Real.pi * t)⁻¹ • f (x - t)) =ᶠ[𝓝[>] 0 ×ˢ atTop]
      fun u ↦ ∫ t in u.1..u.2, g t := by
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT zero_lt_one)
      (eventually_ge_atTop (1 : ℝ))] with u hu
    simpa only [sub_neg_eq_add] using hfold hu.1.1 (hu.1.2.le.trans hu.2)
  have heqGrid : (fun u : ℤ × ℤ ↦ ∫ t in {t : ℝ | q ^ u.1 ≤ |t| ∧ |t| ≤ q ^ u.2},
      (Real.pi * t)⁻¹ • f (x - t)) =ᶠ[atBot ×ˢ atTop]
      fun u ↦ ∫ t in q ^ u.1..q ^ u.2, g t := by
    filter_upwards [prod_mem_prod (eventually_le_atBot (0 : ℤ))
      (eventually_ge_atTop (0 : ℤ))] with u hu
    simpa only [sub_neg_eq_add] using hfold (zpow_pos hq0 _)
      (zpow_le_zpow_right₀ hq.le (hu.1.trans hu.2))
  have hshort {l : Filter ℝ} (hpos : ∀ᶠ a in l, 0 < a)
      (h : TendstoUniformlyOn (fun a c : ℝ ↦
        ∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ c * a}, (Real.pi * t)⁻¹ • f (x - t))
        (fun _ ↦ 0) l (Icc 1 q)) :
      TendstoUniformlyOn (fun a c ↦ ∫ t in a..c * a, g t) (fun _ ↦ 0) l (Icc 1 q) := by
    apply h.congr
    filter_upwards [hpos] with a ha c hc
    simpa only [sub_neg_eq_add] using hfold ha (le_mul_of_one_le_left ha.le hc.1)
  rw [tendsto_congr' heq, tendsto_congr' heqGrid]
  exact intervalIntegral.tendsto_integral_iff_geometric_cutoffs (f := g) hq
    (fun a b ha hb ↦ by
      simpa only [sub_neg_eq_add] using intervalIntegrable_hilbertKernel_smul_sub ha hb
        ((hloc.comp_sub_left x).integrableOn_isCompact
          (isCompact_uIcc (a := a) (b := b))).intervalIntegrable (by
          have hi := (hloc.integrableOn_isCompact
            (isCompact_uIcc (a := x + a) (b := x + b))).intervalIntegrable
          simpa only [sub_neg_eq_add, add_sub_cancel_left] using hi.comp_add_left x))
    (hshort self_mem_nhdsWithin (by simpa only [Real.coe_toNNReal q hq0.le] using
      tendstoUniformlyOn_integral_hilbertKernel_nhdsGT_zero x (hloc x) hx q.toNNReal))
    (hshort (eventually_gt_atTop 0) (by simpa only [Real.coe_toNNReal q hq0.le] using
      tendstoUniformlyOn_integral_hilbertKernel_atTop hp hp_top hf x q.toNNReal)) L

/-- For a finite-exponent Bochner `Lᵖ` input, the geometric-cutoff criterion holds almost
everywhere, simultaneously for every dilation ratio greater than one and every limit. -/
theorem ae_tendsto_integral_hilbertKernel_iff_geometric_cutoffs
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hf : MemLp f p volume) :
    ∀ᵐ x, ∀ q : ℝ, 1 < q → ∀ L : X,
      (Tendsto (fun u : ℝ × ℝ ↦ ∫ t in {t : ℝ | u.1 ≤ |t| ∧ |t| ≤ u.2},
          (Real.pi * t)⁻¹ • f (x - t)) (𝓝[>] 0 ×ˢ atTop) (𝓝 L) ↔
        Tendsto (fun u : ℤ × ℤ ↦ ∫ t in {t : ℝ | q ^ u.1 ≤ |t| ∧ |t| ≤ q ^ u.2},
          (Real.pi * t)⁻¹ • f (x - t)) (atBot ×ˢ atTop) (𝓝 L)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_ball_norm_sub volume
    (hf.locallyIntegrable hp)] with x hx q hq L
  exact tendsto_integral_hilbertKernel_iff_geometric_cutoffs hp hp_top hf x hx hq L

end TauCeti
