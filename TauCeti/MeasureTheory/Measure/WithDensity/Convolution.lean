/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Analysis.Convolution.Density

/-!
# The continuous density of a weighted sum with an independent variable

Let `ξ` have a bounded continuous density `p` with respect to an invariant measure `μ` on a
commutative topological group, and let `y` have law `ν` and be independent of `ξ`. For an integrable
weight `w` and a measurable function `g`, the law of `ξ + g y` weighted by `w y` has the density
`u ↦ ∫⁻ y, w y * p (u - g y) ∂ν`. This density is continuous, so it equals every other continuous
density of the weighted law at every point, and not only almost everywhere.

## Main results

* `MeasureTheory.lintegral_mul_sub_eq_of_continuous`: a continuous density of the weighted law of
  `ξ + g y` is given by the integral above at every point.
-/

public section

open Function
open scoped ENNReal

namespace MeasureTheory

/-- **The continuous density of a weighted sum with an independent variable.** Let `ξ` have the
bounded continuous density `p` with respect to `μ` and let `y` have law `ν` and be independent of
`ξ`. The function `u ↦ ∫⁻ y, w y * p (u - g y) ∂ν` is a continuous density of the law of `ξ + g y`
weighted by `w y`. So it equals any other continuous density `K` of this weighted law. -/
theorem lintegral_mul_sub_eq_of_continuous {𝓧 E : Type*} [MeasurableSpace 𝓧] [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsOpenPosMeasure]
    {ν : Measure 𝓧} [SFinite ν] {w : 𝓧 → ℝ≥0∞} (hw : Measurable w) (hwi : ∫⁻ y, w y ∂ν ≠ ∞)
    {g : 𝓧 → E} (hg : Measurable g) {p K : E → ℝ≥0∞} (hp : Continuous p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hpC : ∀ x, p x ≤ C) (hK : Continuous K)
    (h : ∀ s, MeasurableSet s →
      ∫⁻ z, s.indicator 1 (z.2 + g z.1) * w z.1 ∂ν.prod (μ.withDensity p) = ∫⁻ u in s, K u ∂μ)
    (u : E) : ∫⁻ y, w y * p (u - g y) ∂ν = K u := by
  have hm : Measurable (uncurry fun (u : E) y ↦ w y * p (u - g y)) :=
    (hw.comp measurable_snd).mul
      (hp.measurable.comp (measurable_fst.sub (hg.comp measurable_snd)))
  have hcont : Continuous fun u ↦ ∫⁻ y, w y * p (u - g y) ∂ν := by
    refine continuous_iff_continuousAt.2 fun u ↦
      tendsto_lintegral_filter_of_dominated_convergence (fun y ↦ w y * C)
        (.of_forall fun u ↦ hm.comp measurable_prodMk_left)
        (.of_forall fun u ↦ .of_forall fun y ↦ mul_le_mul_right (hpC _) _)
        (by rw [lintegral_mul_const _ hw]; exact ENNReal.mul_ne_top hwi hC)
        ((ae_lt_top hw hwi).mono fun y hy ↦ ((ENNReal.continuous_const_mul hy.ne).comp
          (hp.comp (continuous_id.sub continuous_const))).continuousAt)
  refine congrFun (Continuous.ae_eq_iff_eq μ hcont hK |>.1 <|
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hcont.measurable hK.measurable
      fun s hs _ ↦ ?_) u
  -- the weighted law is the convolution of the image under `g` of `w • ν` with `p • μ`
  have hF : (fun u ↦ ∫⁻ y, w y * p (u - g y) ∂ν) =
      fun u ↦ ∫⁻ x, p (u - x) ∂(ν.withDensity w).map g := by
    ext u
    rw [lintegral_map (by fun_prop) hg, lintegral_withDensity_eq_lintegral_mul _ hw (by fun_prop)]
    simp only [Pi.mul_apply]
  have hs1 : Measurable (s.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hs
  rw [← h s hs, hF, ← withDensity_apply _ hs,
    ← conv_withDensity_eq_withDensity_lintegral _ hp.measurable, ← lintegral_indicator_one hs,
    Measure.lintegral_conv hs1, lintegral_map (by fun_prop) hg,
    lintegral_withDensity_eq_lintegral_mul _ hw (by fun_prop), lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun y ↦ ?_
  simp only [Pi.mul_apply]
  rw [lintegral_mul_const _ (by fun_prop), mul_comm]
  simp only [add_comm]

end MeasureTheory
