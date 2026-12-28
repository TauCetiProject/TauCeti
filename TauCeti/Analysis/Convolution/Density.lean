/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Convolution.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Convolution of real densities

Mathlib describes convolution densities using the lower Lebesgue integral of
`ℝ≥0∞`-valued functions.  For nonnegative real functions whose Bochner convolution exists,
this file identifies that density with the `ENNReal.ofReal` lift of the ordinary real
convolution.  It then packages the corresponding convolution identity for measures presented
by real densities.

These bridges allow pointwise analytic properties of the ordinary convolution, such as
continuity and strict positivity, to be combined with measure-level convolution identities.

## Main results

* `MeasureTheory.lconvolution_ofReal_eq_ofReal_convolution` identifies the lower-integral and
  Bochner convolutions of nonnegative real functions.
* `MeasureTheory.lconvolution_ofReal_apply_eq_ofReal_convolution` is the pointwise version when
  the Bochner convolution exists only at the chosen point.
* `MeasureTheory.conv_withDensity_ofReal_eq_withDensity_convolution` computes the convolution of
  two measures presented by nonnegative real densities.
* `Measurable.lintegral_sub_left` gives measurability of the one-sided convolution density.
* `MeasureTheory.conv_withDensity_eq_withDensity_lintegral`: convolving any s-finite measure `ν`
  with `μ.withDensity k` gives the density `x ↦ ∫⁻ y, k (x - y) ∂ν` with respect to `μ`.
* `MeasureTheory.lintegral_mul_sub_eq_of_continuous`: if `ξ` has a bounded continuous density and is
  independent of `y`, a continuous density of the law of `ξ + g y` weighted by `w y` is given by the
  corresponding integral at every point, and not only almost everywhere.
-/

public section

open Function Set ContinuousLinearMap
open scoped Convolution ENNReal MeasureTheory

namespace MeasureTheory

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] {μ : Measure G} {f g : G → ℝ}

/-- At a point where the Bochner convolution of two nonnegative real functions exists, the
lower-integral convolution of their `ENNReal.ofReal` lifts is its `ENNReal.ofReal` lift. -/
theorem lconvolution_ofReal_apply_eq_ofReal_convolution (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (x : G) (hfg : ConvolutionExistsAt f g x (mul ℝ ℝ) μ) :
    ((fun y ↦ ENNReal.ofReal (f y)) ⋆ₗ[μ] (fun y ↦ ENNReal.ofReal (g y))) x =
      ENNReal.ofReal ((f ⋆[mul ℝ ℝ, μ] g) x) := by
  rw [lconvolution_def, convolution_def,
    ofReal_integral_eq_lintegral_ofReal hfg.integrable
      (.of_forall fun y ↦ mul_nonneg (hf0 y) (hg0 (x - y)))]
  refine lintegral_congr fun y ↦ ?_
  rw [← ENNReal.ofReal_mul (hf0 y)]
  simp only [mul_apply', sub_eq_add_neg, add_comm x]

/-- The lower-integral convolution of the `ENNReal.ofReal` lifts of two nonnegative real
functions is the lift of their Bochner convolution, provided the latter exists everywhere. -/
theorem lconvolution_ofReal_eq_ofReal_convolution (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hfg : ConvolutionExists f g (mul ℝ ℝ) μ) :
    (fun x ↦ ENNReal.ofReal (f x)) ⋆ₗ[μ] (fun x ↦ ENNReal.ofReal (g x)) =
      fun x ↦ ENNReal.ofReal ((f ⋆[mul ℝ ℝ, μ] g) x) := by
  funext x
  exact lconvolution_ofReal_apply_eq_ofReal_convolution hf0 hg0 x (hfg x)

variable [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [μ.IsAddLeftInvariant]

/-- Convolving two measures with nonnegative real densities produces the measure whose real
density is their Bochner convolution, provided the latter exists almost everywhere. -/
theorem conv_withDensity_ofReal_eq_withDensity_convolution (hf : Measurable f)
    (hg : Measurable g) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hfg : ∀ᵐ x ∂μ, ConvolutionExistsAt f g x (mul ℝ ℝ) μ) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∗
        μ.withDensity (fun x ↦ ENNReal.ofReal (g x)) =
      μ.withDensity (fun x ↦ ENNReal.ofReal ((f ⋆[mul ℝ ℝ, μ] g) x)) := by
  rw [conv_withDensity_eq_lconvolution hf.ennreal_ofReal hg.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [hfg] with x hx
  exact lconvolution_ofReal_apply_eq_ofReal_convolution hf0 hg0 x hx

/-- Integrating a measurable kernel `k (x - y)` against an s-finite measure in `y` gives a
measurable function of `x`. -/
theorem _root_.Measurable.lintegral_sub_left {E : Type*} [MeasurableSpace E] [Sub E]
    [MeasurableSub₂ E] {ν : Measure E} [SFinite ν] {k : E → ℝ≥0∞} (hk : Measurable k) :
    Measurable fun x ↦ ∫⁻ y, k (x - y) ∂ν :=
  (hk.comp measurable_sub).lintegral_prod_right'

/-- Convolving an s-finite measure `ν` with `μ.withDensity k`, for a left invariant `μ`, gives the
measure with density `x ↦ ∫⁻ y, k (x - y) ∂ν` with respect to `μ`; `ν` need not have a density. -/
theorem conv_withDensity_eq_withDensity_lintegral (ν : Measure G) [SFinite ν] {k : G → ℝ≥0∞}
    (hk : Measurable k) :
    ν ∗ μ.withDensity k = μ.withDensity fun x ↦ ∫⁻ y, k (x - y) ∂ν := by
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [Measure.lintegral_conv hφ,
    lintegral_withDensity_eq_lintegral_mul _ (hk.lintegral_sub_left (ν := ν)) hφ]
  calc ∫⁻ y, ∫⁻ z, φ (y + z) ∂μ.withDensity k ∂ν
      = ∫⁻ y, ∫⁻ x, k (x - y) * φ x ∂μ ∂ν := lintegral_congr fun y ↦ by
        rw [lintegral_withDensity_eq_lintegral_mul _ hk (by fun_prop),
          ← lintegral_add_left_eq_self (fun x ↦ k (x - y) * φ x) y]
        simp only [Pi.mul_apply, add_sub_cancel_left]
    _ = ∫⁻ x, ∫⁻ y, k (x - y) * φ x ∂ν ∂μ := lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x, ((fun x ↦ ∫⁻ y, k (x - y) ∂ν) * φ) x ∂μ :=
        lintegral_congr fun x ↦ lintegral_mul_const _ (by fun_prop)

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
  refine congrFun ((withDensity_eq_iff_of_continuous (μ := μ) hcont hK).1 ?_) u
  -- the weighted law is the convolution of the image under `g` of `w • ν` with `p • μ`
  have hF : (fun u ↦ ∫⁻ y, w y * p (u - g y) ∂ν) =
      fun u ↦ ∫⁻ x, p (u - x) ∂(ν.withDensity w).map g := by
    ext u
    rw [lintegral_map (by fun_prop) hg, lintegral_withDensity_eq_lintegral_mul _ hw (by fun_prop)]
    simp only [Pi.mul_apply]
  ext s hs
  have hs1 : Measurable (s.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hs
  rw [withDensity_apply K hs, ← h s hs, hF,
    ← conv_withDensity_eq_withDensity_lintegral _ hp.measurable, ← lintegral_indicator_one hs,
    Measure.lintegral_conv hs1, lintegral_map (by fun_prop) hg,
    lintegral_withDensity_eq_lintegral_mul _ hw (by fun_prop), lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun y ↦ ?_
  simp only [Pi.mul_apply]
  rw [lintegral_mul_const _ (by fun_prop), mul_comm]
  simp only [add_comm]

end MeasureTheory
