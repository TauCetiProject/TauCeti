/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.MeasureTheory.Integral.Lebesgue.AntitoneWeight

/-!
# Integrated distribution functions and nonincreasing convex test functions

For a measure `μ` on `ℝ` write `F_μ(t) = μ (-∞, t]` for its distribution function. This file
compares two measures `μ`, `ν` through their *integrated* distribution functions: the hypothesis

`∫_{t < T} μ (-∞, t] dt ≤ ∫_{t < T} ν (-∞, t] dt` for every `T`

is exactly the inequality `∫ (T - t)₊ dμ ≤ ∫ (T - t)₊ dν` between the integrals of the hinges
`t ↦ (T - t)₊`, by the layer-cake formula. For measures carried by `(0, ∞)` it implies

`∫ f dμ ≤ ∫ f dν`

for every function `f` that is convex on `(0, ∞)` and tends to `0` at `+∞`: such an `f` is
nonincreasing and is a positive superposition of hinges. Pointwise domination `F_μ ≤ F_ν` is not
needed; the integrated hypothesis is strictly weaker. For instance `μ = δ₁` and
`ν = (δ_{1/2} + δ_{3/2}) / 2` satisfy the integrated hypothesis, but `μ (0, t] > ν (0, t]` for
`1 ≤ t < 3/2`.

The integrated order is preserved by multiplicative convolution with any measure carried by
`(0, ∞)`, because the hinge `t ↦ (T - t y)₊` is `y` times the hinge `t ↦ (T / y - t)₊`. Hence it
passes to multiplicative convolutions of finitely many measures, one factor at a time.

All statements are about Lebesgue integrals of `ℝ≥0∞`-valued functions, so no finiteness of the
measures or of the integrals is assumed.

These comparisons are the positivity behind Oesterlé's form of Goldfeld's effective lower bound
for class numbers of imaginary quadratic fields: there the kernels are the inverse Mellin kernels,
equal to `x^{-a} (log (1/x))^{m-1} / (m-1)!` for `0 < x ≤ 1` and to `0` for all other `x`
(`TauCeti.logPowerKernel`), and the measures are lattice-point counting measures, compared with
explicit measures through their integrated distribution functions.

## Main results

* `MeasureTheory.Measure.lintegral_ofReal_sub_eq_setLIntegral_Iio`: the hinge identity
  `∫ (u - t)₊ dμ = ∫_{s < u} μ (-∞, s] ds`.
* `MeasureTheory.Measure.lintegral_ofReal_sub_eq_setLIntegral_Ioi`: the mirror identity
  `∫ (t - l)₊ dμ = ∫_{s > l} μ (s, ∞) ds`.
* `ConvexOn.lintegral_ofReal_eq_lintegral_neg_derivWithin_mul_measure_Iic`: for `f` convex on
  `(0, ∞)` with limit `0` at `+∞` and `μ` carried by `(0, ∞)`, `∫ f dμ = ∫ (-f'₊(v)) μ (-∞, v] dv`.
* `TauCeti.lintegral_le_lintegral_of_convexOn`: the comparison of integrals of convex functions
  vanishing at `+∞`.
* `TauCeti.setLIntegral_Iio_mconv_le`, `TauCeti.setLIntegral_Iio_mconv_mconv_le`: the integrated
  order is preserved by multiplicative convolution.

## References

* J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki,
  exposé 631 (1984), Astérisque 121–122 (1985), 309–323, §3.3, Lemma 3 and Examples 1–2,
  pp. 315–316.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

/-- **The hinge identity.** For every measure `μ` on `ℝ`,
`∫ (u - t)₊ dμ(t) = ∫_{s < u} μ (-∞, s] ds`. -/
theorem _root_.MeasureTheory.Measure.lintegral_ofReal_sub_eq_setLIntegral_Iio (μ : Measure ℝ)
    (u : ℝ) : ∫⁻ t, ENNReal.ofReal (u - t) ∂μ = ∫⁻ s in Iio u, μ (Iic s) := by
  have h := lintegral_eq_lintegral_meas_le μ (f := fun t ↦ max (u - t) 0)
    (ae_of_all _ fun _ ↦ le_max_right _ _) (by fun_prop)
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, sup_of_le_left] at h
  rw [h, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Iio,
    ← lintegral_sub_left_eq_self _ u]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : s < u
  · have hset : {t | u - s ≤ max (u - t) 0} = Iic s := by
      ext t
      rw [mem_ofPred_eq, le_max_iff, or_iff_left (sub_pos.2 hs).not_ge, sub_le_sub_iff_left,
        mem_Iic]
    rw [indicator_of_mem (mem_Ioi.2 (sub_pos.2 hs)), indicator_of_mem (mem_Iio.2 hs), hset]
  · simp [hs]

/-- **The mirror hinge identity.** For every measure `μ` on `ℝ`,
`∫ (t - l)₊ dμ(t) = ∫_{s > l} μ (s, ∞) ds`. -/
theorem _root_.MeasureTheory.Measure.lintegral_ofReal_sub_eq_setLIntegral_Ioi (μ : Measure ℝ)
    (l : ℝ) : ∫⁻ t, ENNReal.ofReal (t - l) ∂μ = ∫⁻ s in Ioi l, μ (Ioi s) := by
  have h := lintegral_eq_lintegral_meas_lt μ (f := fun t ↦ max (t - l) 0)
    (ae_of_all _ fun _ ↦ le_max_right _ _) (by fun_prop)
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, sup_of_le_left] at h
  rw [h, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_sub_right_eq_self _ l]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : l < s
  · have hset : {t | s - l < max (t - l) 0} = Ioi s := by
      ext t
      rw [mem_ofPred_eq, lt_max_iff, or_iff_left (sub_pos.2 hs).not_gt, sub_lt_sub_iff_right,
        mem_Ioi]
    rw [indicator_of_mem (mem_Ioi.2 (sub_pos.2 hs)), indicator_of_mem (mem_Ioi.2 hs), hset]
  · simp [hs]

section Convex

variable {f : ℝ → ℝ}

/-- For a measure `μ` carried by `(0, ∞)` and `f` convex on `(0, ∞)` with limit `0` at `+∞`,
Tonelli gives `∫ f dμ = ∫ (-f'₊(v)) μ (-∞, v] dv`, where `f'₊` is the right derivative. -/
theorem _root_.ConvexOn.lintegral_ofReal_eq_lintegral_neg_derivWithin_mul_measure_Iic
    (hconv : ConvexOn ℝ (Ioi 0) f)
    (hlim : Tendsto f atTop (𝓝 0)) {μ : Measure ℝ} [SFinite μ] (hμ : μ (Iic 0) = 0) :
    ∫⁻ t, ENNReal.ofReal (f t) ∂μ =
      ∫⁻ v, ENNReal.ofReal (-derivWithin f (Ioi v) v) * μ (Iic v) := by
  set G : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (-derivWithin f (Ioi v) v)
  have hG : Measurable G := by fun_prop
  set D : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hD : MeasurableSet D := measurableSet_le measurable_fst measurable_snd
  calc ∫⁻ t, ENNReal.ofReal (f t) ∂μ = ∫⁻ t, (∫⁻ v, D.indicator (fun p ↦ G p.2) (t, v)) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [(measure_eq_zero_iff_ae_notMem.mp hμ).mono fun _ ↦ not_le.mp] with t ht
        have : (fun v ↦ D.indicator (fun p ↦ G p.2) (t, v)) = (Ici t).indicator G := by
          ext v; simp [D, indicator_apply]
        rw [this, lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm,
          hconv.ofReal_eq_setLIntegral_Ioi_neg_derivWithin hlim ht]
    _ = ∫⁻ v, ∫⁻ t, D.indicator (fun p ↦ G p.2) (t, v) ∂μ :=
        lintegral_lintegral_swap (f := fun t v ↦ D.indicator (fun p ↦ G p.2) (t, v))
          ((hG.comp measurable_snd).indicator hD).aemeasurable
    _ = ∫⁻ v, G v * μ (Iic v) := by
        congr 1 with v
        have : (fun t ↦ D.indicator (fun p ↦ G p.2) (t, v)) = (Iic v).indicator fun _ ↦ G v := by
          ext t; simp [D, indicator_apply]
        rw [this, lintegral_indicator_const measurableSet_Iic]

/-- **Comparison of integrals of convex functions vanishing at infinity.** Let `μ` and `ν` be
measures carried by `(0, ∞)` whose integrated distribution functions satisfy
`∫_{t < T} μ (-∞, t] dt ≤ ∫_{t < T} ν (-∞, t] dt` for every `T`. Then `∫ f dμ ≤ ∫ f dν` for every
function `f` that is convex on `(0, ∞)` and tends to `0` at `+∞` (such an `f` is nonincreasing and
nonnegative on `(0, ∞)`). -/
theorem lintegral_le_lintegral_of_convexOn {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    (hμ : μ (Iic 0) = 0) (hν : ν (Iic 0) = 0)
    (h : ∀ T, ∫⁻ t in Iio T, μ (Iic t) ≤ ∫⁻ t in Iio T, ν (Iic t))
    (hconv : ConvexOn ℝ (Ioi 0) f) (hlim : Tendsto f atTop (𝓝 0)) :
    ∫⁻ t, ENNReal.ofReal (f t) ∂μ ≤ ∫⁻ t, ENNReal.ofReal (f t) ∂ν := by
  set g : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (-derivWithin f (Ioi v) v)
  have hcdf (κ : Measure ℝ) : Measurable fun v ↦ κ (Iic v) :=
    Monotone.measurable fun _ _ hvw ↦ measure_mono (Iic_subset_Iic.mpr hvw)
  -- both distribution functions vanish on `(-∞, 0]`
  have hzero {κ : Measure ℝ} (hκ : κ (Iic 0) = 0) {v : ℝ} (hv : v ≤ 0) : κ (Iic v) = 0 :=
    measure_mono_null (Iic_subset_Iic.mpr hv) hκ
  have hIoi {κ : Measure ℝ} (hκ : κ (Iic 0) = 0) :
      ∫⁻ v, g v * κ (Iic v) = ∫⁻ v in Ioi 0, g v * κ (Iic v) :=
    (setLIntegral_eq_of_support_subset (Function.support_subset_iff'.mpr fun v hv ↦ by
      rw [hzero hκ (not_lt.mp hv), mul_zero])).symm
  have hIoc {κ : Measure ℝ} (hκ : κ (Iic 0) = 0) {t : ℝ} (ht : 0 < t) :
      ∫⁻ v in Ioc 0 t, κ (Iic v) = ∫⁻ v in Iio t, κ (Iic v) := by
    rw [setLIntegral_congr Iio_ae_eq_Iic, ← Iic_union_Ioc_eq_Iic ht.le,
      lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl),
      setLIntegral_congr_fun measurableSet_Iic fun v (hv : v ≤ 0) ↦ hzero hκ hv, lintegral_zero,
      zero_add]
  rw [hconv.lintegral_ofReal_eq_lintegral_neg_derivWithin_mul_measure_Iic hlim hμ,
    hconv.lintegral_ofReal_eq_lintegral_neg_derivWithin_mul_measure_Iic hlim hν, hIoi hμ, hIoi hν]
  -- the weight `-f'₊` is nonincreasing, so Hardy's lemma applies
  refine setLIntegral_Ioi_mul_le_of_antitoneOn (hcdf μ).aemeasurable (hcdf ν).aemeasurable
    (fun x hx y hy hxy ↦ ENNReal.ofReal_le_ofReal (neg_le_neg ?_)) fun t ht ↦ ?_
  · exact hconv.monotoneOn_rightDeriv (by rwa [interior_Ioi]) (by rwa [interior_Ioi]) hxy
  · rw [hIoc hμ ht, hIoc hν ht]
    exact h t

end Convex

section Convolution

/-- **The integrated order is preserved by multiplicative convolution.** If
`∫_{t < T} μ (-∞, t] dt ≤ ∫_{t < T} ν (-∞, t] dt` for every `T`, then the same holds for
`μ ∗ₘ ρ` and `ν ∗ₘ ρ`, for every measure `ρ` carried by `(0, ∞)`. -/
theorem setLIntegral_Iio_mconv_le {μ ν ρ : Measure ℝ} [SFinite μ] [SFinite ν] [SFinite ρ]
    (hρ : ρ (Iic 0) = 0) (h : ∀ T, ∫⁻ t in Iio T, μ (Iic t) ≤ ∫⁻ t in Iio T, ν (Iic t))
    (T : ℝ) : ∫⁻ t in Iio T, (μ ∗ₘ ρ) (Iic t) ≤ ∫⁻ t in Iio T, (ν ∗ₘ ρ) (Iic t) := by
  -- in hinge form, `∫ (T - z)₊ d(κ ∗ₘ ρ)(z) = ∫∫ (T - x y)₊ dκ(x) dρ(y)`
  have hhinge (κ : Measure ℝ) [SFinite κ] : ∫⁻ t in Iio T, (κ ∗ₘ ρ) (Iic t) =
      ∫⁻ y, ∫⁻ x, ENNReal.ofReal (T - x * y) ∂κ ∂ρ := by
    rw [← Measure.lintegral_ofReal_sub_eq_setLIntegral_Iio,
      Measure.lintegral_mconv_symm (by fun_prop)]
  rw [hhinge μ, hhinge ν]
  refine lintegral_mono_ae ?_
  filter_upwards [(measure_eq_zero_iff_ae_notMem.mp hρ).mono fun _ ↦ not_le.mp] with y hy
  -- for `y > 0`, `(T - x y)₊ = y (T / y - x)₊`
  have hscale (κ : Measure ℝ) : ∫⁻ x, ENNReal.ofReal (T - x * y) ∂κ =
      ENNReal.ofReal y * ∫⁻ x, ENNReal.ofReal (T / y - x) ∂κ := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    congr 1 with x
    rw [← ENNReal.ofReal_mul hy.le, mul_sub, mul_div_cancel₀ _ hy.ne', mul_comm y]
  rw [hscale μ, hscale ν, Measure.lintegral_ofReal_sub_eq_setLIntegral_Iio,
    Measure.lintegral_ofReal_sub_eq_setLIntegral_Iio]
  exact mul_le_mul_right (h _) _

/-- The integrated order passes to multiplicative convolutions: if it holds between `μ₁` and `ν₁`
and between `μ₂` and `ν₂`, with `μ₂` and `ν₁` carried by `(0, ∞)`, then it holds between
`μ₁ ∗ₘ μ₂` and `ν₁ ∗ₘ ν₂`. -/
theorem setLIntegral_Iio_mconv_mconv_le {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    [SFinite ν₁] [SFinite ν₂] (hμ₂ : μ₂ (Iic 0) = 0) (hν₁ : ν₁ (Iic 0) = 0)
    (h₁ : ∀ T, ∫⁻ t in Iio T, μ₁ (Iic t) ≤ ∫⁻ t in Iio T, ν₁ (Iic t))
    (h₂ : ∀ T, ∫⁻ t in Iio T, μ₂ (Iic t) ≤ ∫⁻ t in Iio T, ν₂ (Iic t)) (T : ℝ) :
    ∫⁻ t in Iio T, (μ₁ ∗ₘ μ₂) (Iic t) ≤ ∫⁻ t in Iio T, (ν₁ ∗ₘ ν₂) (Iic t) := by
  refine (setLIntegral_Iio_mconv_le hμ₂ h₁ T).trans ?_
  rw [Measure.mconv_comm ν₁ μ₂, Measure.mconv_comm ν₁ ν₂]
  exact setLIntegral_Iio_mconv_le hν₁ h₂ T

end Convolution

end TauCeti
