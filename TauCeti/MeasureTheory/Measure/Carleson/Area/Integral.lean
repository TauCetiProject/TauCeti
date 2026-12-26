/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Cone
public import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar.UpperHalfSpace
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Integrals over nontangential cones

Integrating in `x` the integrals over the cones `Γ_α(x) = {(y, t) | dist y x < α * t}` of a
pseudometric space `X` (`TauCeti.Carleson.coneAt`) exchanges two integrals: `(y, t)` lies in
`Γ_α(x)` exactly when `x` lies in the ball `B(y, α * t)`. The argument is that of
`TauCeti.lintegral_setLIntegral_ball`, which integrates over balls of a fixed radius.

## Main results

* `TauCeti.Carleson.setLIntegral_setLIntegral_coneAt`: for s-finite measures and a measurable
  distance, integrating the integrals of an a.e. measurable `f` over the cones with vertex `x ∈ E`
  is integrating `f (y, t)` against the measure of `B(y, α * t) ∩ E`.
* `TauCeti.Carleson.measurable_measure_ball_mul`: for an s-finite measure and a measurable distance,
  the measure of `B(y, α * t)` is a measurable function of `(y, t)`.
* `TauCeti.Carleson.lintegral_setLIntegral_coneAt_div_measure_ball`: the integrals of
  `f (y, t) / μ (B(y, α * t))` over the cones with vertex `x` integrate to the integral of `f` for
  `dμ(y) dt / t`, if `0 < α`, `μ` is finite on balls, and `X` is second countable with measurable
  open sets. For `f = |F|²` this is the identity `T²₂ = L²(dμ dt / t)` for the area functional
  normalized by `μ (B(y, α * t))`.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti.Carleson

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- **Integration over cones.** Let `μ` and `ν` be s-finite measures on `X` and `X × ℝ`, let the
distance be a measurable function on `X × X`, as it is when `X` is second countable and its open
sets are measurable, and let `f` be `ν`-a.e. measurable. Then integrating over `x ∈ E` the integral
of `f` over the cone `Γ_α(x)` gives the integral of `f (y, t) * μ (B(y, α * t) ∩ E)`, for every
aperture `α` and every set `E`. -/
theorem setLIntegral_setLIntegral_coneAt {ν : Measure (X × ℝ)} [SFinite μ] [SFinite ν]
    (hd : Measurable fun q : X × X => dist q.1 q.2) {f : X × ℝ → ℝ≥0∞}
    (hf : AEMeasurable f ν) (α : ℝ) (E : Set X) :
    ∫⁻ x in E, ∫⁻ p in coneAt α x, f p ∂ν ∂μ = ∫⁻ p, f p * μ (ball p.1 (α * p.2) ∩ E) ∂ν := by
  have hS := measurableSet_setOf_snd_mem_coneAt hd α
  have hball (p : X × ℝ) : MeasurableSet (ball p.1 (α * p.2)) := by
    simpa only [preimage_ofPred_eq, mem_coneAt_iff_mem_ball, ofPred_mem_eq] using
      measurable_prodMk_right (y := p) hS
  have h := lintegral_mul_setLIntegral_eq (κ := μ.restrict E) (R := fun x p => p ∈ coneAt α x)
    (w := 1) hS hf measurable_one.aemeasurable
  simp only [Pi.one_apply, one_mul, ofPred_mem_eq] at h
  rw [h]
  refine lintegral_congr fun p => ?_
  simp only [mem_coneAt_iff_mem_ball, ofPred_mem_eq]
  rw [lintegral_indicator_one (hball p), Measure.restrict_apply (hball p), mul_comm]

/-- Let `μ` be s-finite and let the distance be a measurable function on `X × X`, as it is when `X`
is second countable and its open sets are measurable. Then `(y, t) ↦ μ (B(y, α * t))` is measurable
for every aperture `α`. -/
@[fun_prop]
theorem measurable_measure_ball_mul [SFinite μ] (hd : Measurable fun q : X × X => dist q.1 q.2)
    (α : ℝ) : Measurable fun p : X × ℝ => μ (ball p.1 (α * p.2)) := by
  simpa only [preimage_ofPred_eq, mem_coneAt_iff_mem_ball, ofPred_mem_eq] using
    measurable_measure_prodMk_right (μ := μ) (measurableSet_setOf_snd_mem_coneAt hd α)

/-- **The `T²₂` identity.** Let `X` be second countable with measurable open sets, let `μ` be finite
on balls, and let `0 < α`. For every `f : X × ℝ → ℝ≥0∞`, measurable or not, the integrals of
`f (y, t) / μ (B(y, α * t))` over the cones `Γ_α(x)`, taken for `dμ(y) dt / t`, integrate in `x` to
the integral of `f`. For `f = ‖F ·‖ₑ ^ 2` the inner integral is the square at `x` of the area
functional of `F` of aperture `α`, normalized by `μ (B(y, α * t))`. -/
theorem lintegral_setLIntegral_coneAt_div_measure_ball [OpensMeasurableSpace X]
    [SecondCountableTopology X] (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞)
    {α : ℝ} (hα : 0 < α) (f : X × ℝ → ℝ≥0∞) :
    ∫⁻ x, ∫⁻ p in coneAt α x, f p / μ (ball p.1 (α * p.2)) ∂μ.upperHalfSpaceMeasure ∂μ =
      ∫⁻ p, f p ∂μ.upperHalfSpaceMeasure := by
  have : IsLocallyFiniteMeasure μ :=
      Measure.isLocallyFiniteMeasure_of_forall_measure_ball_ne_top one_pos (fun x => hfin x 1)
  have hswap {g : X × ℝ → ℝ≥0∞} (hg : Measurable g) :
      ∫⁻ x, ∫⁻ p in coneAt α x, g p ∂μ.upperHalfSpaceMeasure ∂μ =
        ∫⁻ p, g p * μ (ball p.1 (α * p.2)) ∂μ.upperHalfSpaceMeasure := by
    simpa only [Measure.restrict_univ, inter_univ] using
      setLIntegral_setLIntegral_coneAt measurable_dist hg.aemeasurable α univ
  refine le_antisymm ?_ ?_
  · -- `g ≤ f / μ(B)` is measurable with the same integral over every set.
    obtain ⟨g, hg, hgf, hint⟩ := exists_measurable_le_forall_setLIntegral_eq
      μ.upperHalfSpaceMeasure fun p => f p / μ (ball p.1 (α * p.2))
    simp_rw [hint, hswap hg]
    exact lintegral_mono fun p => ENNReal.mul_le_of_le_div (hgf p)
  · -- `g ≤ f` is measurable with the same integral, and almost every ball has positive measure.
    obtain ⟨g, hg, hgf, hint⟩ := exists_measurable_le_lintegral_eq μ.upperHalfSpaceMeasure f
    have hsupp : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, p.1 ∈ μ.support := by
      rw [Measure.upperHalfSpaceMeasure_def]
      exact Measure.quasiMeasurePreserving_fst.ae Measure.support_mem_ae
    calc ∫⁻ p, f p ∂μ.upperHalfSpaceMeasure = ∫⁻ p, g p ∂μ.upperHalfSpaceMeasure := hint
      _ = ∫⁻ p, g p / μ (ball p.1 (α * p.2)) * μ (ball p.1 (α * p.2)) ∂μ.upperHalfSpaceMeasure := by
          refine lintegral_congr_ae ?_
          filter_upwards [hsupp, μ.ae_snd_pos_upperHalfSpaceMeasure] with p hp ht
          exact (ENNReal.div_mul_cancel ((Measure.mem_support_iff_forall p.1).1 hp _
            (ball_mem_nhds p.1 (mul_pos hα ht))).ne' (hfin _ _)).symm
      _ = ∫⁻ x, ∫⁻ p in coneAt α x, g p / μ (ball p.1 (α * p.2)) ∂μ.upperHalfSpaceMeasure ∂μ :=
          (hswap (hg.div (measurable_measure_ball_mul measurable_dist α))).symm
      _ ≤ _ := by
          gcongr with x p
          exact hgf p

end TauCeti.Carleson
