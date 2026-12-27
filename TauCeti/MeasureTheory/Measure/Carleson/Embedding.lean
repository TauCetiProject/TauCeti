/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Cone
public import TauCeti.MeasureTheory.Measure.Carleson.Tent
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Topology.Semicontinuity.Ball

/-!
# Carleson's embedding

Let `μ` be a doubling measure with constant `D` on a pseudometric space `X` whose open sets are
measurable, let `μ` be locally finite and positive on nonempty open sets, and let `ν` be a measure
on `X × ℝ`. For `F : X × ℝ → [0, ∞]` let
`N F x = sup {F (y, t) | d(y, x) < t}` be the supremum of `F` over the cone of aperture `1` with
vertex `x`. **Carleson's embedding** is the bound `∫ F dν ≤ D² ‖ν‖_C ∫ N F dμ`, in which the left
integral is over the upper half-space `X × (0, ∞)`.

The proof integrates the bound on the measure of a tent over the superlevel sets of `N F`. If
`ν (S(B)) ≤ C * μ B` for the Carleson box over every ball `B`, the same bound holds with `C` in
place of `‖ν‖_C`, for every doubling `μ`.

It is the tool for the Poisson test for Carleson measures, where `F` is a power of an extension of
a function on `X` to the half-space. The discrete form is for a measure that lives on levels
`X × {t i}`, `t i > 0`, with density `a i` with respect to `μ` on the level `t i`; it is the one for
paraproducts over discrete scales.

## Main results

In the namespace `TauCeti.IsDoubling`:

* `setLIntegral_le_lintegral_biSup_coneAt_of_forall_measure_carlesonBox_le`: the embedding, from a
  bound `ν (S(B)) ≤ C * μ B` on the Carleson boxes over all balls `B`.
* `setLIntegral_le_carlesonNorm_mul_lintegral_biSup_coneAt`: the embedding with the Carleson norm
  of `ν`, for a locally finite `μ` that is positive on nonempty open sets.
* `tsum_lintegral_mul_le_of_forall_sum_setLIntegral_ball_le`: the discrete form.

## References

* L. Carleson, *Interpolations by bounded analytic functions and the corona problem*, Ann. of
  Math. (2) **76** (1962), 547–559.
* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.2.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.IsDoubling

open Carleson

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {D : ℝ≥0}

/-- **Carleson's embedding**, from a bound on Carleson boxes. Let open subsets of `X` be
measurable, let `μ` be a doubling measure with constant `D`, and let `ν` be a measure on `X × ℝ`
whose value on the Carleson box over each ball `B(x, r)`, `r > 0`, is at most `C * μ (B(x, r))`.
Then the integral of any `F : X × ℝ → [0, ∞]`, measurable or not, over the upper half-space is at
most `D² * C` times the integral of `x ↦ sup {F (y, t) | d(y, x) < t}`. -/
theorem setLIntegral_le_lintegral_biSup_coneAt_of_forall_measure_carlesonBox_le
    (hD : IsDoubling μ D) {ν : Measure (X × ℝ)} {C : ℝ≥0∞}
    (hν : ∀ (x : X) (r : ℝ), 0 < r → ν (carlesonBox x r) ≤ C * μ (ball x r)) (F : X × ℝ → ℝ≥0∞) :
    ∫⁻ p in univ ×ˢ Ioi 0, F p ∂ν ≤ D ^ 2 * C * ∫⁻ x, ⨆ p ∈ coneAt 1 x, F p ∂μ := by
  -- It is enough to treat a measurable function below `F` with the same integral.
  obtain ⟨G, hG, hGF, hint⟩ := exists_measurable_le_lintegral_eq (ν.restrict (univ ×ˢ Ioi 0)) F
  have hN : Measurable fun x => ⨆ p ∈ coneAt 1 x, G p :=
    (lowerSemicontinuous_biSup_coneAt 1 G).measurable
  have hanti : Antitone fun s : ℝ => μ {x | ENNReal.ofReal s ≤ ⨆ p ∈ coneAt 1 x, G p} :=
    fun _ _ h => measure_mono fun _ hx => (ENNReal.ofReal_le_ofReal h).trans hx
  calc ∫⁻ p in univ ×ˢ Ioi 0, F p ∂ν
      = ∫⁻ s in Ioi (0 : ℝ), ν.restrict (univ ×ˢ Ioi 0) {p | ENNReal.ofReal s ≤ G p} := by
        rw [hint, lintegral_eq_lintegral_measure_ofReal_le _ hG.aemeasurable]
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), D ^ 2 * C * μ {x | ENNReal.ofReal s ≤ ⨆ p ∈ coneAt 1 x, G p} := by
        refine lintegral_mono fun s => ?_
        rw [Measure.restrict_apply' (MeasurableSet.univ.prod measurableSet_Ioi)]
        -- If `s ≤ G (y, t)` and `t > 0`, then `B(y, t)` lies in the superlevel set of `N G`.
        refine le_trans (measure_mono fun p hp => ?_)
          (hD.measure_tent_le_of_forall_measure_carlesonBox_le hν
            {x | ENNReal.ofReal s ≤ ⨆ p ∈ coneAt 1 x, G p})
        exact mem_tent.2 ⟨(mem_prod.1 hp.2).2, fun x hx => le_trans (b := G p) hp.1 <|
          le_iSup₂_of_le p (mem_coneAt_iff_mem_ball.2 (by rwa [one_mul])) le_rfl⟩
    _ = D ^ 2 * C * ∫⁻ x, ⨆ p ∈ coneAt 1 x, G p ∂μ := by
        rw [lintegral_const_mul _ hanti.measurable,
          ← lintegral_eq_lintegral_measure_ofReal_le μ hN.aemeasurable]
    _ ≤ D ^ 2 * C * ∫⁻ x, ⨆ p ∈ coneAt 1 x, F p ∂μ :=
        mul_le_mul_right (lintegral_mono fun _ => iSup₂_mono fun p _ => hGF p) _

/-- **Carleson's embedding.** Let open subsets of `X` be measurable, and let `μ` be a locally finite
doubling measure with constant `D` that is positive on nonempty open sets. Then, for every measure
`ν` on `X × ℝ` and every `F : X × ℝ → [0, ∞]`, measurable or not, the integral of `F` over the upper
half-space is at most `D² ‖ν‖_C` times the integral of `x ↦ sup {F (y, t) | d(y, x) < t}`, where
`‖ν‖_C` is the Carleson norm of `ν` with respect to `μ`. -/
theorem setLIntegral_le_carlesonNorm_mul_lintegral_biSup_coneAt [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) (ν : Measure (X × ℝ)) (F : X × ℝ → ℝ≥0∞) :
    ∫⁻ p in univ ×ˢ Ioi 0, F p ∂ν ≤
      D ^ 2 * ν.carlesonNorm μ * ∫⁻ x, ⨆ p ∈ coneAt 1 x, F p ∂μ :=
  hD.setLIntegral_le_lintegral_biSup_coneAt_of_forall_measure_carlesonBox_le (fun x _ hr =>
    ν.measure_carlesonBox_le_carlesonNorm_mul μ (measure_ball_pos μ x hr).ne'
      (hD.measure_ball_ne_top x _)) F

/-- **Carleson's embedding on discrete levels.** Let open subsets of `X` be measurable, let `μ` be a
doubling measure with constant `D`, let `t i > 0`, and let `a i : X → [0, ∞]` be a.e. measurable
with `∑ i ∈ s, ∫_{B(x, r)} a i dμ ≤ C * μ (B(x, r))` for all `x`, `r` and all finite sets `s` of
indices with `t i < r`. If `F i y ≤ H x` whenever `d(y, x) < t i`, then
`∑ i, ∫ a i * F i dμ ≤ D² * C * ∫ H dμ`. No measurability of `F i` or `H` is assumed. -/
theorem tsum_lintegral_mul_le_of_forall_sum_setLIntegral_ball_le (hD : IsDoubling μ D)
    {ι : Type*} {t : ι → ℝ} (ht : ∀ i, 0 < t i) {a : ι → X → ℝ≥0∞}
    (ha : ∀ i, AEMeasurable (a i) μ) {C : ℝ≥0∞}
    (hC : ∀ (x : X) (r : ℝ) (s : Finset ι), (∀ i ∈ s, t i < r) →
      ∑ i ∈ s, ∫⁻ y in ball x r, a i y ∂μ ≤ C * μ (ball x r))
    {F : ι → X → ℝ≥0∞} {H : X → ℝ≥0∞} (hF : ∀ i x y, dist y x < t i → F i y ≤ H x) :
    ∑' i, ∫⁻ y, a i y * F i y ∂μ ≤ D ^ 2 * C * ∫⁻ x, H x ∂μ := by
  classical
  have hφ (i : ι) : Measurable fun y : X => (y, t i) := measurable_id.prodMk measurable_const
  have hS : MeasurableSet ((univ : Set X) ×ˢ Ioi (0 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  -- The measure with density `a i` on the level `t i`.
  set ν : Measure (X × ℝ) := Measure.sum fun i => (μ.withDensity (a i)).map fun y => (y, t i)
  have hν (x : X) (r : ℝ) (_ : 0 < r) : ν (carlesonBox x r) ≤ C * μ (ball x r) := by
    rw [Measure.sum_apply _ (measurableSet_carlesonBox x r), tsum_eq_iSup_sum]
    refine iSup_le fun s => le_trans ?_
      (hC x r (s.filter fun i => t i < r) fun i hi => (Finset.mem_filter.1 hi).2)
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Measure.map_apply (hφ i) (measurableSet_carlesonBox x r)]
    split_ifs with h
    · exact (measure_mono fun y hy => mem_ball.2 (mem_carlesonBox.1 (mem_preimage.1 hy)).1).trans_eq
        (withDensity_apply _ measurableSet_ball)
    · exact (measure_mono (t := ∅) fun y hy =>
        h (mem_carlesonBox.1 (mem_preimage.1 hy)).2.2).trans_eq measure_empty
  -- The largest function of `(y, t)` that is at most `H x` whenever `d(y, x) < t`.
  set K : X × ℝ → ℝ≥0∞ := fun p => ⨅ x ∈ ball p.1 p.2, H x
  have hK : Measurable K := (upperSemicontinuous_biInf_ball H).measurable
  calc ∑' i, ∫⁻ y, a i y * F i y ∂μ ≤ ∑' i, ∫⁻ y, a i y * K (y, t i) ∂μ :=
        tsum_le_tsum fun i => lintegral_mono fun y =>
          mul_le_mul_right (le_iInf₂ fun x hx => hF i x y (mem_ball'.1 hx)) _
    _ = ∫⁻ p in univ ×ˢ Ioi 0, K p ∂ν := by
        rw [← lintegral_indicator hS, lintegral_sum_measure]
        refine tsum_congr fun i => ?_
        have hKi : Measurable fun y => (univ ×ˢ Ioi 0).indicator K (y, t i) :=
          (hK.indicator hS).comp (hφ i)
        rw [lintegral_map (hK.indicator hS) (hφ i),
          lintegral_withDensity_eq_lintegral_mul₀ (ha i) hKi.aemeasurable]
        exact lintegral_congr fun y => by simp [ht i]
    _ ≤ D ^ 2 * C * ∫⁻ x, ⨆ p ∈ coneAt 1 x, K p ∂μ :=
        hD.setLIntegral_le_lintegral_biSup_coneAt_of_forall_measure_carlesonBox_le hν K
    _ ≤ D ^ 2 * C * ∫⁻ x, H x ∂μ :=
        mul_le_mul_right (lintegral_mono fun x => iSup₂_le fun p hp => iInf₂_le x
          (by simpa only [one_mul] using mem_coneAt_iff_mem_ball.1 hp)) _

end TauCeti.IsDoubling
