/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.SupportLimit
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Topology.MetricSpace.HausdorffDistance.Diameter

/-!
# Measured Gromov–Hausdorff convergence on supports

The common-ambient form of measured Gromov–Hausdorff convergence on the support quotient uses one
metric space and a.e.-measurable isometric embeddings of all the moving and limit carriers. It
requires both Hausdorff edistance convergence of the embedded supports and weak convergence of
the pushed probability measures. For compact carriers with measurable open sets, the equivalent
formulation uses the familiar real Hausdorff distance and needs no separate measurability clauses.

Weak convergence alone gives a one-sided approximation: every point of the limit support is the
limit of points chosen from the embedded moving supports. The moving source supports must carry
their measures, so positive-measure sets meet them and they are nonempty. Thus `Metric.infDist`
describes actual approximation rather than the empty-set convention. Hereditarily Lindelöf spaces,
including compact metric spaces, satisfy this condition automatically.

## Main results

* `TauCeti.TendstoMeasuredGHOnSupports`: common-ambient measured Gromov–Hausdorff convergence on
  the support quotient.
* `TauCeti.tendstoMeasuredGHOnSupports_iff`: the defining common-ambient formula.
* `TauCeti.tendstoMeasuredGHOnSupports_iff_hausdorffDist`: the real-Hausdorff-distance formula
  for compact carriers with measurable open sets.
* `TauCeti.tendsto_infDist_support`: approximation of limit-support points by embedded moving
  supports under isometric realizations.
* `TauCeti.TendstoMeasuredGHOnSupports.tendsto_diam_support`: convergence of support diameters
  on metric carriers.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

universe u v w

namespace TauCeti

/-- Measured Gromov–Hausdorff convergence on the support quotient, in common-ambient form:
the carriers `X n` and `Y` are embedded isometrically in one metric space, the images of the
supports of `μ` and `ν` converge in Hausdorff edistance, and the pushed probability measures
converge weakly. The embeddings are required to be a.e.-measurable so that these are the genuine
pushforwards. Hausdorff edistance remains meaningful for unbounded supports. On compact carriers
with measurable open sets, `tendstoMeasuredGHOnSupports_iff_hausdorffDist` gives the familiar
form with real Hausdorff distance and no measurability clauses. -/
def TendstoMeasuredGHOnSupports {X : ℕ → Type u} [∀ n : ℕ, MetricSpace (X n)]
    [∀ n : ℕ, MeasurableSpace (X n)]
    {Y : Type u} [MetricSpace Y] [MeasurableSpace Y]
    (μ : ∀ n : ℕ, ProbabilityMeasure (X n)) (ν : ProbabilityMeasure Y) : Prop :=
  ∃ (W : Type u) (_ : MetricSpace W) (_ : MeasurableSpace W) (_ : BorelSpace W)
    (φ : ∀ n : ℕ, X n → W) (ψ : Y → W), (∀ n : ℕ, Isometry (φ n)) ∧ Isometry ψ ∧
    (∀ n : ℕ, AEMeasurable (φ n) (μ n)) ∧ AEMeasurable ψ ν ∧
    Tendsto (fun n : ℕ ↦ hausdorffEDist (φ n '' (μ n : Measure (X n)).support)
      (ψ '' (ν : Measure Y).support)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (μ n).map (φ n)) atTop (𝓝 (ν.map ψ))

/-- Characterization of `TendstoMeasuredGHOnSupports` by its defining common-ambient
condition. Use this lemma to construct or take apart a realization. -/
theorem tendstoMeasuredGHOnSupports_iff {X : ℕ → Type u} [∀ n : ℕ, MetricSpace (X n)]
    [∀ n : ℕ, MeasurableSpace (X n)] {Y : Type u} [MetricSpace Y] [MeasurableSpace Y]
    {μ : ∀ n : ℕ, ProbabilityMeasure (X n)} {ν : ProbabilityMeasure Y} :
    TendstoMeasuredGHOnSupports μ ν ↔
      ∃ (W : Type u) (_ : MetricSpace W) (_ : MeasurableSpace W) (_ : BorelSpace W)
        (φ : ∀ n : ℕ, X n → W) (ψ : Y → W), (∀ n : ℕ, Isometry (φ n)) ∧ Isometry ψ ∧
        (∀ n : ℕ, AEMeasurable (φ n) (μ n)) ∧ AEMeasurable ψ ν ∧
        Tendsto (fun n : ℕ ↦ hausdorffEDist (φ n '' (μ n : Measure (X n)).support)
          (ψ '' (ν : Measure Y).support)) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (μ n).map (φ n)) atTop (𝓝 (ν.map ψ)) :=
  Iff.rfl

/-- On compact carriers with measurable open sets, measured Gromov–Hausdorff convergence on
supports is equivalent to its common-ambient formulation with real Hausdorff distance. -/
theorem tendstoMeasuredGHOnSupports_iff_hausdorffDist {X : ℕ → Type u} [∀ n, MetricSpace (X n)]
    [∀ n, CompactSpace (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, OpensMeasurableSpace (X n)]
    {Y : Type u} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : ∀ n : ℕ, ProbabilityMeasure (X n)} {ν : ProbabilityMeasure Y} :
    TendstoMeasuredGHOnSupports μ ν ↔
      ∃ (W : Type u) (_ : MetricSpace W) (_ : MeasurableSpace W) (_ : BorelSpace W)
        (φ : ∀ n : ℕ, X n → W) (ψ : Y → W), (∀ n : ℕ, Isometry (φ n)) ∧ Isometry ψ ∧
        Tendsto (fun n : ℕ ↦ hausdorffDist (φ n '' (μ n : Measure (X n)).support)
          (ψ '' (ν : Measure Y).support)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n : ℕ ↦ (μ n).map (φ n)) atTop (𝓝 (ν.map ψ)) := by
  constructor
  · rintro ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, -, -, hH, hlim⟩
    let _ : MetricSpace W := hW
    let _ : MeasurableSpace W := hWm
    let _ : BorelSpace W := hWb
    refine ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, ?_, hlim⟩
    simpa only [Function.comp_def, hausdorffDist, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hH
  · rintro ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, hH, hlim⟩
    let _ : MetricSpace W := hW
    let _ : MeasurableSpace W := hWm
    let _ : BorelSpace W := hWb
    refine ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, fun n ↦ (hφ n).continuous.aemeasurable,
      hψ.continuous.aemeasurable, ?_, hlim⟩
    have hfin (n : ℕ) : hausdorffEDist (φ n '' (μ n : Measure (X n)).support)
        (ψ '' (ν : Measure Y).support) ≠ ∞ := by
      apply hausdorffEDist_ne_top_of_nonempty_of_bounded
      · exact (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)).image (φ n)
      · exact (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)).image ψ
      · exact (Measure.isClosed_support.isCompact.image (hφ n).continuous).isBounded
      · exact (Measure.isClosed_support.isCompact.image hψ.continuous).isBounded
    apply (ENNReal.tendsto_toReal_zero_iff hfin).1
    simpa only [hausdorffDist, ENNReal.toReal_zero] using hH

/-- If isometries `φ n` and `ψ` push the measures `μ n` weakly to `ν.map ψ`, then every point `y`
of the support of `ν` is approached by the embedded moving supports:
`infDist (ψ y) (φ n '' (μ n).support) → 0`. No Hausdorff convergence is assumed. This is
`MeasureTheory.ProbabilityMeasure.tendsto_infDist_image_support_of_tendsto` specialized to
isometric realizations. Hereditary Lindelöfness makes the source supports conull, so the
`Metric.infDist` conclusion describes actual approximation rather than the empty-set convention. -/
theorem tendsto_infDist_support {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)]
    [∀ n, HereditarilyLindelofSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, OpensMeasurableSpace (X n)] {Y : Type v} {W : Type w} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [PseudoMetricSpace W] [MeasurableSpace W]
    [BorelSpace W] (μ : ∀ n, ProbabilityMeasure (X n)) (ν : ProbabilityMeasure Y)
    {φ : ∀ n, X n → W} {ψ : Y → W} (hφ : ∀ n, Isometry (φ n)) (hψ : Isometry ψ)
    (hlim : Tendsto (fun n ↦ (μ n).map (φ n)) atTop (𝓝 (ν.map ψ))) {y : Y}
    (hy : y ∈ (ν : Measure Y).support) :
    Tendsto (fun n ↦ infDist (ψ y) (φ n '' (μ n : Measure (X n)).support)) atTop (𝓝 0) :=
  ProbabilityMeasure.tendsto_infDist_image_support_of_tendsto
    (fun _ ↦ Measure.support_mem_ae) (fun n ↦ (hφ n).continuous.aemeasurable) hlim (by
      simpa only [ProbabilityMeasure.toMeasure_map] using
        Measure.mem_support_map_of_continuousAt hψ.continuous.aemeasurable
          hψ.continuous.continuousAt hy)

/-- On metric carriers equipped with measurable spaces, measured Gromov–Hausdorff convergence on
supports implies convergence of their diameters; no compactness is assumed. In particular, the
condition fails when the support diameters do not converge, as in the two-point example with
moving support diameter `1` and limit support diameter `0`. -/
theorem TendstoMeasuredGHOnSupports.tendsto_diam_support {X : ℕ → Type u}
    [∀ n : ℕ, MetricSpace (X n)] [∀ n : ℕ, MeasurableSpace (X n)]
    {Y : Type u} [MetricSpace Y] [MeasurableSpace Y]
    {μ : ∀ n : ℕ, ProbabilityMeasure (X n)} {ν : ProbabilityMeasure Y}
    (h : TendstoMeasuredGHOnSupports μ ν) :
    Tendsto (fun n ↦ diam (μ n : Measure (X n)).support) atTop
      (𝓝 (diam (ν : Measure Y).support)) := by
  obtain ⟨W, _, _, _, φ, ψ, hφ, hψ, -, -, hH, -⟩ := tendstoMeasuredGHOnSupports_iff.1 h
  simp_rw [← (hφ _).diam_image, ← hψ.diam_image]
  have hHD : Tendsto (fun n ↦ hausdorffDist (φ n '' (μ n : Measure (X n)).support)
      (ψ '' (ν : Measure Y).support)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, hausdorffDist, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hH
  have hfin : ∀ᶠ n in atTop, hausdorffEDist (φ n '' (μ n : Measure (X n)).support)
      (ψ '' (ν : Measure Y).support) ≠ ∞ := by
    filter_upwards [hH.eventually (Iio_mem_nhds (by simp : (0 : ℝ≥0∞) < 1))] with n hn
    exact ne_top_of_lt hn
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun n ↦ 2 * hausdorffDist (φ n '' (μ n : Measure (X n)).support)
    (ψ '' (ν : Measure Y).support)) (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ?_
  · filter_upwards [hfin] with n hn
    rw [Real.dist_eq]
    exact abs_diam_sub_diam_le_two_mul_hausdorffDist hn
  · simpa using hHD.const_mul (2 : ℝ)

end TauCeti
