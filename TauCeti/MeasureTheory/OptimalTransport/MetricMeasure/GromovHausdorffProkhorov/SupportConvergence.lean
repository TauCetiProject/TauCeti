/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Support

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.SupportLimit
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Topology.MetricSpace.HausdorffDistance.Diameter

/-!
# Measured Gromov–Hausdorff convergence on supports

Measured Gromov–Hausdorff convergence on the support quotient compares spaces only through the
supports of their measures. The common-ambient form uses one metric space and isometric embeddings
of all the moving and limit carriers. It requires both Hausdorff edistance convergence of the
embedded supports and convergence in distribution. For compact carriers with measurable open sets,
the equivalent formulation uses the familiar real Hausdorff distance and needs no separate
measurability clauses.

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
  for bounded hereditarily Lindelöf carriers with measurable open sets.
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

/-- Measured Gromov–Hausdorff convergence on supports, in common-ambient form: the carriers `X n`
and `Y` are embedded isometrically in one metric space, their embeddings converge in distribution,
and the images of the supports of `μ` and `ν` converge in Hausdorff edistance. Convergence in
distribution includes a.e.-measurability, so the pushed measures are genuine, and weak convergence
of those pushforwards. Hausdorff edistance remains meaningful for unbounded supports. On compact
carriers with measurable open sets, `tendstoMeasuredGHOnSupports_iff_hausdorffDist` gives the
familiar form with real Hausdorff distance and no measurability clauses. -/
def TendstoMeasuredGHOnSupports {X : ℕ → Type u} [∀ n : ℕ, MetricSpace (X n)]
    [∀ n : ℕ, MeasurableSpace (X n)]
    {Y : Type u} [MetricSpace Y] [MeasurableSpace Y]
    (μ : ∀ n : ℕ, ProbabilityMeasure (X n)) (ν : ProbabilityMeasure Y) : Prop :=
  ∃ (W : Type u) (_ : MetricSpace W) (_ : MeasurableSpace W) (_ : BorelSpace W)
    (φ : ∀ n : ℕ, X n → W) (ψ : Y → W), (∀ n : ℕ, Isometry (φ n)) ∧ Isometry ψ ∧
    TendstoInDistribution φ atTop ψ (fun n ↦ (μ n : Measure (X n))) (ν : Measure Y) ∧
    Tendsto (fun n : ℕ ↦ hausdorffEDist (φ n '' (μ n : Measure (X n)).support)
      (ψ '' (ν : Measure Y).support)) atTop (𝓝 0)

/-- Characterization of `TendstoMeasuredGHOnSupports` by its defining common-ambient
condition. Use this lemma to construct or take apart a realization. -/
theorem tendstoMeasuredGHOnSupports_iff {X : ℕ → Type u} [∀ n : ℕ, MetricSpace (X n)]
    [∀ n : ℕ, MeasurableSpace (X n)] {Y : Type u} [MetricSpace Y] [MeasurableSpace Y]
    {μ : ∀ n : ℕ, ProbabilityMeasure (X n)} {ν : ProbabilityMeasure Y} :
    TendstoMeasuredGHOnSupports μ ν ↔
      ∃ (W : Type u) (_ : MetricSpace W) (_ : MeasurableSpace W) (_ : BorelSpace W)
        (φ : ∀ n : ℕ, X n → W) (ψ : Y → W), (∀ n : ℕ, Isometry (φ n)) ∧ Isometry ψ ∧
        TendstoInDistribution φ atTop ψ (fun n ↦ (μ n : Measure (X n))) (ν : Measure Y) ∧
        Tendsto (fun n : ℕ ↦ hausdorffEDist (φ n '' (μ n : Measure (X n)).support)
          (ψ '' (ν : Measure Y).support)) atTop (𝓝 0) :=
  Iff.rfl

/-- On bounded hereditarily Lindelöf carriers with measurable open sets, measured
Gromov–Hausdorff convergence on supports is equivalent to its common-ambient formulation with
real Hausdorff distance. Compact metric carriers have both properties and are the roadmap's
setting. -/
theorem tendstoMeasuredGHOnSupports_iff_hausdorffDist {X : ℕ → Type u} [∀ n, MetricSpace (X n)]
    [∀ n, BoundedSpace (X n)] [∀ n, HereditarilyLindelofSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, OpensMeasurableSpace (X n)]
    {Y : Type u} [MetricSpace Y] [BoundedSpace Y] [HereditarilyLindelofSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : ∀ n : ℕ, ProbabilityMeasure (X n)} {ν : ProbabilityMeasure Y} :
    TendstoMeasuredGHOnSupports μ ν ↔
      ∃ (W : Type u) (_ : MetricSpace W) (_ : MeasurableSpace W) (_ : BorelSpace W)
        (φ : ∀ n : ℕ, X n → W) (ψ : Y → W), (∀ n : ℕ, Isometry (φ n)) ∧ Isometry ψ ∧
        Tendsto (fun n : ℕ ↦ hausdorffDist (φ n '' (μ n : Measure (X n)).support)
          (ψ '' (ν : Measure Y).support)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n : ℕ ↦ (μ n).map (φ n)) atTop (𝓝 (ν.map ψ)) := by
  constructor
  · rintro ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, hD, hH⟩
    have hlim : Tendsto (fun n : ℕ ↦ (μ n).map (φ n)) atTop (𝓝 (ν.map ψ)) := by
      simpa only [Measure.toProbabilityMeasure_map, ProbabilityMeasure.toProbabilityMeasure_coe]
        using hD.tendsto
    refine ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, ?_, hlim⟩
    simpa only [Function.comp_def, hausdorffDist, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hH
  · rintro ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, hH, hlim⟩
    have hD : TendstoInDistribution φ atTop ψ (fun n ↦ (μ n : Measure (X n)))
        (ν : Measure Y) := by
      refine ⟨fun n ↦ (hφ n).continuous.aemeasurable, hψ.continuous.aemeasurable, ?_⟩
      simpa only [Measure.toProbabilityMeasure_map, ProbabilityMeasure.toProbabilityMeasure_coe]
        using hlim
    refine ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, hD, ?_⟩
    have hfin (n : ℕ) : hausdorffEDist (φ n '' (μ n : Measure (X n)).support)
        (ψ '' (ν : Measure Y).support) ≠ ∞ := by
      apply hausdorffEDist_ne_top_of_nonempty_of_bounded
      · exact (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)).image (φ n)
      · exact (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)).image ψ
      · exact (hφ n).lipschitzWith.isBounded_image (Bornology.IsBounded.all _)
      · exact hψ.lipschitzWith.isBounded_image (Bornology.IsBounded.all _)
    apply (ENNReal.tendsto_toReal_zero_iff hfin).1
    simpa only [hausdorffDist, ENNReal.toReal_zero] using hH

/-- If the pushforwards `(μ n).map (φ n)` along isometries `φ n` converge weakly to `ν.map ψ`
for an isometry `ψ`, then every point `y` of the support of `ν` is approached by the embedded
moving supports:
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

/-- Measured Gromov–Hausdorff convergence on supports implies convergence of their real diameters
`Metric.diam`, which is `0` on unbounded sets. For `{0, 1}` with points at distance `1`, the
measures `μ n = (1 - 1/(n+2)) δ₀ + (1/(n+2)) δ₁` converge weakly to `δ₀`, but their support
diameters are `1` while the limit support diameter is `0`, so the condition fails. -/
theorem TendstoMeasuredGHOnSupports.tendsto_diam_support {X : ℕ → Type u}
    [∀ n : ℕ, MetricSpace (X n)] [∀ n : ℕ, MeasurableSpace (X n)]
    {Y : Type u} [MetricSpace Y] [MeasurableSpace Y]
    {μ : ∀ n : ℕ, ProbabilityMeasure (X n)} {ν : ProbabilityMeasure Y}
    (h : TendstoMeasuredGHOnSupports μ ν) :
    Tendsto (fun n ↦ diam (μ n : Measure (X n)).support) atTop
      (𝓝 (diam (ν : Measure Y).support)) := by
  obtain ⟨W, _, _, _, φ, ψ, hφ, hψ, -, hH⟩ := tendstoMeasuredGHOnSupports_iff.1 h
  simp_rw [← (hφ _).diam_image, ← hψ.diam_image]
  have hHD : Tendsto (fun n ↦ hausdorffDist (φ n '' (μ n : Measure (X n)).support)
      (ψ '' (ν : Measure Y).support)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, hausdorffDist, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hH
  have hfin : ∀ᶠ n in atTop, hausdorffEDist (φ n '' (μ n : Measure (X n)).support)
      (ψ '' (ν : Measure Y).support) ≠ ∞ := hH.eventually_ne ENNReal.zero_ne_top
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun n ↦ 2 * hausdorffDist (φ n '' (μ n : Measure (X n)).support)
    (ψ '' (ν : Measure Y).support)) (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ?_
  · filter_upwards [hfin] with n hn
    rw [Real.dist_eq]
    exact abs_diam_sub_diam_le_two_mul_hausdorffDist hn
  · simpa using hHD.const_mul (2 : ℝ)

end TauCeti
