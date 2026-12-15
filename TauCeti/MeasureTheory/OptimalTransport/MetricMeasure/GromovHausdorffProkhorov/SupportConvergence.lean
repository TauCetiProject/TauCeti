/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.SupportLimit

/-!
# Measured Gromov–Hausdorff convergence on supports

The common-ambient form of measured Gromov–Hausdorff convergence on the support quotient uses one
metric space and isometric embeddings of all the moving and limit carriers. It requires both
Hausdorff convergence of the embedded supports and weak convergence of the pushed probability
measures.

Weak convergence alone gives a one-sided approximation: every point of the limit support is the
limit of points chosen from the embedded moving supports. Hereditary Lindelöfness of the sources
ensures that positive-measure sets meet their supports and that their supports are nonempty, so
`Metric.infDist` describes actual approximation rather than the empty-set convention. Compact
metric sources are the main instance.

## Main results

* `TauCeti.TendstoMeasuredGHOnSupports`: common-ambient measured Gromov–Hausdorff convergence on
  the support quotient.
* `TauCeti.tendstoMeasuredGHOnSupports_iff`: the defining common-ambient formula.
* `TauCeti.tendsto_infDist_support`: approximation of limit-support points by embedded moving
  supports under isometric realizations.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric

universe u v w

namespace TauCeti

/-- Measured Gromov–Hausdorff convergence on the support quotient, in common-ambient form:
the carriers `X n` and `Y` are embedded isometrically in one metric space, the images of the
supports of `μ` and `ν` converge in Hausdorff distance, and the pushed probability measures
converge weakly. -/
def TendstoMeasuredGHOnSupports {X : ℕ → Type u} [∀ n : ℕ, MetricSpace (X n)]
    [∀ n : ℕ, CompactSpace (X n)] [∀ n : ℕ, MeasurableSpace (X n)] [∀ n : ℕ, BorelSpace (X n)]
    {Y : Type u} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ∀ n : ℕ, ProbabilityMeasure (X n)) (ν : ProbabilityMeasure Y) : Prop :=
  ∃ (W : Type u) (_ : MetricSpace W) (_ : MeasurableSpace W) (_ : BorelSpace W)
    (φ : ∀ n : ℕ, X n → W) (ψ : Y → W), (∀ n : ℕ, Isometry (φ n)) ∧ Isometry ψ ∧
    Tendsto (fun n : ℕ ↦ hausdorffDist (φ n '' (μ n : Measure (X n)).support)
      (ψ '' (ν : Measure Y).support)) atTop (𝓝 (0 : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ (μ n).map (φ n)) atTop (𝓝 (ν.map ψ))

/-- Characterization of `TendstoMeasuredGHOnSupports` by its defining common-ambient
condition. Use this lemma to construct or take apart a realization. -/
theorem tendstoMeasuredGHOnSupports_iff {X : ℕ → Type u} [∀ n : ℕ, MetricSpace (X n)]
    [∀ n : ℕ, CompactSpace (X n)] [∀ n : ℕ, MeasurableSpace (X n)] [∀ n : ℕ, BorelSpace (X n)]
    {Y : Type u} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ∀ n : ℕ, ProbabilityMeasure (X n)) (ν : ProbabilityMeasure Y) :
    TendstoMeasuredGHOnSupports μ ν ↔
      ∃ (W : Type u) (_ : MetricSpace W) (_ : MeasurableSpace W) (_ : BorelSpace W)
        (φ : ∀ n : ℕ, X n → W) (ψ : Y → W), (∀ n : ℕ, Isometry (φ n)) ∧ Isometry ψ ∧
        Tendsto (fun n : ℕ ↦ hausdorffDist (φ n '' (μ n : Measure (X n)).support)
          (ψ '' (ν : Measure Y).support)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n : ℕ ↦ (μ n).map (φ n)) atTop (𝓝 (ν.map ψ)) :=
  Iff.rfl

/-- The general lemma
`MeasureTheory.ProbabilityMeasure.tendsto_infDist_image_support_of_tendsto`, specialized to
isometric realizations as in the Gromov–Hausdorff–Prokhorov comparisons. For maps satisfying its
weaker measurability and continuity hypotheses, use that general lemma directly. Here every point
of the limit support is approximated by points of the embedded moving supports. -/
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
    (fun n ↦ (hφ n).continuous.measurable.aemeasurable) hψ.continuous.measurable.aemeasurable
    hlim hψ.continuous.continuousAt hy

end TauCeti
