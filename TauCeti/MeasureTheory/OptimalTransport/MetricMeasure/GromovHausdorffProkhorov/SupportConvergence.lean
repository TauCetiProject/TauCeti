/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Topology.MetricSpace.Kuratowski
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.SupportLimit
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.MetricSpace.HausdorffDistance.Diameter

/-!
# Measured Gromov–Hausdorff convergence on supports

The common-ambient form uses one metric space and isometric embeddings of all the moving and limit
carriers. The general predicate compares the embedded supports, by Hausdorff edistance, and the
pushforward measures, by convergence in distribution, separately. On compact carriers with their
Borel σ-algebras, where every support carries its measure, it is measured Gromov–Hausdorff
convergence on the support quotient: spaces are compared only through the supports of their
measures. In that setting, the equivalent formulation uses the familiar real Hausdorff distance and
needs no separate measurability clauses.

Weak convergence alone gives a one-sided approximation: every point of the limit support is the
limit of points chosen from the embedded moving supports. The moving source supports must carry
their measures, so positive-measure sets meet them and they are nonempty. Thus `Metric.infDist`
describes actual approximation rather than the empty-set convention. Hereditarily Lindelöf spaces,
including compact metric spaces, satisfy this condition automatically.

## Main results

* `TauCeti.TendstoMeasuredGHOnSupports`: separate common-ambient comparison of embedded supports
  by Hausdorff edistance and pushforward measures by convergence in distribution; on compact Borel
  carriers, measured Gromov–Hausdorff convergence on the support quotient, comparing spaces only
  through the supports of their measures.
* `TauCeti.tendstoMeasuredGHOnSupports_iff`: the defining common-ambient formula.
* `TauCeti.tendstoMeasuredGHOnSupports_iff_hausdorffDist`: the real-Hausdorff-distance formula
  for bounded hereditarily Lindelöf carriers with measurable open sets.
* `TauCeti.tendsto_infDist_support`: approximation of limit-support points by embedded moving
  supports under isometric realizations.
* `TauCeti.TendstoMeasuredGHOnSupports.tendsto_diam_support`: convergence of support diameters
  on metric carriers, and `TauCeti.TendstoMeasuredGHOnSupports.tendsto_ediam_support` for their
  extended diameters.
* `TauCeti.tendstoMeasuredGHOnSupports_diracProba_iff`: if the open sets of the separable
  carriers and the singletons of the limit are measurable, convergence to a point mass is
  convergence to `0` of the extended diameters of the supports.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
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
real Hausdorff distance. Compact metric spaces are bounded and hereditarily Lindelöf;
measurable open sets are still required. -/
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
  have hfin {W : Type u} [MetricSpace W] {φ : ∀ n, X n → W} {ψ : Y → W}
      (hφ : ∀ n, Isometry (φ n)) (hψ : Isometry ψ) (n : ℕ) :
      hausdorffEDist (φ n '' (μ n : Measure (X n)).support)
        (ψ '' (ν : Measure Y).support) ≠ ∞ := by
    apply hausdorffEDist_ne_top_of_nonempty_of_bounded
    · exact (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)).image (φ n)
    · exact (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)).image ψ
    · exact (hφ n).lipschitzWith.isBounded_image (Bornology.IsBounded.all _)
    · exact hψ.lipschitzWith.isBounded_image (Bornology.IsBounded.all _)
  constructor
  · rintro ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, hD, hH⟩
    have hlim : Tendsto (fun n : ℕ ↦ (μ n).map (φ n)) atTop (𝓝 (ν.map ψ)) := by
      simpa only [Measure.toProbabilityMeasure_map, ProbabilityMeasure.toProbabilityMeasure_coe]
        using hD.tendsto
    exact ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ,
      (tendsto_hausdorffDist_zero_iff (hfin hφ hψ)).2 hH, hlim⟩
  · rintro ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, hH, hlim⟩
    have hD : TendstoInDistribution φ atTop ψ (fun n ↦ (μ n : Measure (X n)))
        (ν : Measure Y) := by
      refine ⟨fun n ↦ (hφ n).continuous.aemeasurable, hψ.continuous.aemeasurable, ?_⟩
      simpa only [Measure.toProbabilityMeasure_map, ProbabilityMeasure.toProbabilityMeasure_coe]
        using hlim
    exact ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, hD,
      (tendsto_hausdorffDist_zero_iff (hfin hφ hψ)).1 hH⟩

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
  exact Metric.tendsto_diam_of_tendsto_hausdorffEDist hH

/-- Measured Gromov–Hausdorff convergence on supports implies convergence of their extended
diameters `Metric.ediam`, which may be infinite. -/
theorem TendstoMeasuredGHOnSupports.tendsto_ediam_support {X : ℕ → Type u}
    [∀ n : ℕ, MetricSpace (X n)] [∀ n : ℕ, MeasurableSpace (X n)]
    {Y : Type u} [MetricSpace Y] [MeasurableSpace Y]
    {μ : ∀ n : ℕ, ProbabilityMeasure (X n)} {ν : ProbabilityMeasure Y}
    (h : TendstoMeasuredGHOnSupports μ ν) :
    Tendsto (fun n ↦ ediam (μ n : Measure (X n)).support) atTop
      (𝓝 (ediam (ν : Measure Y).support)) := by
  obtain ⟨W, _, _, _, φ, ψ, hφ, hψ, -, hH⟩ := tendstoMeasuredGHOnSupports_iff.1 h
  simp_rw [← (hφ _).ediam_image, ← hψ.ediam_image]
  exact Metric.tendsto_ediam_of_tendsto_hausdorffEDist hH

/-- **Convergence to a point mass on supports.** Probability measures on separable metric spaces
converge on supports to a point mass exactly when the extended diameters of their supports tend to
`0`. The carrier of the point mass plays no role: a sequence that converges to one point mass
converges to every point mass, on any metric space of the same universe whose singletons are
measurable. -/
theorem tendstoMeasuredGHOnSupports_diracProba_iff {X : ℕ → Type u} [∀ n, MetricSpace (X n)]
    [∀ n, SeparableSpace (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, OpensMeasurableSpace (X n)]
    {Y : Type u} [MetricSpace Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {μ : ∀ n, ProbabilityMeasure (X n)} {y : Y} :
    TendstoMeasuredGHOnSupports μ (diracProba y) ↔
      Tendsto (fun n ↦ ediam (μ n : Measure (X n)).support) atTop (𝓝 0) := by
  have hsupp : (diracProba y : Measure Y).support = {y} := by
    refine Subset.antisymm (Measure.support_subset_of_isClosed isClosed_singleton (by simp)) ?_
    rintro _ rfl
    exact (Measure.mem_support_iff_forall _).2 fun U hU ↦ by simp [mem_of_mem_nhds hU]
  refine ⟨fun h ↦ by simpa only [hsupp, ediam_singleton] using h.tendsto_ediam_support, fun h ↦ ?_⟩
  have (n : ℕ) : SecondCountableTopology (X n) := UniformSpace.secondCountable_of_separable _
  have hne (n : ℕ) : (μ n : Measure (X n)).support.Nonempty :=
    Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)
  choose x hx using hne
  -- embed all spaces in `ℓ^∞(ℕ, ℝ) × Y`, the points `x n` of the supports going to the image
  -- `(0, y)` of the atom `y`
  let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) ∞ × Y) := borel _
  have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) ∞ × Y) := ⟨rfl⟩
  let φ n (z : X n) : lp (fun _ : ℕ ↦ ℝ) ∞ × Y :=
    (kuratowskiEmbedding (X n) z - kuratowskiEmbedding (X n) (x n), y)
  let ψ (y' : Y) : lp (fun _ : ℕ ↦ ℝ) ∞ × Y := (0, y')
  have hφ n : Isometry (φ n) := .of_dist_eq fun z z' ↦ by
    simp [φ, Prod.dist_eq, (kuratowskiEmbedding.isometry _).dist_eq]
  have hψ : Isometry ψ := .of_dist_eq fun z z' ↦ by simp [ψ, Prod.dist_eq]
  have hφx n : φ n (x n) = ψ y := by simp [φ, ψ]
  have hψy : (diracProba y).map ψ = diracProba (ψ y) :=
    ProbabilityMeasure.toMeasure_injective (by simp [diracProba_toMeasure, Measure.map_dirac])
  have hdist (n : ℕ) {z : X n} (hz : z ∈ (μ n : Measure (X n)).support) :
      edist (φ n z) (ψ y) ≤ ediam (μ n : Measure (X n)).support := by
    rw [← hφx n, (hφ n).edist_eq]
    exact edist_le_ediam_of_mem hz (hx n)
  refine tendstoMeasuredGHOnSupports_iff.2 ⟨_, inferInstance, inferInstance, inferInstance, φ, ψ,
    hφ, hψ, ⟨fun n ↦ (hφ n).continuous.aemeasurable, aemeasurable_dirac, ?_⟩, ?_⟩
  · have hlim : Tendsto (fun n ↦ (μ n).map (φ n)) atTop (𝓝 ((diracProba y).map ψ)) := by
      rw [hψy]
      refine ProbabilityMeasure.tendsto_diracProba_of_forall_isOpen fun U hU hwU ↦ ?_
      -- `U` contains the images of all but finitely many of the supports, which carry the measures
      obtain ⟨ε, hε, hεU⟩ := EMetric.isOpen_iff.1 hU _ hwU
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h.eventually_lt_const hε] with n hn
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hφ n).continuous.measurable
        hU.measurableSet, eq_comm, ← mem_ae_iff_prob_eq_one
        ((hφ n).continuous.measurable hU.measurableSet)]
      exact Filter.mem_of_superset Measure.support_mem_ae fun z hz ↦
        hεU ((hdist n hz).trans_lt hn)
    simpa only [Measure.toProbabilityMeasure_map, ProbabilityMeasure.toProbabilityMeasure_coe]
      using hlim
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun n ↦ ?_
    rw [hsupp, image_singleton, ← hφx n, ← image_singleton, hausdorffEDist_image (hφ n)]
    simpa [insert_eq_of_mem (hx n)] using
      hausdorffEDist_le_ediam ⟨_, hx n⟩ (singleton_nonempty (x n))

end TauCeti
