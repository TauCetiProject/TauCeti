/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.MetricSpace.GromovHausdorff
public import TauCeti.MeasureTheory.Measure.Support

import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.SupportLimit
import TauCeti.Topology.MetricSpace.GromovHausdorff.Basic
import TauCeti.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.MetricSpace.HausdorffDistance.Diameter
import TauCeti.Topology.MetricSpace.Isometry.Group
import TauCeti.Topology.MetricSpace.Kuratowski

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

If the supports of a convergent sequence and of its limit are compact and nonempty, the supports
converge in the Gromov–Hausdorff space. So if the measures have full support on nonempty compact
carriers and these carriers converge to the carrier `Y` of the limit measure, then the limit
measure has full support too. Convergence on supports does not control the carriers: on metric
spaces with measurable points, any sequence of point masses converges to any point mass.

## Main results

* `TauCeti.TendstoMeasuredGHOnSupports`: separate common-ambient comparison of embedded supports
  by Hausdorff edistance and pushforward measures by convergence in distribution; on compact Borel
  carriers, measured Gromov–Hausdorff convergence on the support quotient, comparing spaces only
  through the supports of their measures.
* `TauCeti.tendstoMeasuredGHOnSupports_iff`: the defining common-ambient formula.
* `TauCeti.tendstoMeasuredGHOnSupports_iff_tendsto_map`: the formula with weak convergence of the
  pushed measures, for carriers with measurable open sets.
* `TauCeti.tendstoMeasuredGHOnSupports_iff_hausdorffDist`: the real-Hausdorff-distance formula
  for bounded hereditarily Lindelöf carriers with measurable open sets.
* `TauCeti.tendsto_infDist_support`: approximation of limit-support points by embedded moving
  supports under isometric realizations.
* `TauCeti.TendstoMeasuredGHOnSupports.tendsto_diam_support`: convergence of support diameters
  on metric carriers, and `TauCeti.TendstoMeasuredGHOnSupports.tendsto_ediam_support` for their
  extended diameters.
* `TauCeti.TendstoMeasuredGHOnSupports.tendsto_toGHSpace_support`: convergence of nonempty compact
  supports in the Gromov–Hausdorff space.
* `TauCeti.TendstoMeasuredGHOnSupports.support_eq_univ`: full support passes to the limit when the
  compact carriers converge in the Gromov–Hausdorff space.
* `TauCeti.tendstoMeasuredGHOnSupports_diracProba`: when points are measurable, any sequence of
  point masses converges to any point mass.
* `TauCeti.tendstoMeasuredGHOnSupports_diracProba_iff`: if the open sets of the separable
  carriers and the singletons of the limit are measurable, convergence to a point mass is
  convergence to `0` of the extended diameters of the supports.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace GromovHausdorff
open scoped BoundedContinuousFunction ENNReal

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

/-- On carriers with measurable open sets, measured Gromov–Hausdorff convergence on supports is
equivalent to its common-ambient formulation with weak convergence of the pushed measures. Isometric
embeddings are then measurable, so convergence in distribution has no separate measurability
clauses. -/
theorem tendstoMeasuredGHOnSupports_iff_tendsto_map {X : ℕ → Type u} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, OpensMeasurableSpace (X n)] {Y : Type u} [MetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : ∀ n : ℕ, ProbabilityMeasure (X n)} {ν : ProbabilityMeasure Y} :
    TendstoMeasuredGHOnSupports μ ν ↔
      ∃ (W : Type u) (_ : MetricSpace W) (_ : MeasurableSpace W) (_ : BorelSpace W)
        (φ : ∀ n : ℕ, X n → W) (ψ : Y → W), (∀ n : ℕ, Isometry (φ n)) ∧ Isometry ψ ∧
        Tendsto (fun n : ℕ ↦ hausdorffEDist (φ n '' (μ n : Measure (X n)).support)
          (ψ '' (ν : Measure Y).support)) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (μ n).map (φ n)) atTop (𝓝 (ν.map ψ)) := by
  rw [tendstoMeasuredGHOnSupports_iff]
  constructor
  · rintro ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, hD, hH⟩
    refine ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, hH, ?_⟩
    simpa only [Measure.toProbabilityMeasure_map, ProbabilityMeasure.toProbabilityMeasure_coe]
      using hD.tendsto
  · rintro ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, hH, hlim⟩
    refine ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, ⟨fun n ↦ (hφ n).continuous.aemeasurable,
      hψ.continuous.aemeasurable, ?_⟩, hH⟩
    simpa only [Measure.toProbabilityMeasure_map, ProbabilityMeasure.toProbabilityMeasure_coe]
      using hlim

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
  rw [tendstoMeasuredGHOnSupports_iff_tendsto_map]
  constructor
  · rintro ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, hH, hlim⟩
    exact ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ,
      (tendsto_hausdorffDist_zero_iff (hfin hφ hψ)).2 hH, hlim⟩
  · rintro ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ, hH, hlim⟩
    exact ⟨W, hW, hWm, hWb, φ, ψ, hφ, hψ,
      (tendsto_hausdorffDist_zero_iff (hfin hφ hψ)).1 hH, hlim⟩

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

/-- Measured Gromov–Hausdorff convergence on supports implies that the supports, if they are compact
and nonempty, converge in the Gromov–Hausdorff space. The whole carriers need not converge. -/
theorem TendstoMeasuredGHOnSupports.tendsto_toGHSpace_support {X : ℕ → Type u}
    [∀ n : ℕ, MetricSpace (X n)] [∀ n : ℕ, MeasurableSpace (X n)]
    {Y : Type u} [MetricSpace Y] [MeasurableSpace Y]
    {μ : ∀ n : ℕ, ProbabilityMeasure (X n)} {ν : ProbabilityMeasure Y}
    [∀ n, CompactSpace (μ n : Measure (X n)).support]
    [∀ n, Nonempty (μ n : Measure (X n)).support]
    [CompactSpace (ν : Measure Y).support] [Nonempty (ν : Measure Y).support]
    (h : TendstoMeasuredGHOnSupports μ ν) :
    Tendsto (fun n ↦ toGHSpace (μ n : Measure (X n)).support) atTop
      (𝓝 (toGHSpace (ν : Measure Y).support)) := by
  obtain ⟨W, _, _, _, φ, ψ, hφ, hψ, -, hH⟩ := tendstoMeasuredGHOnSupports_iff.1 h
  rw [tendsto_toGHSpace_iff]
  have hH' : Tendsto (fun n ↦ hausdorffDist (φ n '' (μ n : Measure (X n)).support)
      (ψ '' (ν : Measure Y).support)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hausdorffDist, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hH
  refine squeeze_zero (fun _ ↦ ghDist_nonneg) (fun n ↦ ?_) hH'
  simpa only [range_comp, Subtype.range_coe] using ghDist_le_hausdorffDist
    ((hφ n).comp isometry_subtypeVal) (hψ.comp isometry_subtypeVal)

/-- Let `μ n` converge to `ν` in the measured Gromov–Hausdorff sense on supports, and let the
compact carriers `X n` converge to the carrier `Y` of `ν` in the Gromov–Hausdorff space. If
infinitely many `μ n` have full support, then so does `ν`. The carriers converge in particular when
all are equal to `Y`. -/
theorem TendstoMeasuredGHOnSupports.support_eq_univ {X : ℕ → Type u}
    [∀ n : ℕ, MetricSpace (X n)] [∀ n, CompactSpace (X n)] [∀ n, Nonempty (X n)]
    [∀ n : ℕ, MeasurableSpace (X n)]
    {Y : Type u} [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y]
    {μ : ∀ n : ℕ, ProbabilityMeasure (X n)} {ν : ProbabilityMeasure Y}
    (h : TendstoMeasuredGHOnSupports μ ν)
    (hX : Tendsto (fun n ↦ toGHSpace (X n)) atTop (𝓝 (toGHSpace Y)))
    (hμ : ∃ᶠ n in atTop, (μ n : Measure (X n)).support = univ) :
    (ν : Measure Y).support = univ := by
  have hY : toGHSpace Y = toGHSpace (ν : Measure Y).support := by
    refine tendsto_nhds_unique_of_frequently_eq hX h.tendsto_toGHSpace_support
      (hμ.mono fun n hn ↦ toGHSpace_eq_toGHSpace_iff_isometryEquiv.2 ⟨IsometryEquiv.symm ?_⟩)
    exact ⟨Equiv.subtypeUnivEquiv fun x ↦ hn ▸ mem_univ x, isometry_subtypeVal⟩
  obtain ⟨e⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 hY
  -- Followed by the inclusion of the support, `e` is an isometric self-map of the compact `Y`.
  have hsurj := (isometry_subtypeVal.comp e.isometry).surjective_of_compactSpace
  exact eq_univ_of_forall fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    exact (e x).property

/-- Point masses at any points `x n` of any metric spaces converge, in the measured
Gromov–Hausdorff sense on supports, to a point mass at any point `y` of any metric space: only the
atoms are compared. The σ-algebras must contain the singletons, but not all the open sets. -/
theorem tendstoMeasuredGHOnSupports_diracProba {X : ℕ → Type u} [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSingletonClass (X n)] {Y : Type u} [MetricSpace Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (x : ∀ n, X n) (y : Y) :
    TendstoMeasuredGHOnSupports (fun n ↦ diracProba (x n)) (diracProba y) := by
  -- Place all the spaces in one normed space, with all the atoms at the origin.
  obtain ⟨E, _, _, f, hf, hf0⟩ := exists_isometry_forall_apply_eq_zero x
  let φ (n : ℕ) : X n → E × (Y →ᵇ ℝ) := LinearIsometry.inl ℝ E (Y →ᵇ ℝ) ∘ f n
  let ψ : Y → E × (Y →ᵇ ℝ) := LinearIsometry.inr ℝ E (Y →ᵇ ℝ) ∘ kuratowskiEmbedding y
  have hφ (n : ℕ) : φ n (x n) = 0 := by simp [φ, hf0 n]
  have hψ : ψ y = 0 := by simp [ψ]
  borelize (E × (Y →ᵇ ℝ))
  refine tendstoMeasuredGHOnSupports_iff.2 ⟨E × (Y →ᵇ ℝ), inferInstance, inferInstance,
    inferInstance, φ, ψ, fun n ↦ (LinearIsometry.inl ℝ E _).isometry.comp (hf n),
    (LinearIsometry.inr ℝ E _).isometry.comp (isometry_kuratowskiEmbedding y), ?_,
    by simp [Measure.support_dirac_of_measurableSingletonClass, hφ, hψ]⟩
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun _ ↦ by simp [aemeasurable_dirac]) (by simp [aemeasurable_dirac])).2 fun g ↦ ?_
  simp [hφ, hψ]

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
    simp [Measure.support_dirac_of_measurableSingletonClass]
  refine ⟨fun h ↦ by simpa only [hsupp, ediam_singleton] using h.tendsto_ediam_support, fun h ↦ ?_⟩
  have (n : ℕ) : SecondCountableTopology (X n) := UniformSpace.secondCountable_of_separable _
  have hne (n : ℕ) : (μ n : Measure (X n)).support.Nonempty :=
    Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)
  choose x hx using hne
  -- Embed all the spaces in `E × Y` for one normed space `E`, the points `x n` of the supports
  -- going to the image `(0, y)` of the atom `y`.
  obtain ⟨E, _, _, f, hf, hf0⟩ := exists_isometry_forall_apply_eq_zero x
  borelize (E × Y)
  let φ n (z : X n) : E × Y := (f n z, y)
  let ψ (y' : Y) : E × Y := (0, y')
  have hφ n : Isometry (φ n) := .of_dist_eq fun z z' ↦ by simp [φ, Prod.dist_eq, (hf n).dist_eq]
  have hψ : Isometry ψ := .of_dist_eq fun z z' ↦ by simp [ψ, Prod.dist_eq]
  have hφx n : φ n (x n) = ψ y := by simp [φ, ψ, hf0 n]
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
