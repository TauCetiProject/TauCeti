/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Distance
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov.Limit
import TauCeti.Topology.MetricSpace.GromovHausdorff.MetricCoupling
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.UniformConvergence

/-!
# Separation of the Gromov–Hausdorff–Prokhorov distance

Arbitrarily small Gromov–Hausdorff–Prokhorov coupling costs between compact metric spaces whose
open sets are measurable on the source and whose target is Borel give a measurable isometry of one
whole carrier onto the other pushing the source measure to the target measure. It suffices for the
source measure to be finite; the target measure is then finite as well. Separation for the
Gromov–Hausdorff–Prokhorov distance follows: two such spaces are at distance zero exactly when
they are measured-isometric. The forward direction uses arbitrarily small coupling costs, and the
converse is the invariance of the distance under a measured isometry.

## Main results

* `TauCeti.exists_measurePreserving_isometryEquiv_of_tendsto_ghpCost`: along couplings whose costs
  tend to zero, a measure-preserving isometry of the whole carriers that matches any two points
  whose cross distances tend to zero.
* `TauCeti.areMeasuredIsometric_of_forall_exists_ghpCost_lt`: separation at the level of costs.
* `TauCeti.ghpEDist_eq_zero_iff`: separation of the Gromov–Hausdorff–Prokhorov distance.
* `Filter.Tendsto.areMeasuredIsometric`: limits are unique up to measured isometry.

## Implementation notes

The proof replaces Abraham–Delmas–Hoscheit's finite nets and discrete measures by the
strict-sublevel correspondences of metric couplings. The isometry obtained from
`TauCeti.exists_isometryEquiv_tendstoUniformly_of_tendsto_distortion` is measure-preserving by
`TauCeti.measure_map_eq_of_tendstoInMeasure`, after uniform convergence is converted to convergence
in measure.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, Lemma 4.3 and its proof, pp. 8–9, especially (13), p. 8.
-/

public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

universe u v w

namespace TauCeti

/-- The measured isometry of `exists_measurePreserving_isometryEquiv_of_tendsto_ghpCost`, for costs
bounded by an explicit sequence of errors. -/
private theorem exists_measurePreserving_isometryEquiv_of_cost_seq
    {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {f : ℕ → X → Y → ℝ≥0∞} (hf : ∀ n, IsMetricCoupling (f n))
    (hcost : ∀ n, ghpCost (hf n) μ ν < ENNReal.ofReal (ε n)) :
    ∃ e : X ≃ᵢ Y, MeasurePreserving e μ ν ∧
      ∀ x y, Tendsto (fun n ↦ f n x y) atTop (𝓝 0) → e x = y := by
  simp only [ghpCost_def] at hcost
  let C : ℕ → Set (X × Y) := fun n ↦ {p | f n p.1 p.2 < ENNReal.ofReal (ε n)}
  have hC (n : ℕ) : IsCorrespondence (C n) ∧ distortion (C n) ≤ 2 * ENNReal.ofReal (ε n) :=
    isCorrespondence_and_distortion_le_two_mul_of_hausdorffEDist_lt (hf n)
      (lt_of_le_of_lt le_self_add (hcost n))
  choose g hg using fun n x ↦ (isCorrespondence_iff.mp (hC n).1).1 x
  have hg' : ∀ n x, f n x (g n x) < ENNReal.ofReal (ε n) :=
    fun n x ↦ Set.mem_ofPred_eq.mp (hg n x)
  have htwo : Tendsto (fun n ↦ 2 * ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hε)
      (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ∞))
  have hD : Tendsto (fun n ↦ distortion (C n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htwo
      (fun _ ↦ zero_le) (fun n ↦ (hC n).2)
  obtain ⟨U, hU, e, hlim⟩ := exists_isometryEquiv_tendstoUniformly_of_tendsto_distortion
    (Filter.Eventually.of_forall fun n ↦ (hC n).1)
    (Filter.Eventually.of_forall hg) hD
  refine ⟨e, ⟨e.continuous.measurable, measure_map_eq_of_tendstoInMeasure hf (hε.mono_left hU)
    (Filter.Eventually.of_forall fun n ↦ lt_of_le_of_lt le_add_self (hcost n))
    (by
      have hset (n : ℕ) : {x | ENNReal.ofReal (ε n) ≤ f n x (g n x)} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ not_le.mpr (hg' n x) hx
      simp only [hset, measure_empty]
      exact tendsto_const_nhds)
    e.continuous.measurable.aemeasurable (hlim.tendstoInMeasure μ)⟩, fun x y hxy ↦ ?_⟩
  -- The selected partners `g n x` tend to `e x`, and to `y` by the triangle inequality through `x`.
  have hgx : Tendsto (fun n ↦ f n x (g n x)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal hε) (fun _ ↦ zero_le) fun n ↦ (hg' n x).le
  have hgy : Tendsto (fun n ↦ g n x) atTop (𝓝 y) :=
    tendsto_iff_edist_tendsto_0.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hgx.add hxy) (fun _ ↦ zero_le) fun n ↦ (hf n).edist_right_le x _ _
  exact tendsto_nhds_unique (hlim.tendsto_at x) (hgy.mono_left hU)

/-- **Couplings of vanishing cost give a measure-preserving isometry that keeps limiting matches.**
Let `X` and `Y` be compact metric spaces, with open sets measurable on `X`, with `Y` Borel and `μ`
finite. If the Gromov–Hausdorff–Prokhorov costs of the metric couplings `f n` tend to zero, some
isometry `e` of `X` onto `Y` pushes `μ` to `ν` and satisfies `e x = y` for all points `x` and `y`
whose cross distances `f n x y` tend to zero. -/
theorem exists_measurePreserving_isometryEquiv_of_tendsto_ghpCost
    {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    {f : ℕ → X → Y → ℝ≥0∞} (hf : ∀ n, IsMetricCoupling (f n))
    (hcost : Tendsto (fun n ↦ ghpCost (hf n) μ ν) atTop (𝓝 0)) :
    ∃ e : X ≃ᵢ Y, MeasurePreserving e μ ν ∧
      ∀ x y, Tendsto (fun n ↦ f n x y) atTop (𝓝 0) → e x = y := by
  obtain ⟨ε, -, hεpos, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  -- Pass to couplings `f (φ n)` of cost less than `ε n`.
  obtain ⟨φ, hφ, hlt⟩ := extraction_forall_of_eventually fun n ↦
    hcost.eventually_lt_const (ENNReal.ofReal_pos.2 (hεpos n))
  obtain ⟨e, he, hmatch⟩ :=
    exists_measurePreserving_isometryEquiv_of_cost_seq hε (fun n ↦ hf (φ n)) hlt
  exact ⟨e, he, fun x y hxy ↦ hmatch x y (hxy.comp hφ.tendsto_atTop)⟩

/-- Arbitrarily small Gromov–Hausdorff–Prokhorov coupling costs between compact metric spaces whose
open sets are measurable on the source and whose target is Borel, with a finite source measure,
give a measurable isometry of one whole carrier onto the other pushing the source measure to the
target measure. The hypothesis also forces the target measure to be finite. -/
theorem areMeasuredIsometric_of_forall_exists_ghpCost_lt
    {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ]
    (h : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (f : X → Y → ℝ≥0∞) (hf : IsMetricCoupling f), ghpCost hf μ ν < ε) :
    AreMeasuredIsometric μ ν := by
  obtain ⟨ε, _, hεpos, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f hf hcost using fun n ↦ h (ENNReal.ofReal (ε n)) (ENNReal.ofReal_pos.mpr (hεpos n))
  obtain ⟨e, he, -⟩ := exists_measurePreserving_isometryEquiv_of_cost_seq hε hf hcost
  exact areMeasuredIsometric_iff.mpr ⟨e, he⟩

/-- Two compact metric spaces, with open sets measurable on the first and the second Borel and a
finite measure on the first, are at Gromov–Hausdorff–Prokhorov distance zero exactly when they are
measured-isometric. -/
theorem ghpEDist_eq_zero_iff {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] :
    ghpEDist μ ν = 0 ↔ AreMeasuredIsometric μ ν := by
  constructor
  · exact fun h ↦ areMeasuredIsometric_of_forall_exists_ghpCost_lt fun ε hε ↦
      ghpEDist_lt_iff.1 (h.trans_lt hε)
  · exact AreMeasuredIsometric.ghpEDist_eq_zero

/-- **Uniqueness of limits.** If measures on spaces with measurable open sets converge in the
Gromov–Hausdorff–Prokhorov sense to two compact metric spaces, with open sets measurable on the
first and the second Borel and a finite measure on the first, then the two limits are
measured-isometric. -/
theorem _root_.Filter.Tendsto.areMeasuredIsometric {ι : Type*} {l : Filter ι} [l.NeBot]
    {Z : ι → Type w} [∀ i, PseudoEMetricSpace (Z i)] [∀ i, MeasurableSpace (Z i)]
    [∀ i, OpensMeasurableSpace (Z i)] {ρ : ∀ i, Measure (Z i)} {X : Type u} {Y : Type v}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] (hμ : Tendsto (fun i ↦ ghpEDist (ρ i) μ) l (𝓝 0))
    (hν : Tendsto (fun i ↦ ghpEDist (ρ i) ν) l (𝓝 0)) : AreMeasuredIsometric μ ν := by
  refine ghpEDist_eq_zero_iff.1 <| nonpos_iff_eq_zero.1 <|
    ge_of_tendsto' (by simpa using hμ.add hν) fun i ↦ ?_
  rw [ghpEDist_comm (ρ i) μ]
  exact ghpEDist_triangle μ (ρ i) ν

end TauCeti
