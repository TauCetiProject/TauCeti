/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Cost
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.MeasuredIsometric
import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence.Limit
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov.Limit
import TauCeti.Topology.MetricSpace.GromovHausdorff.MetricCoupling

/-!
# Couplings of vanishing Gromov–Hausdorff–Prokhorov cost

Arbitrarily small Gromov–Hausdorff–Prokhorov coupling costs between compact metric spaces whose
open sets are measurable on the source and whose target is Borel give a measurable isometry of one
whole carrier onto the other pushing the source measure to the target measure. It suffices for the
source measure to be finite; the target measure is then finite as well. In particular, if the
infimum of `ghpCost` over metric couplings is zero, the spaces are measured-isometric. The converse
is not proved here.

## Main results

* `TauCeti.areMeasuredIsometric_of_forall_exists_ghpCost_lt`: the forward direction of separation.

## Implementation notes

The proof replaces Abraham–Delmas–Hoscheit's finite nets and discrete measures by the
strict-sublevel correspondences of metric couplings. The isometry obtained from
`TauCeti.exists_isometryEquiv_tendstoUniformly_of_tendsto_distortion` is measure-preserving by
`TauCeti.measure_map_eq_of_tendstoUniformly`.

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

/-- The two terms of a cost inherit its strict upper bound. -/
private theorem ghpCost_terms_lt {X : Type u} {Y : Type v} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) {ε : ℝ≥0∞}
    (hcost : ghpCost hf μ ν < ε) :
    @hausdorffEDist (X ⊕ Y) hf.pseudoEMetricSpace (range Sum.inl) (range Sum.inr) < ε ∧
      letI := hf.pseudoEMetricSpace
      levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) < ε := by
  rw [ghpCost_def] at hcost
  exact ⟨(le_add_right le_rfl).trans_lt hcost, (le_add_left le_rfl).trans_lt hcost⟩

/-- A sequence of couplings with costs tending to zero gives a measured isometry. -/
private theorem exists_measurePreserving_isometryEquiv_of_cost_seq
    {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {f : ℕ → X → Y → ℝ≥0∞} (hf : ∀ n, IsMetricCoupling (f n))
    (hcost : ∀ n, ghpCost (hf n) μ ν < ENNReal.ofReal (ε n)) :
    ∃ e : X ≃ᵢ Y, MeasurePreserving e μ ν := by
  let C : ℕ → Set (X × Y) := fun n ↦ {p | f n p.1 p.2 < ENNReal.ofReal (ε n)}
  have hC (n : ℕ) : IsCorrespondence (C n) ∧ distortion (C n) ≤ 2 * ENNReal.ofReal (ε n) :=
    isCorrespondence_and_distortion_le_two_mul_of_hausdorffEDist_lt (hf n)
      (ghpCost_terms_lt (hf n) (hcost n)).1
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
    (fun n ↦ (hC n).1) hg hD
  exact ⟨e, e.continuous.measurable, measure_map_eq_of_tendstoUniformly hf (hε.mono_left hU)
    (fun n ↦ (ghpCost_terms_lt (hf n) (hcost n)).2) hg' e.continuous.measurable.aemeasurable hlim⟩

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
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := by intro n; dsimp [ε]; positivity
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose f hf hcost using fun n ↦ h (ENNReal.ofReal (ε n)) (ENNReal.ofReal_pos.mpr (hεpos n))
  exact areMeasuredIsometric_iff.mpr
    (exists_measurePreserving_isometryEquiv_of_cost_seq hε hf hcost)

end TauCeti
