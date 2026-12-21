/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.MeasureTheory.MeasurableSpace.Metric
import TauCeti.MeasureTheory.Function.MeasurableSelection

/-!
# Discretization of measures on finite nets

A finite `ε`-net of an extended pseudometric space gives measurable approximations of measures
on that space. If the open sets are measurable, one measurable map into the net displaces each point
by at most `ε` and works for all measures. A probability measure also has such an approximation on
the subtype of net points without any measurability assumption on open sets.

## Main results

* `TauCeti.exists_measurable_edist_le_and_levyProkhorovEDist_map_le`: a finite-net projection
  with displacement and Lévy–Prokhorov edistance at most `ε`.
* `MeasureTheory.Measure.exists_probabilityMeasure_levyProkhorovEDist_map_le`: a probability
  measure on the net whose pushforward has Lévy–Prokhorov edistance at most `ε` from the original
  measure, with no measurability assumption on open sets.

* `TotallyBounded.exists_finite_forall_measure_le_thickening`: a finitely supported approximation of
  a measure carried by a totally bounded set, compared on thickenings of arbitrary sets.

## Implementation notes

The first construction uses a nearest-point map, obtained from
`TauCeti.exists_measurable_edist_eq_infEDist`, which is built on Mathlib's
`MeasureTheory.SimpleFunc.nearestPt`. The probability construction uses measurable hulls of the
closed `ε`-balls `Metric.closedEBall` about the net points.

The second Lévy–Prokhorov inequality of the corollary adapts the complement argument of Mathlib's
`MeasureTheory.levyProkhorovEDist_le_of_forall_le`, with measurable hulls in place of measurable
open sets.

## References

* R. Abraham, J.-F. Delmas, P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14,
  arXiv:1202.5464v1, proof of Lemma 4.3, p. 8: finite nets `S_k` with
  `d_H(X, S_k) ≤ 1/k` and measures `μ_k` on them with `d_P(μ_k, μ) ≤ 1/k`.
* random-trees-lean v1.0.1, `BGW/MetricMeasure/GHPFiniteApproximation.lean`
  (`exists_measurable_net_projection`, `ghpDistance_finite_projection_le`), where a measurable net
  projection and the Lévy–Prokhorov and Hausdorff bounds of a finite net are proved for compact
  metric spaces, with real-valued distances.
-/

public section

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

namespace TauCeti

variable [OpensMeasurableSpace X]

/-- For a finite `ε`-net, there is one measurable map into the net that moves each point by at
most `ε` and pushes every measure forward to within Lévy–Prokhorov edistance `ε` of that measure.
The net need not be assumed nonempty. -/
theorem exists_measurable_edist_le_and_levyProkhorovEDist_map_le {s : Finset X} {ε : ℝ≥0∞}
    (hε : ∀ x, ∃ y ∈ s, edist x y ≤ ε) :
    ∃ T : X → X, Measurable T ∧ (∀ x, T x ∈ s) ∧ (∀ x, edist x (T x) ≤ ε) ∧
      ∀ μ : Measure X, levyProkhorovEDist (μ.map T) μ ≤ ε := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨id, measurable_id, isEmptyElim, isEmptyElim, fun μ ↦ by simp⟩
  obtain ⟨y, hy, -⟩ := hε x₀
  obtain ⟨T, hTm, hTs, hT⟩ := exists_measurable_edist_eq_infEDist ⟨y, hy⟩
  have hTle (x : X) : edist x (T x) ≤ ε := by
    rw [hT x]
    obtain ⟨y, hy, hxy⟩ := hε x
    exact (Metric.infEDist_le_edist_of_mem hy).trans hxy
  refine ⟨T, hTm, hTs, hTle, fun μ ↦ ?_⟩
  have hcomm (x : X) : edist (T x) (id x) ≤ ε := by
    simpa only [id_eq, edist_comm] using hTle x
  simpa only [Measure.map_id] using
    Measure.levyProkhorovEDist_map_le_of_edist_le μ hTm.aemeasurable
      measurable_id.aemeasurable (.of_forall hcomm)

/-- A measure `ν` carried by a totally bounded set `s` is approximated, for every
`δ > 0`, by a measure `ρ` carried by a finite subset of `s`, of total mass at most that of `ν`, with
`ν t ≤ ρ (thickening δ t)` for every set `t`. -/
theorem _root_.TotallyBounded.exists_finite_forall_measure_le_thickening {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSingletonClass X]
    {ν : Measure X} {s : Set X} (hb : TotallyBounded s) (hν : ν sᶜ = 0) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (F : Set X) (ρ : Measure X), F.Finite ∧ F ⊆ s ∧ ρ Fᶜ = 0 ∧ ρ Set.univ ≤ ν Set.univ ∧
      ∀ t, ν t ≤ ρ (Metric.thickening δ t) := by
  -- Replace `s` by a measurable subset of full measure.
  have hts : (toMeasurable ν sᶜ)ᶜ ⊆ s := Set.compl_subset_comm.1 (subset_toMeasurable ν sᶜ)
  have hνt : ν (toMeasurable ν sᶜ)ᶜᶜ = 0 := by rwa [compl_compl, measure_toMeasurable]
  obtain ⟨n, c, P, hc, hPm, hPs, hPd, hPU⟩ :=
    (hb.subset hts).exists_measurable_partition_ball (measurableSet_toMeasurable ν sᶜ).compl hδ
  refine ⟨Set.range c, ∑ i, ν (P i) • Measure.dirac (c i), Set.finite_range c,
    Set.range_subset_iff.2 fun i ↦ hts (hc i), ?_, ?_, fun t ↦ ?_⟩
  · simp [(Set.finite_range c).measurableSet]
  · simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion hPd hPm]
    exact measure_mono (Set.subset_univ _)
  · calc ν t = ν (⋃ i, t ∩ P i) := by rw [← Set.inter_iUnion, hPU, measure_inter_conull hνt]
      _ ≤ ∑ i, ν (t ∩ P i) := measure_iUnion_fintype_le ν _
      _ ≤ ∑ i, (ν (P i) • Measure.dirac (c i)) (Metric.thickening δ t) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases (t ∩ P i).eq_empty_or_nonempty with h | ⟨y, hyt, hyP⟩
        · simp [h]
        have hci : c i ∈ Metric.thickening δ t :=
          Metric.mem_thickening_iff.2 ⟨y, hyt, by simpa [dist_comm] using (hPs i hyP).2⟩
        simpa [hci] using measure_mono (μ := ν) (Set.inter_subset_right (s := t) (t := P i))
      _ = _ := by simp

end TauCeti

namespace MeasureTheory.Measure

/-- The pushforward of `μ` along a measurable selector `q` into `s`, with each `x` in the
measurable hull of the closed `ε`-ball about `q x`, gives a measurable set `A` at most the mass of
the open `r`-thickening of `A`, for `ε < r < ∞`. -/
private theorem map_apply_le_thickening_of_net (μ : Measure X) {s : Finset X} {ε : ℝ≥0∞}
    {q : X → s} (hqm : Measurable q)
    (hq : ∀ x, x ∈ toMeasurable μ (Metric.closedEBall (q x : X) ε))
    {A : Set X} {r : ℝ≥0∞} (hεr : ε < r) (hr : r < ∞) (hA : MeasurableSet A) :
    (μ.map (((↑) : s → X) ∘ q)) A ≤ μ (Metric.thickening r.toReal A) := by
  have hpre : (((↑) : s → X) ∘ q) ⁻¹' A ⊆
      ⋃ i ∈ {i : s | (i : X) ∈ A}, toMeasurable μ (Metric.closedEBall (i : X) ε) := by
    intro x hx
    refine Set.mem_iUnion₂.2 ⟨q x, ?_, hq x⟩
    simpa only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq] using hx
  rw [Measure.map_apply (measurable_subtypeVal.comp hqm) hA]
  calc
    μ ((((↑) : s → X) ∘ q) ⁻¹' A) ≤
        μ (⋃ i ∈ {i : s | (i : X) ∈ A}, toMeasurable μ (Metric.closedEBall (i : X) ε)) :=
      measure_mono hpre
    _ = μ (⋃ i ∈ {i : s | (i : X) ∈ A}, Metric.closedEBall (i : X) ε) :=
      measure_biUnion_toMeasurable (Set.to_countable _) _
    _ ≤ μ (Metric.thickening r.toReal A) := measure_mono fun x hx ↦ by
      obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
      rw [Metric.mem_thickening_iff_exists_edist_lt]
      refine ⟨i, hi, ((Metric.mem_closedEBall).1 hx).trans_lt ?_⟩
      rwa [ENNReal.ofReal_toReal hr.ne]

/-- Every probability measure has a probability measure on a finite `ε`-net whose pushforward to
the carrier is within Lévy–Prokhorov edistance `ε` of the original measure. The net need not be
assumed nonempty, and some of its points may receive mass `0`. -/
theorem exists_probabilityMeasure_levyProkhorovEDist_map_le
    (μ : Measure X) [IsProbabilityMeasure μ] {s : Finset X} {ε : ℝ≥0∞}
    (hε : ∀ x, ∃ y ∈ s, edist x y ≤ ε) :
    ∃ ν : ProbabilityMeasure s, levyProkhorovEDist ((ν : Measure s).map ((↑) : s → X)) μ ≤ ε := by
  classical
  let e := (Fintype.equivFin s).symm
  obtain ⟨a, ham, hac⟩ := exists_measurable_mem_fin_cover
    (fun i ↦ measurableSet_toMeasurable μ (Metric.closedEBall (e i : X) ε)) (fun x ↦ by
      obtain ⟨y, hy, hxy⟩ := hε x
      refine ⟨e.symm ⟨y, hy⟩, subset_toMeasurable μ _ ?_⟩
      simpa only [e, Equiv.apply_symm_apply, Metric.mem_closedEBall] using hxy)
  let q : X → s := e ∘ a
  have hqm : Measurable q := measurable_from_top.comp ham
  have hq (x : X) : x ∈ toMeasurable μ (Metric.closedEBall (q x : X) ε) := by
    simpa only [q, Function.comp_apply, Equiv.apply_symm_apply] using hac x
  refine ⟨(μ.map q).toProbabilityMeasure, ?_⟩
  rw [Measure.coe_toProbabilityMeasure, Measure.map_map measurable_subtypeVal hqm]
  apply MeasureTheory.levyProkhorovEDist_le_of_forall _ _ ε
  intro r A hεr hr hA
  refine ⟨le_add_right (map_apply_le_thickening_of_net μ hqm hq hεr hr hA), ?_⟩
  let ρ := μ.map (((↑) : s → X) ∘ q)
  let C := toMeasurable ρ (Metric.thickening r.toReal A)
  have hCm : MeasurableSet C := measurableSet_toMeasurable _ _
  have hρC : ρ Cᶜ ≤ μ Aᶜ := by
    refine (map_apply_le_thickening_of_net μ hqm hq hεr hr hCm.compl).trans ?_
    apply measure_mono
    exact (Metric.thickening_subset_of_subset r.toReal
      (Set.compl_subset_compl.2 (subset_toMeasurable ρ _))).trans
      (Metric.thickening_compl_thickening_self_subset_compl _ _)
  have hμρ : μ A ≤ ρ C := by
    simpa only [← prob_compl_eq_one_sub (μ := ρ) hCm.compl, compl_compl] using
      prob_compl_le_one_sub_of_le_prob hρC hA.compl
  exact le_add_right (hμρ.trans_eq (measure_toMeasurable _))

end MeasureTheory.Measure
