/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Constructions.UnitInterval.OpenPos
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Support.Full
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov.UnitIntervalGrid
import TauCeti.Probability.Distributions.Poisson.Support
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Examples: limits of full support

Two checks of the theorem that Gromov–Hausdorff–Prokhorov convergence to a totally bounded space
whose measure has full support implies convergence on supports. It applies to the uniform measures
on finite grids of the unit interval, which do not have full support. It fails for a separable space
that is not totally bounded.
-/

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TauCeti TauCeti.unitInterval
open scoped ENNReal unitInterval

/-- On the unit interval, the uniform measures on the grids `{k / n | k ≤ n}` do not have full
support. They converge for the Gromov–Hausdorff–Prokhorov distance to Lebesgue measure, which has
full support, so the grids themselves converge to the interval in the measured Gromov–Hausdorff
sense. For `n = 0` the grid is `{0}`. -/
example (μ : ℕ → ProbabilityMeasure I)
    (hμ : ∀ n, (μ n : Measure I) = uniformOn (range (closedGridPoint n))) :
    (∀ n, (μ n : Measure I).support ≠ univ) ∧
      Tendsto (fun n ↦ ghpEDist (μ n : Measure I) (volume : Measure I)) atTop (𝓝 0) ∧
      TendstoMeasuredGHOnSupports μ (volume : Measure I).toProbabilityMeasure := by
  constructor
  · intro n h
    have hsupp : (μ n : Measure I).support = range (closedGridPoint n) := by
      rw [hμ, ← (finite_range (closedGridPoint n)).coe_toFinset,
        Finset.support_uniformOn_coe_finset]
    have : Infinite I := (Icc_infinite zero_lt_one).to_subtype
    exact infinite_univ (h ▸ hsupp ▸ finite_range (closedGridPoint n))
  · have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h : Tendsto (fun n ↦ ghpEDist (μ n : Measure I) (volume : Measure I)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ ↦ zero_le) fun n ↦ ?_
      rw [ghpEDist_comm, hμ]
      exact (ghpEDist_le_levyProkhorovEDist _ _).trans
        (levyProkhorovEDist_volume_uniformOn_closedGrid_le n)
    exact ⟨h, h.tendstoMeasuredGHOnSupports (ν := (volume : Measure I).toProbabilityMeasure)
      isCompact_univ.totallyBounded
      (by rw [Measure.coe_toProbabilityMeasure, Measure.support_eq_univ])⟩

/-- The Poisson law of parameter `1` is a probability measure on `ℕ` of full support, to which the
next example applies. -/
example : (poissonMeasure 1).support = univ := by
  simp

/-- Total boundedness of the limit space is needed. Let `ν` be a probability measure on `ℕ` that
charges every integer, and let `μ n` be the law of `min n k` for `k` of law `ν`. Then `μ n`
converges to `ν` for the Gromov–Hausdorff–Prokhorov distance, but the supports `{0, …, n}` do not
converge to `ℕ`. -/
example (ν : ProbabilityMeasure ℕ) (hν : (ν : Measure ℕ).support = univ) :
    Tendsto (fun n ↦ ghpEDist (ν.map (min n) : Measure ℕ) (ν : Measure ℕ)) atTop (𝓝 0) ∧
      ¬ TendstoMeasuredGHOnSupports (fun n ↦ ν.map (min n)) ν := by
  have hm (n : ℕ) : Measurable (min n) := measurable_of_countable _
  constructor
  · have hlim : Tendsto (fun n ↦ ν.map (min n)) atTop (𝓝 ν) := by
      have h := (tendstoInDistribution_of_ae_tendsto (X := min) (l := atTop) (Z := id)
        (μ' := (ν : Measure ℕ)) (fun n ↦ (hm n).aemeasurable) aemeasurable_id
        (.of_forall fun k ↦ tendsto_const_nhds.congr' <|
          (eventually_ge_atTop k).mono fun n hn ↦ (min_eq_right hn).symm)).tendsto
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ProbabilityMeasure.tendsto_iff_tendsto_levyProkhorovEDist.1 hlim) (fun _ ↦ zero_le)
      fun n ↦ ghpEDist_le_levyProkhorovEDist _ _
  · intro h
    -- The support of `μ n` contains `0` and `1` for `n ≥ 1`, and the real diameter of `ℕ` is `0`.
    have hdiam := h.tendsto_diam_support
    rw [hν, diam_univ_of_noncompact] at hdiam
    obtain ⟨n, hn, hn1⟩ :=
      ((hdiam.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop 1)).exists
    have hsupp : (ν.map (min n) : Measure ℕ).support = range (min n) := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.support_map_eq_closure_range _ hν
        continuous_of_discreteTopology, closure_discrete]
    have hbdd : Bornology.IsBounded (range (min n)) :=
      (finite_Iic n).isBounded.subset (range_subset_iff.2 (min_le_left n))
    have h01 : dist (0 : ℕ) 1 = 1 := by norm_num [Nat.dist_eq]
    rw [hsupp] at hn
    exact (h01 ▸ dist_le_diam_of_mem hbdd ⟨0, min_eq_right n.zero_le⟩
      ⟨1, min_eq_right hn1⟩).not_gt hn
