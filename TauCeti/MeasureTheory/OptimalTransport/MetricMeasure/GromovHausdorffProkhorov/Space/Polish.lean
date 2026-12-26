/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space
import TauCeti.MeasureTheory.Measure.Ball.Semicontinuity
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Compactness
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Separable

/-!
# The Gromov–Hausdorff–Prokhorov space is Polish

The space `TauCeti.GHPSpace` of classes of compact metric probability spaces is complete and
separable, hence Polish. So the theorems on Polish spaces apply to random compact metric probability
spaces.

The classes whose measure has full support form a dense subset, which is not closed: a sequence of
measures of full support may converge to a measure that does not charge a part of the carrier. They
form a `Gδ` set (`TauCeti.GHPSpace.isGδ_setOf_isOpenPosMeasure`), so they are a Polish space too,
by `IsGδ.polishSpace`. They correspond to the compact metric probability spaces up to
measure-preserving isometries of the supports: each such space is identified with the support of its
measure.

## Main results

* `TauCeti.GHPSpace.instPolishSpace`: the space of classes is Polish.
* `TauCeti.GHPSpace.isGδ_setOf_isOpenPosMeasure`: the classes with a measure of full support form a
  `Gδ` set.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper no. 14;
  read in arXiv:1202.5464v1, Theorem 2.3 (ii), p. 4, for the space of classes.
* S. Athreya, W. Löhr and A. Winter, *The gap between Gromov-vague and Gromov–Hausdorff-vague
  topology*, Stochastic Process. Appl. 126 (2016), 2527–2553; read in arXiv:1407.6309v2,
  Lemma 3.4, p. 11, for the lower bound on the masses of balls in a compact space, and
  Corollary 5.6, p. 19, for the classes with a measure of full support. They treat rooted spaces
  with finite measures, and give a complete metric instead of a `Gδ` set.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti.GHPSpace

/-- **The Gromov–Hausdorff–Prokhorov space is Polish.** -/
instance instPolishSpace : PolishSpace GHPSpace :=
  inferInstance

/-- **Full support is a `Gδ` condition.** The classes whose measure charges every nonempty open set
of the carrier form a countable intersection of open sets in the Gromov–Hausdorff–Prokhorov
space. This set is dense (`TauCeti.GHPSpace.dense_finiteRational_inter_isOpenPosMeasure`) but not
closed. -/
theorem isGδ_setOf_isOpenPosMeasure :
    IsGδ {p : GHPSpace | (p.measure : Measure p.Rep).IsOpenPosMeasure} := by
  -- Full support means that all balls of radius `1 / n` have positive mass, for every `n`.
  let V (n : ℕ) : Set GHPSpace :=
    {p | ∀ x : p.Rep, 0 < (p.measure : Measure p.Rep) (eball x (n : ℝ≥0∞)⁻¹)}
  suffices h : {p : GHPSpace | (p.measure : Measure p.Rep).IsOpenPosMeasure} =
      ⋂ n, interior (V n) from h ▸ .iInter_of_isOpen fun n ↦ isOpen_interior
  refine Subset.antisymm (fun p hp ↦ mem_iInter.2 fun n ↦ mem_interior_iff_mem_nhds.2 ?_)
    fun p hp ↦ ⟨fun U hU ⟨x, hx⟩ hU0 ↦ ?_⟩
  · -- In `p` the mass of the ball of half this radius is lower semicontinuous in the center, so by
    -- compactness it has a positive minimum, at `x₀`. So all classes near `p` belong to `V n`.
    have : (p.measure : Measure p.Rep).IsOpenPosMeasure := hp
    have hn : (n : ℝ≥0∞)⁻¹ / 2 ≠ 0 := by simp [ENNReal.div_eq_zero_iff]
    obtain ⟨x₀, -, hx₀⟩ := ((Measure.lowerSemicontinuous_measure_eball (p.measure : Measure p.Rep)
      ((n : ℝ≥0∞)⁻¹ / 2)).lowerSemicontinuousOn univ).exists_isMinOn univ_nonempty isCompact_univ
    obtain ⟨δ, hδ, hδ'⟩ := exists_between
      (lt_min (measure_eball_pos (p.measure : Measure p.Rep) x₀ hn) (ENNReal.half_pos hn))
    obtain ⟨hδm, hδn⟩ := lt_min_iff.1 hδ'
    filter_upwards [eball_mem_nhds p hδ] with q hq y
    rw [mem_eball, edist_comm, edist_def] at hq
    obtain ⟨x, hx⟩ := exists_measure_eball_le_of_ghpEDist_lt hq ((n : ℝ≥0∞)⁻¹ / 2) y
    have hr : (n : ℝ≥0∞)⁻¹ / 2 + 2 * δ ≤ (n : ℝ≥0∞)⁻¹ := by
      calc (n : ℝ≥0∞)⁻¹ / 2 + 2 * δ ≤ (n : ℝ≥0∞)⁻¹ / 2 + 2 * ((n : ℝ≥0∞)⁻¹ / 2 / 2) := by gcongr
        _ = (n : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.add_halves]
    refine (pos_iff_ne_zero.2 fun h0 ↦ ?_).trans_le (measure_mono (eball_subset_eball hr))
    rw [h0, zero_add] at hx
    exact ((isMinOn_iff.1 hx₀ x (mem_univ x)).trans hx).not_gt hδm
  · obtain ⟨ε, hε, hεU⟩ := EMetric.isOpen_iff.1 hU x hx
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    exact (interior_subset (mem_iInter.1 hp n) x).ne'
      (measure_mono_null ((eball_subset_eball hn.le).trans hεU) hU0)

end TauCeti.GHPSpace
