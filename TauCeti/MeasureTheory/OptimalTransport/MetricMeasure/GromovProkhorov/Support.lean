/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov

/-!
# Diameters of supports under Gromov–Prokhorov convergence

The Gromov–Prokhorov distance ignores small masses, so a small mass far away can make the support
of a measure much larger than that of a measure close to it. It cannot make it much smaller: the
diameter of the support is lower semicontinuous for the Gromov–Prokhorov distance.

## Main results

* `Filter.Tendsto.ediam_support_le_liminf_of_gromovProkhorovEDist`: if measures converge to `ν` for
  the Gromov–Prokhorov distance, the diameter of the support of `ν` is at most the lower limit of
  the diameters of their supports.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TauCeti

/-- **The diameter of the support is lower semicontinuous** for the Gromov–Prokhorov distance: if
the distance of `μ i` and `ν` tends to `0`, then the diameter of the support of `ν` is at most the
lower limit of the diameters of the supports of the `μ i`. The diameters may be infinite, and the
inequality may be strict. -/
theorem _root_.Filter.Tendsto.ediam_support_le_liminf_of_gromovProkhorovEDist {ι : Type*}
    {l : Filter ι} {X : ι → Type*} [∀ i, PseudoEMetricSpace (X i)]
    [∀ i, HereditarilyLindelofSpace (X i)] [∀ i, MeasurableSpace (X i)] {Y : Type*}
    [PseudoEMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : ∀ i, Measure (X i)}
    {ν : Measure Y}
    (h : Tendsto (fun i ↦ gromovProkhorovEDist (μ i) ν) l (𝓝 0)) :
    ediam ν.support ≤ liminf (fun i ↦ ediam (μ i).support) l := by
  refine ediam_le fun y hy y' hy' ↦ le_of_forall_lt_imp_le_of_dense fun c hc ↦
    le_liminf_of_le (by isBoundedDefault) ?_
  -- Balls of a small radius `η` about `y` and `y'` have positive masses.
  obtain ⟨η, hη, hηc⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 4) (b := edist y y' - c)
    (by finiteness) (tsub_pos_of_lt hc).ne'
  have hη0 : 0 < (η : ℝ≥0∞) := by exact_mod_cast hη
  have hpos {z : Y} (hz : z ∈ ν.support) : 0 < ν (eball z η) :=
    (Measure.mem_support_iff_forall z).1 hz _ (eball_mem_nhds z hη0)
  filter_upwards [h.eventually_lt_const (lt_min hη0 (lt_min (hpos hy) (hpos hy')))] with i hi
  obtain ⟨δ, hδ, hδ'⟩ := exists_between hi
  obtain ⟨f, hf, -, hle⟩ := exists_isMetricCoupling_of_gromovProkhorovEDist_lt hδ
  have hδη : δ < η := hδ'.trans_le (min_le_left _ _)
  -- So the support of `μ i` has a point within `2 * η` of `y`, and one within `2 * η` of `y'`.
  have hex {z : Y} (hz : δ < ν (eball z η)) : ∃ x ∈ (μ i).support, f x z ≤ 2 * η := by
    have hmass : 0 < μ i {x | ∃ w ∈ eball z η, f x w < δ} := by
      by_contra! h0
      have := hle _ (measurableSet_eball (x := z) (ε := η))
      rw [nonpos_iff_eq_zero.1 h0, zero_add] at this
      exact this.not_gt hz
    obtain ⟨x, ⟨w, hw, hxw⟩, hx⟩ := Measure.nonempty_inter_support_of_pos hmass
    refine ⟨x, hx, (hf.le_add_edist_right x z w).trans ?_⟩
    rw [two_mul]
    exact add_le_add (hxw.trans hδη).le (mem_eball.1 hw).le
  obtain ⟨x, hx, hxy⟩ := hex (hδ'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨x', hx', hxy'⟩ := hex (hδ'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  by_contra! hlt
  refine lt_irrefl (edist y y') ?_
  calc edist y y' ≤ f x y + f x y' := hf.edist_right_le x y y'
    _ ≤ f x y + (edist x x' + f x' y') := by gcongr; exact hf.le_edist_add_left x x' y'
    _ ≤ 2 * η + (ediam (μ i).support + 2 * η) := by
        gcongr
        exact edist_le_ediam_of_mem hx hx'
    _ = ediam (μ i).support + η * 4 := by ring
    _ < c + (edist y y' - c) := ENNReal.add_lt_add hlt hηc
    _ = edist y y' := add_tsub_cancel_of_le hc.le

end TauCeti
