/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Topology.MetricSpace.GromovHausdorff.RealTree
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.RealTree
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.UnitIntervalGrid
import TauCeti.Topology.MetricSpace.RealTree.AddCircle
import TauCeti.Topology.MetricSpace.RealTree.FourPoint

/-!
# The measured real trees do not form an open set

The classes of rooted compact real trees with a probability measure form a closed set, by
`TauCeti.isClosed_setOf_isRealTree_rootedGHPSpace`: a limit of real trees is a real tree. They do
not form an open set, since two sequences of spaces that are not real trees converge to a real tree:

* the grids `{0, 1/n, …, 1}`, for `n ≥ 1`, rooted at `0` with their uniform measures, converge to
  `[0, 1]`, rooted at `0` with Lebesgue measure;
* the circles of positive length tending to `0`, with any roots and any probability measures,
  converge to a point.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open TauCeti.Examples.GromovHausdorffRealTree (Grid not_isRealTree_grid)
open scoped unitInterval

namespace TauCeti.Examples.GromovHausdorffProkhorovRealTree

/-- If the classes of rooted measured spaces converge and the spaces are real trees frequently along
the filter, the limit is a real tree. -/
example {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {x : ∀ i, X i} {μ : ∀ i, ProbabilityMeasure (X i)} {y : Y} {ν : ProbabilityMeasure Y}
    (h : Tendsto (fun i ↦ toRootedGHPSpace (X i) (x i) (μ i)) l (𝓝 (toRootedGHPSpace Y y ν)))
    (hX : ∃ᶠ i in l, IsRealTree (X i)) : IsRealTree Y := by
  simpa using isClosed_setOf_isRealTree_rootedGHPSpace.mem_of_frequently_of_tendsto
    (by simpa using hX) h

/-! ### Grids -/

/-- The set of rooted classes of measured real trees is not open: for `n ≥ 1` the grids
`{0, 1/n, …, 1}` are not real trees, and they converge to `[0, 1]`. -/
example : ¬ IsOpen {p : RootedGHPSpace | IsRealTree p.Rep} := fun hopen ↦ by
  have hI : toRootedGHPSpace I 0 (volume : Measure I).toProbabilityMeasure ∈
      {p : RootedGHPSpace | IsRealTree p.Rep} := by
    simpa using isRealTree_Icc (zero_le_one (α := ℝ))
  have hlim : Tendsto (fun n ↦ toRootedGHPSpace (Grid n) ⟨0, 0, unitInterval.closedGridPoint_zero n⟩
      (uniformOn univ).toProbabilityMeasure) atTop
      (𝓝 (toRootedGHPSpace I 0 (volume : Measure I).toProbabilityMeasure)) := by
    refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (h := fun n : ℕ ↦ 2 * ENNReal.ofReal (1 / (n + 1))) ?_
      (fun _ ↦ zero_le) fun n ↦ by
        simpa using unitInterval.rootedGHPEDist_uniformOn_closedGrid_volume_le n
          ⟨0, 0, unitInterval.closedGridPoint_zero n⟩)
    simpa using ENNReal.Tendsto.const_mul (a := 2)
      (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) (.inr (by simp))
  obtain ⟨n, hn, hn0⟩ :=
    ((hlim.eventually_mem (hopen.mem_nhds hI)).and (eventually_ne_atTop 0)).exists
  exact not_isRealTree_grid hn0 (by simpa using hn)

/-! ### Circles -/

/-- Circles of positive length tending to `0`, with any roots and any probability measures, are not
real trees and converge to a point, which is one. -/
example {p : ℕ → ℝ} [∀ n, Fact (0 < p n)] (hp : Tendsto p atTop (𝓝 0)) (x : ∀ n, AddCircle (p n))
    (μ : ∀ n, ProbabilityMeasure (AddCircle (p n))) (ν : ProbabilityMeasure (Icc (0 : ℝ) 0))
    (y : Icc (0 : ℝ) 0) :
    (∀ n, ¬ IsRealTree (toRootedGHPSpace _ (x n) (μ n)).Rep) ∧
      IsRealTree (toRootedGHPSpace _ y ν).Rep ∧
      Tendsto (fun n ↦ toRootedGHPSpace _ (x n) (μ n)) atTop (𝓝 (toRootedGHPSpace _ y ν)) := by
  refine ⟨fun n h ↦ ?_, ?_, ?_⟩
  · rw [isRealTree_rep_toRootedGHPSpace_iff] at h
    exact AddCircle.not_fourPointCondition (Fact.out : 0 < p n).ne' h.fourPointCondition
  · simpa using isRealTree_Icc (le_refl (0 : ℝ))
  · have hle (n : ℕ) : edist (toRootedGHPSpace _ (x n) (μ n)) (toRootedGHPSpace _ y ν) ≤
        3 / 2 * ENNReal.ofReal (|p n| / 2) := by
      have hdiam : Metric.ediam (univ : Set (AddCircle (p n))) ≤ ENNReal.ofReal (|p n| / 2) :=
        Metric.ediam_le_of_forall_dist_le fun a _ b _ ↦
          (dist_eq_norm a b).trans_le (AddCircle.norm_le_half_period _ (Fact.out : 0 < p n).ne')
      refine (edist_toRootedGHPSpace _ _ _ _).trans_le <|
        (rootedGHPEDist_le_mul_max_ediam (by simp) _ _).trans ?_
      rw [Metric.ediam_subsingleton (s := (univ : Set (Icc (0 : ℝ) 0))) subsingleton_univ,
        max_eq_left zero_le]
      gcongr
    refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ?_ (fun _ ↦ zero_le) hle)
    simpa using ENNReal.Tendsto.const_mul (a := 3 / 2)
      (ENNReal.tendsto_ofReal (hp.abs.div_const 2)) (.inr (by finiteness))

end TauCeti.Examples.GromovHausdorffProkhorovRealTree
