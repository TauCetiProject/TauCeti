/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
public import TauCeti.MeasureTheory.Density.Topology.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.MeasureTheory.Measure.BallSemicontinuity

/-!
# The density topology is not normal

Let `μ` be a locally finite measure without point masses that charges every nonempty open set of a
nonempty proper metric space, such as Lebesgue measure on `ℝ`. The density topology of `μ` is not
normal (`TauCeti.not_normalSpace_densityTopology`), although it is Hausdorff.

## Proof

Let `Q` be a countable set dense for the topology of the metric. It is null, so it is contained in
a null `Gδ` set `G`, and `H = G \ Q` is null and residual for the topology of the metric. Null sets
are closed in the density topology, so `Q` and `H` are disjoint closed sets. Suppose that they lie
in disjoint density-open sets `U` and `V`. Let `D n` be the set of points `x` such that
`μ (ball x r \ V) ≤ μ (closedBall x r) / 4` for every `r ∈ (0, 1 / (n + 1))`. By semicontinuity of
the measure of a ball in its centre, `D n` is closed for the topology of the metric, and the `D n`
cover `V`, hence the residual set `H`. By Baire's theorem some `D n` has an interior point, hence
contains a point `q` of `Q`. In small balls about `q` the complement of `V` takes at most a quarter
of the measure, and so does the complement of `U`, as `q` is a density point of `U`. Since `U` and
`V` are disjoint, their complements cover the ball, a contradiction.

## References

* B. S. Thomson, *Real Functions*, Lecture Notes in Mathematics 1170, Springer, 1985, Example 9.2,
  p. 19.
* C. Goffman, C. J. Neugebauer and T. Nishiura, *Density topology and approximate continuity*, Duke
  Math. J. 28 (1961), 497–506.
-/

public section

open Filter Metric MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace TauCeti

/-- A null set for an outer regular measure is contained in a null `Gδ` set. -/
private theorem exists_isGδ_superset_measure_eq_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [μ.OuterRegular] {s : Set X} (hs : μ s = 0) :
    ∃ t, s ⊆ t ∧ IsGδ t ∧ μ t = 0 := by
  choose U hsU hUo hU using fun n : ℕ =>
    s.exists_isOpen_lt_of_lt (μ := μ) ((n : ℝ≥0∞) + 1)⁻¹ (by simp [hs])
  refine ⟨⋂ n, U n, subset_iInter hsU, .iInter_of_isOpen hUo, ?_⟩
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_inv_nat_nhds_zero.comp
    (tendsto_add_atTop_nat 1)) fun n => ?_) zero_le
  simpa using (measure_mono (iInter_subset U n)).trans (hU n).le

/-- If `s` has density zero at `x`, then in small closed balls around `x` it has at most a quarter
of the measure of the ball. -/
private theorem HasDensityZeroAt.eventually_measure_inter_le {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] {μ : Measure α} {s : Set α} {x : α} (h : HasDensityZeroAt s x μ) :
    ∀ᶠ r in 𝓝[>] 0, μ (s ∩ closedBall x r) ≤ (4⁻¹ : ℝ≥0) • μ (closedBall x r) := by
  have h4 : (0 : ℝ≥0∞) < (4⁻¹ : ℝ≥0) := by norm_num
  filter_upwards [(hasDensityAt_iff.1 h).eventually (gt_mem_nhds h4)] with r hr
  exact (ENNReal.div_le_iff_le_mul (.inr ENNReal.coe_ne_top) (.inr h4.ne')).1 hr.le

variable {α : Type*} [MetricSpace α] [ProperSpace α] [MeasurableSpace α] [BorelSpace α]
  {μ : Measure α} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Let `U` and `V` be disjoint and let `q` be a density point of `U`. Then it is impossible that,
for all small `r`, at most a quarter of the measure of `closedBall q r` is taken by the points of
`ball q r` outside `V`: together, the complements of `U` and `V` would fill at most half of a
closed ball whose boundary sphere is null. -/
private theorem not_forall_measure_ball_le_of_disjoint {U V : Set α} {q : α} {δ : ℝ} (hδ : 0 < δ)
    (hU : IsDensityPoint U q μ) (hUV : Disjoint U V) :
    ¬ ∀ r ∈ Ioo 0 δ, μ.restrict Vᶜ (ball q r) ≤ ((4⁻¹ : ℝ≥0) • μ) (closedBall q r) := by
  intro hV
  obtain ⟨ε, hε, hεs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((HasDensityZeroAt.eventually_measure_inter_le (isDensityPoint_iff.1 hU)).and <|
      (eventually_measure_closedBall_ne_zero_ne_top μ q).and (Ioo_mem_nhdsGT hδ))
  -- Only countably many spheres about `q` have positive measure.
  have hcount : {t : ℝ | 0 < μ {y | dist y q = t}}.Countable :=
    Measure.countable_meas_level_set_pos (measurable_id'.dist measurable_const)
  obtain ⟨r, hrS, hr⟩ := (hcount.dense_compl ℝ).exists_between (mem_Ioi.1 hε)
  obtain ⟨hUr, ⟨h0, htop⟩, hrδ⟩ := hεs hr
  have hsphere : μ (sphere q r) = 0 := by
    rw [mem_compl_iff, mem_ofPred, not_lt, nonpos_iff_eq_zero] at hrS
    exact measure_mono_null (fun y hy => mem_sphere.1 hy) hrS
  have hball : μ (closedBall q r) ≤ μ (ball q r) := by
    rw [← ball_union_sphere]
    exact (measure_union_le _ _).trans (by rw [hsphere, add_zero])
  have hVr : μ (ball q r ∩ Vᶜ) ≤ (4⁻¹ : ℝ≥0) • μ (closedBall q r) := by
    simpa only [Measure.restrict_apply measurableSet_ball, smul_apply] using hV r hrδ
  have hcover : ball q r ⊆ (Uᶜ ∩ closedBall q r) ∪ (ball q r ∩ Vᶜ) := fun y hy => by
    by_cases hyU : y ∈ U
    · exact .inr ⟨hy, disjoint_left.1 hUV hyU⟩
    · exact .inl ⟨hyU, ball_subset_closedBall hy⟩
  have hhalf : μ (closedBall q r) ≤ (2⁻¹ : ℝ≥0) • μ (closedBall q r) :=
    calc μ (closedBall q r) ≤ μ (Uᶜ ∩ closedBall q r) + μ (ball q r ∩ Vᶜ) :=
          hball.trans ((measure_mono hcover).trans (measure_union_le _ _))
      _ ≤ (4⁻¹ : ℝ≥0) • μ (closedBall q r) + (4⁻¹ : ℝ≥0) • μ (closedBall q r) :=
          add_le_add hUr hVr
      _ = (2⁻¹ : ℝ≥0) • μ (closedBall q r) := by
          rw [← add_smul]
          norm_num
  refine hhalf.not_gt ?_
  rw [ENNReal.smul_def, smul_eq_mul]
  exact (ENNReal.mul_lt_mul_left h0 htop (by norm_num : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) < 1)).trans_eq
    (one_mul _)

/-- If `Q` is dense and `H` is residual for the topology of the metric, then `Q` and `H` are not
contained in disjoint open sets of the density topology. -/
private theorem not_separatedNhds_densityTopology [Nonempty α] {Q H : Set α} (hQ : Dense Q)
    (hH : H ∈ residual α) : ¬ @SeparatedNhds α (densityTopology μ) Q H := by
  rintro ⟨U, V, hU, hV, hQU, hHV, hUV⟩
  -- `D n` consists of the centres of balls of radius less than `1 / (n + 1)` in which the
  -- complement of `V` takes at most a quarter of the measure.
  let D (n : ℕ) : Set α := {x | ∀ r ∈ Ioo (0 : ℝ) (1 / (n + 1)),
    μ.restrict Vᶜ (ball x r) ≤ ((4⁻¹ : ℝ≥0) • μ) (closedBall x r)}
  have hDc (n : ℕ) : IsClosed (D n) :=
    Measure.isClosed_setOf_forall_measure_ball_le_measure_closedBall _ _
  have hVD : V ⊆ ⋃ n, D n := fun x hx => by
    obtain ⟨ε, hε, hεs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (HasDensityZeroAt.eventually_measure_inter_le (isDensityPoint_iff.1
        ((isOpen_densityTopology_iff.1 hV).isDensityPoint hx)))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mem_Ioi.1 hε)
    refine mem_iUnion.2 ⟨n, fun r hr => ?_⟩
    rw [Measure.restrict_apply measurableSet_ball, smul_apply, inter_comm]
    exact (measure_mono (inter_subset_inter_right _ ball_subset_closedBall)).trans
      (hεs ⟨hr.1, hr.2.trans hn⟩)
  -- By Baire's theorem some `D n` contains a ball, hence a point of `Q`.
  obtain ⟨n, hn⟩ : ∃ n, (interior (D n)).Nonempty := by
    by_contra! hempty
    exact not_isMeagre_of_mem_residual (Filter.mem_of_superset hH (hHV.trans hVD))
      (isMeagre_iUnion fun n => ((hDc n).isNowhereDense_iff.2 (hempty n)).isMeagre)
  obtain ⟨q, hqD, hqQ⟩ := hQ.inter_open_nonempty _ isOpen_interior hn
  exact not_forall_measure_ball_le_of_disjoint Nat.one_div_pos_of_nat
    ((isOpen_densityTopology_iff.1 hU).isDensityPoint (hQU hqQ)) hUV (interior_subset hqD)

/-- **The density topology is not normal**, for a locally finite measure without point masses that
charges every open set of a nonempty proper metric space, such as Lebesgue measure on `ℝ`. -/
theorem not_normalSpace_densityTopology [Nonempty α] [NullSingletonClass μ] :
    ¬ @NormalSpace α (densityTopology μ) := by
  intro h
  obtain ⟨Q, hQc, hQd⟩ := exists_countable_dense α
  have hQ0 : μ Q = 0 := hQc.measure_zero μ
  obtain ⟨G, hQG, hG, hG0⟩ := exists_isGδ_superset_measure_eq_zero hQ0
  -- The complement of `Q` is residual, since singletons are closed and null.
  have hQr : Qᶜ ∈ residual α := by
    rw [← biUnion_of_singleton Q, compl_iUnion₂]
    refine (countable_bInter_mem hQc).2 fun q _ =>
      residual_of_dense_open isOpen_compl_singleton (interior_eq_empty_iff_dense_compl.1 ?_)
    exact μ.interior_eq_empty_of_null (measure_singleton q)
  exact not_separatedNhds_densityTopology hQd
    (Filter.inter_mem (residual_of_dense_Gδ hG (hQd.mono hQG)) hQr)
    (@NormalSpace.normal α (densityTopology μ) h Q (G ∩ Qᶜ)
      (isClosed_densityTopology_of_measure_eq_zero hQ0)
      (isClosed_densityTopology_of_measure_eq_zero (measure_mono_null inter_subset_left hG0))
      (disjoint_compl_right.mono_right inter_subset_right))

end TauCeti
