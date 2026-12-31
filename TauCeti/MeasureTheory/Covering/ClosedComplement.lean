/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.Measure.Ball.Semicontinuity

/-!
# Covering the complement of a closed set

In a pseudometric space, we cover the complement of a closed σ-compact set by countably many
pieces and control the measure of small balls centred in the closed set that meet each piece.
-/

public section

open Filter Metric MeasureTheory Set Topology
open scoped ENNReal

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] {X : Set α}

/-- Let `μ` be σ-finite and positive on nonempty open sets. The complement of a closed
σ-compact set `X` is covered by sets `C n ∩ W n` with `C n` of finite measure and `W n` open.
For each `x ∈ X` and all sufficiently small `r > 0` depending only on `x`, every `W n` meeting
`closedBall x r` satisfies `e n ≤ r * μ (closedBall x r)` for a fixed `e n > 0`. -/
theorem IsClosed.exists_cover_compl_le_mul_measure_closedBall (hX : IsClosed X)
    (hσ : IsSigmaCompact X) (μ : Measure α) [SigmaFinite μ] [μ.IsOpenPosMeasure] :
    ∃ (C W : ℕ → Set α) (e : ℕ → ℝ≥0∞), (∀ n, μ (C n) ≠ ∞ ∧ IsOpen (W n) ∧ e n ≠ 0) ∧
      Xᶜ ⊆ ⋃ n, C n ∩ W n ∧
      ∀ x ∈ X, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n, (W n ∩ closedBall x r).Nonempty →
        e n ≤ ENNReal.ofReal r * μ (closedBall x r) := by
  obtain ⟨K, hK, hcov⟩ := hσ
  obtain ⟨a, ha, ha₀, hlim⟩ := exists_seq_strictAnti_tendsto' (one_pos : (0 : ℝ≥0∞) < 1)
  -- positive lower bounds for measures of balls of radius `a (n + 1)` centred in `accumulate K n`
  choose m hm hmK using fun n ↦
    (isCompact_accumulate hK n).exists_pos_forall_le_measure_eball μ (ha₀ (n + 1)).1.ne'
  refine ⟨spanningSets μ, fun n ↦ {y | a (n + 1) < infEDist y X}, fun n ↦ a (n + 1) * m n,
    fun n ↦ ⟨(measure_spanningSets_lt_top μ n).ne,
      isOpen_lt continuous_const continuous_infEDist,
      mul_ne_zero (ha₀ (n + 1)).1.ne' (hm n).ne'⟩, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have hpos : 0 < infEDist y X :=
      infEDist_pos_iff_notMem_closure.2 (by rwa [hX.closure_eq])
    obtain ⟨n, hn, hyn⟩ :=
      ((hlim.eventually_lt_const hpos).and (eventually_mem_spanningSets μ y)).exists
    exact mem_iUnion.2 ⟨n, hyn, (ha n.lt_succ_self).trans hn⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (show x ∈ ⋃ n, K n from hcov.symm ▸ hx)
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal r < a (j + 1) :=
    ((ENNReal.continuous_ofReal.tendsto' 0 0 ENNReal.ofReal_zero).mono_left
      nhdsWithin_le_nhds).eventually_lt_const (ha₀ (j + 1)).1
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hr hr₀ n ⟨y, hyW, hyx⟩
  rw [← closedEBall_ofReal (mem_Ioi.1 hr₀).le] at hyx ⊢
  -- `closedBall x r` only meets `W n` if `r` is larger than `a (n + 1)`, so `n` is large
  have har : a (n + 1) < ENNReal.ofReal r :=
    (mem_ofPred_eq.mp hyW).trans_le ((infEDist_le_edist_of_mem hx).trans hyx)
  have hjn : j ≤ n := Nat.le_of_succ_le_succ (ha.lt_iff_gt.1 (har.trans hr)).le
  gcongr
  exact (hmK n x (mem_accumulate.2 ⟨j, hjn, hj⟩)).trans
    (measure_mono (eball_subset_closedEBall.trans (closedEBall_subset_closedEBall har.le)))
