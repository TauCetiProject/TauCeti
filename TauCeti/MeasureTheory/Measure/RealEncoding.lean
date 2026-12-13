/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.Instances.CantorSet
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Almost-everywhere continuous real encoding

This module encodes a separable metric standard Borel space in the real line. For every s-finite
Borel measure, the encoding can be chosen continuous almost everywhere. Convergence of encoded
sequences implies convergence of the original sequences.

The encoding argument is adapted from Igor Kortchemski's
`BGW/Probability/SkorokhodRepresentationEncoding.lean` in random-trees-lean v1.0.1. Countably
many continuity balls replace the measurable partitions used there.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace MeasureTheory.Measure

private theorem tendsto_of_tendsto_code {S : Type*} [PseudoMetricSpace S]
    (d : ℕ → S) (hd : DenseRange d) (r : ℕ → ℝ)
    (hr : ∀ m, r m ∈ Ioo 0 ((1 / 2 : ℝ) ^ m)) {C : S → ℕ → ℕ → Bool}
    (hC : ∀ x m k, C x m k = true ↔ x ∈ Metric.ball (d k) (r m))
    {e : (ℕ → ℕ → Bool) → ℝ} (he : Topology.IsInducing e) (u : ℕ → S) (x : S)
    (hu : Tendsto (fun n => e (C (u n))) atTop (𝓝 (e (C x)))) : Tendsto u atTop (𝓝 x) := by
  have hcode : Tendsto (fun n => C (u n)) atTop (𝓝 (C x)) :=
    he.tendsto_nhds_iff.mpr hu
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hpow : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hr0 : Tendsto (fun m => 2 * r m) atTop (𝓝 0) := by
    have hr_nonneg (m : ℕ) : 2 * 0 ≤ 2 * r m :=
      mul_le_mul_of_nonneg_left (hr m).1.le (by norm_num)
    have hr_le (m : ℕ) : 2 * r m ≤ 2 * (1 / 2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left (hr m).2.le (by norm_num)
    have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hpow.const_mul 2) (Eventually.of_forall hr_nonneg) (Eventually.of_forall hr_le)
    simpa only [mul_zero] using ht
  obtain ⟨m, hm⟩ := (hr0.eventually (gt_mem_nhds hε)).exists
  obtain ⟨k, hk⟩ := (Metric.denseRange_iff.1 hd) x (r m) (hr m).1
  have hc := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hcode m) k).eventually
    ((isOpen_discrete {C x m k}).mem_nhds rfl)
  apply eventually_atTop.mp
  filter_upwards [hc] with n hn
  have hxball : x ∈ Metric.ball (d k) (r m) := Metric.mem_ball.2 hk
  have hCt : C (u n) m k = true := hn.trans ((hC x m k).mpr hxball)
  have hnball : u n ∈ Metric.ball (d k) (r m) := (hC (u n) m k).mp hCt
  have hdist : dist (u n) x < 2 * r m := by
    have h₁ := Metric.mem_ball.1 hnball
    have h₂ : dist (d k) x < r m := by simpa [dist_comm] using hk
    linarith [dist_triangle (u n) (d k) x]
  exact hdist.trans hm

/-- An s-finite Borel measure on a separable metric space has a measurable real encoding that is
continuous almost everywhere and reflects sequential convergence. -/
theorem exists_ae_continuous_real_encoding {S : Type*} [MetricSpace S]
    [SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    [StandardBorelSpace S] (μ : Measure S) [SFinite μ] :
    ∃ g : S → ℝ, MeasurableEmbedding g ∧ (∀ᵐ x ∂μ, ContinuousAt g x) ∧
      ∀ (u : ℕ → S) (x : S),
        Tendsto (fun n => g (u n)) atTop (𝓝 (g x)) → Tendsto u atTop (𝓝 x) := by
  classical
  cases isEmpty_or_nonempty S with
  | inl h =>
      let g : S → ℝ := fun x => h.elim x
      refine ⟨g, (measurable_of_empty g).measurableEmbedding (fun x => h.elim x), ?_, ?_⟩
      · exact ae_of_all _ fun x => h.elim x
      · intro u
        exact h.elim (u 0)
  | inr h =>
    let _ := h
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq S
    have hpow_pos (m : ℕ) : 0 < (1 / 2 : ℝ) ^ m := by positivity
    choose r hr hnull using fun m : ℕ => μ.exists_forall_null_frontier_thickening
      (fun k ↦ {d k}) (hpow_pos m)
    simp only [Metric.thickening_singleton] at hnull
    let C : S → ℕ → ℕ → Bool := fun x m k => if x ∈ Metric.ball (d k) (r m) then true else false
    have hCmeas : Measurable C := by
      apply Measurable.of_eval
      intro m
      apply Measurable.of_eval
      intro k
      exact Measurable.ite measurableSet_ball measurable_const measurable_const
    let H : (ℕ → ℕ → Bool) ≃ₜ cantorSet :=
      cantorSpaceHomeomorphNatToCantorSpace.symm.trans cantorSetHomeomorphNatToBool.symm
    let e : (ℕ → ℕ → Bool) → ℝ := fun c => (H c : ℝ)
    have he : Topology.IsEmbedding e := Topology.IsEmbedding.subtypeVal.comp H.isEmbedding
    let g : S → ℝ := e ∘ C
    have hreflect (u : ℕ → S) (x : S)
        (hu : Tendsto (fun n => g (u n)) atTop (𝓝 (g x))) : Tendsto u atTop (𝓝 x) :=
      tendsto_of_tendsto_code d hd r hr (fun x m k => by simp [C]) he.isInducing u x hu
    have hinj : Function.Injective g := by
      intro x y hxy
      have ht : Tendsto (fun _ : ℕ => x) atTop (𝓝 y) := by
        apply hreflect
        have hconst : Tendsto (fun _ : ℕ => g y) atTop (𝓝 (g y)) := tendsto_const_nhds
        simpa only [hxy] using hconst
      exact tendsto_nhds_unique tendsto_const_nhds ht
    refine ⟨g, (he.continuous.measurable.comp hCmeas).measurableEmbedding hinj, ?_, hreflect⟩
    have hgood : ∀ᵐ x ∂μ, ∀ m k, x ∉ frontier (Metric.ball (d k) (r m)) := by
      apply ae_all_iff.mpr
      intro m
      apply ae_all_iff.mpr
      intro k
      exact ae_iff.mpr (by simpa using hnull m k)
    let _ : Zero Bool := ⟨false⟩
    filter_upwards [hgood] with x hx
    have hCx : ContinuousAt C x :=
      continuousAt_pi.mpr fun m => continuousAt_pi.mpr fun k =>
        (continuousOn_const : ContinuousOn (fun _ : S => true) _).continuousAt_indicator (hx m k)
    exact he.continuous.continuousAt.comp hCx

end MeasureTheory.Measure
