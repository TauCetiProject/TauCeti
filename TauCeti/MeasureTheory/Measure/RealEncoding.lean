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

This module encodes in the real line a separable metrizable space with a standard Borel measurable
structure in which the open sets of the given topology are measurable. For every s-finite measure,
the encoding can be chosen continuous almost everywhere. If `g (u n) → g x`, then
`u n → x`; convergence of the codes alone is not claimed to imply convergence in the original
space.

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
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm_pow⟩ :=
    exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have hm : 2 * r m < ε := by
    have hrm := (hr m).2.trans hm_pow
    linarith
  obtain ⟨k, hk⟩ := (Metric.denseRange_iff.1 hd) x (r m) (hr m).1
  have hc := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hcode m) k).eventually
    ((isOpen_discrete {C x m k}).mem_nhds rfl)
  filter_upwards [hc] with n hn
  have hxball : x ∈ Metric.ball (d k) (r m) := Metric.mem_ball.2 hk
  have hCt : C (u n) m k = true := hn.trans ((hC x m k).mpr hxball)
  have hnball : u n ∈ Metric.ball (d k) (r m) := (hC (u n) m k).mp hCt
  have hdist : dist (u n) x < 2 * r m := by
    rw [two_mul]
    exact Metric.dist_lt_add_of_nonempty_ball_inter_ball
      ⟨d k, Metric.mem_ball_comm.mp hnball, Metric.mem_ball_comm.mp hxball⟩
  exact hdist.trans hm

/-- Let `S` be a separable metrizable topological space with a standard Borel measurable structure
whose open sets are measurable. Every s-finite measure on `S` has a measurable real embedding that
is continuous almost everywhere and reflects sequential convergence: `g (u n) → g x` implies
`u n → x`. -/
theorem exists_ae_continuous_real_encoding {S : Type*} [TopologicalSpace S]
    [TopologicalSpace.MetrizableSpace S] [SeparableSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [StandardBorelSpace S] (μ : Measure S) [SFinite μ] :
    ∃ g : S → ℝ, MeasurableEmbedding g ∧ (∀ᵐ x ∂μ, ContinuousAt g x) ∧
      ∀ (u : ℕ → S) (x : S),
        Tendsto (fun n => g (u n)) atTop (𝓝 (g x)) → Tendsto u atTop (𝓝 x) := by
  classical
  let _ := TopologicalSpace.metrizableSpaceMetric S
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
    let _ : Zero Bool := ⟨false⟩
    let C : S → ℕ → ℕ → Bool := fun x m k =>
      Set.indicator (Metric.ball (d k) (r m)) (fun _ ↦ true) x
    have hCmeas : Measurable C := Measurable.of_eval fun m ↦ Measurable.of_eval fun k ↦
      measurable_const.indicator measurableSet_ball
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
      exact tendsto_const_nhds_iff.mp
        (hreflect (fun _ ↦ x) y (tendsto_const_nhds_iff.mpr hxy))
    refine ⟨g, (he.continuous.measurable.comp hCmeas).measurableEmbedding hinj, ?_, hreflect⟩
    have hgood : ∀ᵐ x ∂μ, ∀ m k, x ∉ frontier (Metric.ball (d k) (r m)) :=
      ae_all_iff.2 fun m ↦ ae_all_iff.2 fun k ↦ measure_eq_zero_iff_ae_notMem.1 (hnull m k)
    filter_upwards [hgood] with x hx
    have hCx : ContinuousAt C x :=
      continuousAt_pi.mpr fun m => continuousAt_pi.mpr fun k =>
        (continuousOn_const : ContinuousOn (fun _ : S => true) _).continuousAt_indicator (hx m k)
    exact he.continuous.continuousAt.comp hCx

end MeasureTheory.Measure
