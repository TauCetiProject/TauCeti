/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.Probability.Quantile

/-!
# Joint-law Skorokhod coupling

Weakly convergent probability laws on a metrizable second-countable space with a standard
Borel structure compatible with its Borel σ-algebra admit a joint law under which the canonical
path coordinates converge almost surely to the limiting canonical coordinate. The proof encodes
the space in the real line using countably many small balls with null boundaries and the Cantor
set, applies the real quantile coupling, and pushes the resulting law forward to sequences in the
original space.

The encoding and quantile arguments are adapted from Igor Kortchemski's
`BGW.Probability.SkorokhodRepresentationEncoding` and
`BGW.Probability.SkorokhodRepresentationReal` in random-trees-lean v1.0.1. The countable
continuity balls replace the measurable partitions used there. The theorem is Billingsley,
*Convergence of Probability Measures*, second edition (1999), Theorem 6.7, pp. 70–71. The proof
uses a real quantile coupling.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open ProbabilityTheory
open scoped Topology

namespace MeasureTheory.ProbabilityMeasure

open scoped Classical in
private theorem continuousAt_membership {S : Type*} [TopologicalSpace S]
    (A : Set S) {x : S} (hx : x ∉ frontier A) :
    ContinuousAt (fun y => if y ∈ A then true else false) x := by
  classical
  by_cases hxA : x ∈ A
  · have hi : x ∈ interior A := (mem_interior_iff_notMem_frontier hxA).mpr hx
    apply (continuousAt_const : ContinuousAt (fun _ : S => true) x).congr
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
    simp [hy]
  · have hi : x ∈ interior Aᶜ :=
      (mem_interior_iff_notMem_frontier hxA).mpr (by simpa using hx)
    apply (continuousAt_const : ContinuousAt (fun _ : S => false) x).congr
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
    have hyA : y ∉ A := hy
    simp [hyA]

private theorem tendsto_of_tendsto_code {S : Type*} [PseudoMetricSpace S]
    (d : ℕ → S) (hd : DenseRange d) (r : ℕ → ℝ)
    (hr : ∀ m, r m ∈ Ioo 0 ((1 / 2 : ℝ) ^ m)) {C : S → ℕ → ℕ → Bool}
    (hC : ∀ x m k, C x m k = true ↔ x ∈ Metric.ball (d k) (r m))
    {e : (ℕ → ℕ → Bool) → ℝ} (he : Topology.IsEmbedding e) (u : ℕ → S) (x : S)
    (hu : Tendsto (fun n => e (C (u n))) atTop (𝓝 (e (C x)))) : Tendsto u atTop (𝓝 x) := by
  have hcode : Tendsto (fun n => C (u n)) atTop (𝓝 (C x)) :=
    he.isInducing.tendsto_nhds_iff.mpr hu
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hpow : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hr0 : Tendsto (fun m => 2 * r m) atTop (𝓝 0) := by
    have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hpow.const_mul 2) (Eventually.of_forall fun m => show 2 * 0 ≤ 2 * r m by
        exact mul_le_mul_of_nonneg_left (hr m).1.le (by norm_num))
      (Eventually.of_forall fun m => show 2 * r m ≤ 2 * (1 / 2 : ℝ) ^ m by
        exact mul_le_mul_of_nonneg_left (hr m).2.le (by norm_num))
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
private theorem exists_ae_continuous_real_encoding {S : Type*} [MetricSpace S]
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
    choose r hr hnull using fun m : ℕ => μ.exists_forall_null_frontier_thickening
      (fun k ↦ {d k}) (show 0 < (1 / 2 : ℝ) ^ m by positivity)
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
      tendsto_of_tendsto_code d hd r hr (fun x m k => by simp [C]) he u x hu
    have hinj : Function.Injective g := by
      intro x y hxy
      have ht : Tendsto (fun _ : ℕ => x) atTop (𝓝 y) := by
        apply hreflect
        simpa only [hxy] using (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => g y) atTop (𝓝 (g y)))
      exact tendsto_nhds_unique tendsto_const_nhds ht
    refine ⟨g, (he.continuous.measurable.comp hCmeas).measurableEmbedding hinj, ?_, hreflect⟩
    have hgood : ∀ᵐ x ∂μ, ∀ m k, x ∉ frontier (Metric.ball (d k) (r m)) := by
      apply ae_all_iff.mpr
      intro m
      apply ae_all_iff.mpr
      intro k
      exact ae_iff.mpr (by simpa using hnull m k)
    filter_upwards [hgood] with x hx
    have hCx : ContinuousAt C x :=
      continuousAt_pi.mpr fun m => continuousAt_pi.mpr fun k =>
        continuousAt_membership (Metric.ball (d k) (r m)) (hx m k)
    exact he.continuous.continuousAt.comp hCx

private theorem exists_dense_cdf_tendsto {R : ℕ → ProbabilityMeasure ℝ}
    {R₀ : ProbabilityMeasure ℝ} (hlim : Tendsto R atTop (𝓝 R₀)) :
    ∃ D : Set ℝ, Dense D ∧ ∀ x ∈ D,
      Tendsto (fun n => cdf (R n : Measure ℝ) x) atTop (𝓝 (cdf (R₀ : Measure ℝ) x)) := by
  refine ⟨{x | ¬ContinuousAt (cdf (R₀ : Measure ℝ)) x}ᶜ,
    (monotone_cdf (R₀ : Measure ℝ)).countable_not_continuousAt.dense_compl ℝ,
    fun x hx => ?_⟩
  exact ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hlim (not_not.1 hx)

/-- Pointwise CDF convergence on a dense set gives quantile convergence at interior continuity
points of the limiting quantile. -/
private theorem tendsto_quantile_of_continuousWithinAt
    (μ : ℕ → Measure ℝ) (ν : Measure ℝ) {D : Set ℝ} (hD : Dense D)
    (hcdf : ∀ x ∈ D, Tendsto (fun n => cdf (μ n) x) atTop (𝓝 (cdf ν x)))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hcont : ContinuousWithinAt ν.quantile (Ioo 0 1) u) :
    Tendsto (fun n => (μ n).quantile u) atTop (𝓝 (ν.quantile u)) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨z, hzD, hxz, hzq⟩ := hD.exists_between hx
    have hF : cdf ν z < u := by
      by_contra h
      exact (not_le_of_gt hzq) ((Measure.quantile_le_iff ν hu.1 hu.2).2 (le_of_not_gt h))
    filter_upwards [(hcdf z hzD).eventually (gt_mem_nhds hF)] with n hn
    apply hxz.trans
    exact lt_of_not_ge fun h => (not_le_of_gt hn) ((Measure.quantile_le_iff (μ n) hu.1 hu.2).1 h)
  · intro y hy
    obtain ⟨z, hzD, hqz, hzy⟩ := hD.exists_between hy
    have ht : Tendsto ν.quantile (𝓝[>] u) (𝓝 (ν.quantile u)) :=
      (hcont.continuousAt (isOpen_Ioo.mem_nhds hu)).tendsto.mono_left nhdsWithin_le_nhds
    have hbelow := ht.eventually (gt_mem_nhds hqz)
    have hone : ∀ᶠ v : ℝ in 𝓝[>] u, v < 1 :=
      (eventually_lt_nhds hu.2).filter_mono nhdsWithin_le_nhds
    obtain ⟨v, ⟨hqv, hv1⟩, huv⟩ := ((hbelow.and hone).and self_mem_nhdsWithin).exists
    have hF : u < cdf ν z :=
      huv.trans_le ((Measure.quantile_le_iff ν (hu.1.trans huv) hv1).1 hqv.le)
    filter_upwards [(hcdf z hzD).eventually (lt_mem_nhds hF)] with n hn
    exact ((Measure.quantile_le_iff (μ n) hu.1 hu.2).2 hn.le).trans_lt hzy

private theorem ae_tendsto_quantile
    (μ : ℕ → Measure ℝ) (ν : Measure ℝ) {D : Set ℝ} (hD : Dense D)
    (hcdf : ∀ x ∈ D, Tendsto (fun n => cdf (μ n) x) atTop (𝓝 (cdf ν x))) :
    ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun n => (μ n).quantile u) atTop (𝓝 (ν.quantile u)) := by
  have hcount := (Measure.monotoneOn_quantile ν).countable_not_continuousWithinAt
  have hzero : (volume.restrict (Ioo (0 : ℝ) 1))
      {u ∈ Ioo 0 1 | ¬ContinuousWithinAt ν.quantile (Ioo 0 1) u} = 0 := by
    apply le_antisymm _ bot_le
    exact (Measure.restrict_apply_le _ _).trans_eq (hcount.measure_zero volume)
  have hgood : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      u ∉ {u ∈ Ioo 0 1 | ¬ContinuousWithinAt ν.quantile (Ioo 0 1) u} := by
    exact ae_iff.2 (by simpa only [mem_ofPred_eq, not_not] using hzero)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hgood] with u hu hg
  apply tendsto_quantile_of_continuousWithinAt μ ν hD hcdf hu
  by_contra hc
  exact hg ⟨hu, hc⟩

private theorem map_invFun_of_map_eq {S : Type*} [MeasurableSpace S] [Nonempty S]
    {g : S → ℝ} (hg : MeasurableEmbedding g) (μ : Measure ℝ) (ν : ProbabilityMeasure S)
    {Z : ℝ → ℝ} (hZ : AEMeasurable Z μ) (hZlaw : μ.map Z = (ν.map g : Measure ℝ)) :
    μ.map (hg.invFun ∘ Z) = (ν : Measure S) := by
  rw [← AEMeasurable.map_map_of_aemeasurable hg.measurable_invFun.aemeasurable hZ, hZlaw]
  change ((ν : Measure S).map g).map hg.invFun = (ν : Measure S)
  rw [Measure.map_map hg.measurable_invFun hg.measurable,
    hg.leftInverse_invFun.id, Measure.map_id]

private theorem ae_tendsto_invFun_quantile {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [Nonempty S]
    (g : S → ℝ) (hg : MeasurableEmbedding g)
    (hreflect : ∀ (u : ℕ → S) (x : S),
      Tendsto (fun n => g (u n)) atTop (𝓝 (g x)) → Tendsto u atTop (𝓝 x))
    (P : ℕ → ProbabilityMeasure S) (Q : ProbabilityMeasure S) {D : Set ℝ} (hD : Dense D)
    (hcdf : ∀ x ∈ D, Tendsto (fun n => cdf ((P n).map g : Measure ℝ) x) atTop
      (𝓝 (cdf (Q.map g : Measure ℝ) x))) :
    ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun n => hg.invFun (((P n).map g : Measure ℝ).quantile u)) atTop
        (𝓝 (hg.invFun ((Q.map g : Measure ℝ).quantile u))) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hrange (ν : ProbabilityMeasure S) {Z : ℝ → ℝ} (hZ : AEMeasurable Z μ)
      (hZlaw : μ.map Z = (ν.map g : Measure ℝ)) : ∀ᵐ u ∂μ, Z u ∈ Set.range g := by
    apply ae_of_ae_map hZ
    rw [hZlaw]
    exact ae_map_mem_range hg.measurableSet_range hg.measurable.aemeasurable
  have hq : ∀ᵐ u ∂μ, Tendsto (fun n => ((P n).map g : Measure ℝ).quantile u) atTop
      (𝓝 ((Q.map g : Measure ℝ).quantile u)) :=
    ae_tendsto_quantile (fun n => ((P n).map g : Measure ℝ)) (Q.map g : Measure ℝ) hD hcdf
  have hUr : ∀ᵐ u ∂μ, ∀ n, ((P n).map g : Measure ℝ).quantile u ∈ Set.range g :=
    ae_all_iff.mpr fun n => hrange (P n) (Measure.measurable_quantile _).aemeasurable
      (Measure.map_quantile_volume_Ioo _)
  have hVr : ∀ᵐ u ∂μ, (Q.map g : Measure ℝ).quantile u ∈ Set.range g :=
    hrange Q (Measure.measurable_quantile _).aemeasurable (Measure.map_quantile_volume_Ioo _)
  filter_upwards [hq, hUr, hVr] with u hu hUu hVu
  have hXeq (n : ℕ) : g (hg.invFun (((P n).map g : Measure ℝ).quantile u)) =
      ((P n).map g : Measure ℝ).quantile u := by
    obtain ⟨x, hx⟩ := hUu n
    rw [← hx, hg.leftInverse_invFun x]
  have hYeq : g (hg.invFun ((Q.map g : Measure ℝ).quantile u)) =
      (Q.map g : Measure ℝ).quantile u := by
    obtain ⟨x, hx⟩ := hVu
    rw [← hx, hg.leftInverse_invFun x]
  apply hreflect
  simpa only [hXeq, hYeq] using hu

/-- **Joint-law Skorokhod coupling.** -/
theorem exists_jointLaw_tendsto_ae_of_tendsto
    {S : Type*} [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S]
    [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] [StandardBorelSpace S]
    {P : ℕ → ProbabilityMeasure S} {Q : ProbabilityMeasure S} (h : Tendsto P atTop (𝓝 Q)) :
    ∃ γ : ProbabilityMeasure (S × (ℕ → S)),
      (γ : Measure (S × (ℕ → S))).map Prod.fst = (Q : Measure S) ∧
      (∀ n, (γ : Measure (S × (ℕ → S))).map (fun p ↦ p.2 n) = (P n : Measure S)) ∧
      ∀ᵐ p ∂(γ : Measure (S × (ℕ → S))), Tendsto p.2 atTop (𝓝 p.1) := by
  let := TopologicalSpace.metrizableSpaceMetric S
  let : Nonempty S := Q.nonempty
  obtain ⟨g, hg, hcont, hreflect⟩ := exists_ae_continuous_real_encoding (Q : Measure S)
  have hlim : Tendsto (fun n => (P n).map g) atTop (𝓝 (Q.map g)) :=
    tendsto_map_of_ae_continuousAt h (fun _ => hg.measurable.aemeasurable) hcont
  obtain ⟨D, hD, hcdf⟩ := exists_dense_cdf_tendsto hlim
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let U : ℕ → ℝ → ℝ := fun n => ((P n).map g : Measure ℝ).quantile
  let V : ℝ → ℝ := (Q.map g : Measure ℝ).quantile
  let Φ : ℝ → S × (ℕ → S) := fun u => (hg.invFun (V u), fun n => hg.invFun (U n u))
  have hΦ : Measurable Φ := by
    apply Measurable.prodMk (hg.measurable_invFun.comp (Measure.measurable_quantile _))
    apply Measurable.of_eval
    intro n
    exact hg.measurable_invFun.comp (Measure.measurable_quantile _)
  let γ : ProbabilityMeasure (S × (ℕ → S)) :=
    ⟨μ.map Φ, (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance⟩
  have hUlaw (n : ℕ) : μ.map (U n) = (P n).map g := by
    exact Measure.map_quantile_volume_Ioo ((P n).map g : Measure ℝ)
  have hVlaw : μ.map V = (Q.map g : Measure ℝ) :=
    Measure.map_quantile_volume_Ioo (Q.map g : Measure ℝ)
  have hconv : ∀ᵐ u ∂μ, Tendsto (fun n => hg.invFun (U n u)) atTop
      (𝓝 (hg.invFun (V u))) := by
    simpa only [U, V, μ] using ae_tendsto_invFun_quantile g hg hreflect P Q hD hcdf
  refine ⟨γ, ?_, ?_, ?_⟩
  · change (μ.map Φ).map Prod.fst = (Q : Measure S)
    rw [Measure.map_map measurable_fst hΦ]
    exact map_invFun_of_map_eq hg μ Q (Measure.measurable_quantile _).aemeasurable hVlaw
  · intro n
    change (μ.map Φ).map (fun p => p.2 n) = (P n : Measure S)
    have hn : Measurable (fun p : S × (ℕ → S) => p.2 n) :=
      (measurable_pi_apply n).comp measurable_snd
    rw [Measure.map_map hn hΦ]
    exact map_invFun_of_map_eq hg μ (P n) (Measure.measurable_quantile _).aemeasurable (hUlaw n)
  · have hmeas : MeasurableSet {p : S × (ℕ → S) | Tendsto p.2 atTop (𝓝 p.1)} :=
      measurableSet_tendsto_fun
        (fun n => (measurable_pi_apply n).comp measurable_snd) measurable_fst
    change ∀ᵐ p ∂(μ.map Φ), Tendsto p.2 atTop (𝓝 p.1)
    exact (ae_map_iff hΦ.aemeasurable hmeas).mpr hconv

end MeasureTheory.ProbabilityMeasure
