/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Order.Bounds.Countable
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.Martingale.Quasimartingale
import TauCeti.Topology.UniformSpace.UniformConvergence.Complete

/-!
# One-sided limits of the paths of a Banach-valued martingale

Let `X` be a martingale with values in a Banach space `E`, and let `T` be a countable set of times.
Almost surely, the path of `X` along `T` has a limit from the right and a limit from the left at all
times simultaneously. The space `E` is arbitrary: it need not be separable, nor have the
Radon–Nikodym property. This is not in contradiction with the failure of martingale convergence in
spaces without that property: the limits are taken at times `t` of the time set, and so concern the
martingale before some fixed time, where it is closed by an integrable random variable.

For real martingales these limits come from Doob's upcrossing inequality, which has no analogue in
a Banach space. They are transferred to `E` as follows. For a simple function `ξ`, the martingale
`E[ξ | ℱ_s]` is a finite sum of real martingales `E[1_A | ℱ_s]` multiplied by vectors of `E`, so its
paths have limits. In general, up to a time `d`, Doob's maximal inequality bounds the probability
that the paths of `X` and `E[ξ | ℱ_s]` are ever at distance at least `ε` by `E‖X_d - ξ‖ / ε`, which
is as small as wanted for a well chosen `ξ`. So almost every path of `X` up to `d` is a uniform
limit of paths which have limits, and it has limits since `E` is complete.

The argument does not depend on which filters the limits are taken along, provided that they are
bounded above: `MeasureTheory.Martingale.ae_forall_exists_tendsto_of_real` transfers from real
martingales to Banach-valued ones the almost sure existence of limits along all filters of any
family of filters which contain a set `T ∩ Iic d`.

## Main statements

* `MeasureTheory.Martingale.ae_forall_exists_tendsto_of_real`: limits along a family of filters,
  from real to Banach-valued martingales.
* `MeasureTheory.Martingale.ae_forall_exists_tendsto_nhdsGT`,
  `MeasureTheory.Martingale.ae_forall_exists_tendsto_nhdsLT`: right and left limits at all times
  along a countable set of times.

## References

* C. Dellacherie, P.-A. Meyer, *Probabilities and potential B*, North-Holland, 1982, Chapter VI,
  for real martingales.
* G. Pisier, *Martingales in Banach spaces*, Cambridge University Press, 2016, Chapter 1, for the
  approximation of a Banach-valued martingale by martingales closed by simple functions.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Martingale

variable {ι κ Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : Set ι}

/-- If the paths of all real martingales have limits along the filters `l k`, then so do the paths
of the martingales closed by a simple function with values in a Banach space. -/
private theorem ae_forall_exists_tendsto_condExp_simpleFunc [Preorder ι] {ℱ : Filtration ι mΩ}
    (hT : T.Countable) {l : κ → Filter ι} (hl : ∀ k, T ∈ l k)
    (hreal : ∀ Y : ι → Ω → ℝ, Martingale Y ℱ μ →
      ∀ᵐ ω ∂μ, ∀ k, ∃ y, Tendsto (Y · ω) (l k) (𝓝 y)) (ξ : SimpleFunc Ω E) :
    ∀ᵐ ω ∂μ, ∀ k, ∃ y, Tendsto (fun s ↦ μ[ξ | ℱ s] ω) (l k) (𝓝 y) := by
  induction ξ using SimpleFunc.induction with
  | const c hA =>
    rename_i A
    have hind : Integrable (A.indicator fun _ ↦ (1 : ℝ)) μ := (integrable_const 1).indicator hA
    -- a multiple of the real martingale closed by the indicator of `A`
    have hsmul : ∀ᵐ ω ∂μ, ∀ s ∈ T,
        μ[A.indicator fun _ ↦ (1 : ℝ) | ℱ s] ω • c =
          μ[A.indicator (Function.const Ω c) | ℱ s] ω := by
      refine (ae_ball_iff hT).2 fun s _ ↦ ?_
      have h := (ContinuousLinearMap.toSpanSingleton ℝ c).comp_condExp_comm hind (m := ℱ s)
      have hc : ContinuousLinearMap.toSpanSingleton ℝ c ∘ A.indicator (fun _ ↦ (1 : ℝ)) =
          A.indicator (Function.const Ω c) := by
        ext ω
        by_cases hω : ω ∈ A <;> simp [hω]
      rw [hc] at h
      filter_upwards [h] with ω hω
      simpa using hω
    filter_upwards [hreal _ (martingale_condExp (A.indicator fun _ ↦ (1 : ℝ)) ℱ μ), hsmul]
      with ω hω hs k
    obtain ⟨y, hy⟩ := hω k
    refine ⟨y • c, (hy.smul_const c).congr' ?_⟩
    filter_upwards [hl k] with s hsT
    simpa using hs s hsT
  | add _ hf hg =>
    rename_i f g _
    have hadd : ∀ᵐ ω ∂μ, ∀ s ∈ T, μ[⇑(f + g) | ℱ s] ω = μ[f | ℱ s] ω + μ[g | ℱ s] ω :=
      (ae_ball_iff hT).2 fun s _ ↦
        condExp_add (SimpleFunc.integrable_of_isFiniteMeasure f)
          (SimpleFunc.integrable_of_isFiniteMeasure g) (ℱ s)
    filter_upwards [hf, hg, hadd] with ω hfω hgω hs k
    obtain ⟨y, hy⟩ := hfω k
    obtain ⟨z, hz⟩ := hgω k
    refine ⟨y + z, (hy.add hz).congr' ?_⟩
    filter_upwards [hl k] with s hsT using (hs s hsT).symm

variable [LinearOrder ι] {ℱ : Filtration ι mΩ} {X : ι → Ω → E}

/-- The probability that `X` and the martingale closed by `ξ` are ever at distance at least `ε`
along a countable set of times up to `d` is at most `E‖X_d - ξ‖ / ε`. -/
private theorem mul_measure_exists_mem_le_norm_sub_condExp_le (hX : Martingale X ℱ μ)
    (hT : T.Countable) (d : ι) {ξ : Ω → E} (hξ : Integrable ξ μ) (ε : ℝ≥0) :
    ε * μ {ω | ∃ s ∈ T ∩ Iic d, ε ≤ ‖X s ω - μ[ξ | ℱ s] ω‖} ≤ eLpNorm (X d - ξ) 1 μ := by
  have hM : Martingale (X - fun s ↦ μ[ξ | ℱ s]) ℱ μ := hX.sub (martingale_condExp ξ ℱ μ)
  have hint : Integrable (X d - μ[ξ | ℱ d]) μ := (hX.integrable d).sub integrable_condExp
  have hd : X d - μ[ξ | ℱ d] =ᵐ[μ] μ[X d - ξ | ℱ d] :=
    ((hX.condExp_ae_eq le_rfl).symm.sub .rfl).trans (condExp_sub (hX.integrable d) hξ (ℱ d)).symm
  calc ε * μ {ω | ∃ s ∈ T ∩ Iic d, ε ≤ ‖X s ω - μ[ξ | ℱ s] ω‖}
      ≤ ENNReal.ofReal (∫ ω, ‖X d ω - μ[ξ | ℱ d] ω‖ ∂μ) :=
        (hM.submartingale_norm.mul_measure_exists_mem_le_le_setIntegral_of_countable
          (fun _ _ ↦ norm_nonneg _) ε (hT.mono inter_subset_left) fun _ hs ↦ hs.2).trans
          (ENNReal.ofReal_le_ofReal (setIntegral_le_integral hint.norm
            (.of_forall fun _ ↦ norm_nonneg _)))
    _ = eLpNorm (X d - μ[ξ | ℱ d]) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
        exact ofReal_integral_norm_eq_lintegral_eNorm hint
    _ ≤ eLpNorm (X d - ξ) 1 μ :=
        (eLpNorm_congr_ae hd).trans_le (eLpNorm_condExp_le_eLpNorm _ le_rfl)

/-- Up to a time `d`, almost every path of `X` is within `ε` of a function which has a limit along
every filter `l k`. -/
private theorem ae_exists_forall_norm_sub_lt (hX : Martingale X ℱ μ) (hT : T.Countable)
    {l : κ → Filter ι} (hl : ∀ k, T ∈ l k)
    (hreal : ∀ Y : ι → Ω → ℝ, Martingale Y ℱ μ →
      ∀ᵐ ω ∂μ, ∀ k, ∃ y, Tendsto (Y · ω) (l k) (𝓝 y)) (d : ι) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ g : ι → E, (∀ k, ∃ y, Tendsto g (l k) (𝓝 y)) ∧
      ∀ s ∈ T ∩ Iic d, ‖X s ω - g s‖ < ε := by
  rw [ae_iff]
  set B := {ω | ¬ ∃ g : ι → E, (∀ k, ∃ y, Tendsto g (l k) (𝓝 y)) ∧
    ∀ s ∈ T ∩ Iic d, ‖X s ω - g s‖ < ε}
  suffices h : ε * μ B = 0 from
    (mul_eq_zero.1 h).resolve_left (ENNReal.coe_ne_zero.2 hε.ne')
  refine nonpos_iff_eq_zero.1 (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  obtain ⟨ξ, hξ, -⟩ := (memLp_one_iff_integrable.2
    (hX.integrable d)).exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top hδ.ne'
  have hsub : B ≤ᵐ[μ] {ω | ∃ s ∈ T ∩ Iic d, ε ≤ ‖X s ω - μ[ξ | ℱ s] ω‖} := by
    filter_upwards [ae_forall_exists_tendsto_condExp_simpleFunc hT hl hreal ξ] with ω hω hB
    by_contra h
    refine hB ⟨fun s ↦ μ[ξ | ℱ s] ω, hω, fun s hs ↦ ?_⟩
    exact not_le.1 fun hle ↦ h ⟨s, hs, hle⟩
  calc ε * μ B ≤ ε * μ {ω | ∃ s ∈ T ∩ Iic d, ε ≤ ‖X s ω - μ[ξ | ℱ s] ω‖} := by
        gcongr ε * ?_
        exact measure_mono_ae hsub
    _ ≤ eLpNorm (X d - ⇑ξ) 1 μ :=
        hX.mul_measure_exists_mem_le_norm_sub_condExp_le hT d
          (SimpleFunc.integrable_of_isFiniteMeasure ξ) ε
    _ ≤ 0 + δ := by simpa using hξ.le

/-- **Path limits transfer from real martingales to Banach-valued ones.** Let `T` be a countable set
of times and `l k` a family of filters on the time set, each of which contains `T ∩ Iic d` for some
time `d`. If almost every path of every real martingale has a limit along all filters `l k`, then so
does almost every path of every martingale with values in a Banach space. The family may be
uncountable. -/
theorem ae_forall_exists_tendsto_of_real (hX : Martingale X ℱ μ) (hT : T.Countable)
    {l : κ → Filter ι} (hl : ∀ k, ∃ d, T ∩ Iic d ∈ l k)
    (hreal : ∀ Y : ι → Ω → ℝ, Martingale Y ℱ μ →
      ∀ᵐ ω ∂μ, ∀ k, ∃ y, Tendsto (Y · ω) (l k) (𝓝 y)) :
    ∀ᵐ ω ∂μ, ∀ k, ∃ y, Tendsto (X · ω) (l k) (𝓝 y) := by
  obtain ⟨D, hD, hTD⟩ := hT.exists_countable_forall_inter_Iic_subset_Iic
  have hlT (k : κ) : T ∈ l k := (hl k).elim fun _ hd ↦ mem_of_superset hd inter_subset_left
  have happrox : ∀ᵐ ω ∂μ, ∀ d ∈ D, ∀ n : ℕ, ∃ g : ι → E,
      (∀ k, ∃ y, Tendsto g (l k) (𝓝 y)) ∧
        ∀ s ∈ T ∩ Iic d, ‖X s ω - g s‖ < ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) :=
    (ae_ball_iff hD).2 fun d _ ↦ ae_all_iff.2 fun n ↦
      hX.ae_exists_forall_norm_sub_lt hT hlT hreal d (by positivity)
  filter_upwards [happrox] with ω hω k
  obtain ⟨d', hd'⟩ := hl k
  obtain ⟨d, hdD, hd⟩ := hTD d'
  choose g hg hXg using hω d hdD
  have hunif : TendstoUniformlyOnFilter g (X · ω) atTop (l k) := by
    refine Metric.tendstoUniformlyOnFilter_iff.2 fun ε hε ↦ ?_
    have hn : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε
    filter_upwards [hn.prod_mk hd'] with p hp
    rw [dist_eq_norm]
    exact (hXg p.1 p.2 ⟨hp.2.1, hd hp.2⟩).trans (by simpa using hp.1)
  exact hunif.exists_tendsto (.of_forall fun n ↦ hg n k)

variable [TopologicalSpace ι] [OrderClosedTopology ι]

/-- **Right limits of Banach-valued martingales.** Along any countable set of times, almost every
path of a martingale with values in a Banach space has a limit from the right at all times
simultaneously. -/
theorem ae_forall_exists_tendsto_nhdsGT (hX : Martingale X ℱ μ) (hT : T.Countable) :
    ∀ᵐ ω ∂μ, ∀ t, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 y) := by
  refine hX.ae_forall_exists_tendsto_of_real hT (fun t ↦ ?_)
    fun Y hY ↦ hY.submartingale.ae_forall_exists_tendsto_nhdsGT hT
  obtain h | ⟨d, -, htd⟩ := (T ∩ Ioi t).eq_empty_or_nonempty
  · exact ⟨t, by simp [h]⟩
  · refine ⟨d, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htd)]
      with s hs hsd using ⟨hs.1, hsd.le⟩

/-- **Left limits of Banach-valued martingales.** Along any countable set of times, almost every
path of a martingale with values in a Banach space has a limit from the left at all times
simultaneously. -/
theorem ae_forall_exists_tendsto_nhdsLT (hX : Martingale X ℱ μ) (hT : T.Countable) :
    ∀ᵐ ω ∂μ, ∀ t, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Iio t] t) (𝓝 y) :=
  hX.ae_forall_exists_tendsto_of_real hT
    (fun t ↦ ⟨t, mem_of_superset self_mem_nhdsWithin fun _ hs ↦ ⟨hs.1, hs.2.le⟩⟩)
    fun _ hY ↦ hY.submartingale.ae_forall_exists_tendsto_nhdsLT hT

end MeasureTheory.Martingale
