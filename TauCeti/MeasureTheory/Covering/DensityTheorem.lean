/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Lebesgue points along concentric balls

Mathlib's `IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub` states the Lebesgue
differentiation theorem for a uniformly locally doubling measure along arbitrary families of
closed balls shrinking to a point. This file records its most common special case: almost every
point `x` is a Lebesgue point of a locally integrable function `f` in the sense that the mean
oscillation `⨍_{closedBall x r} ‖f - f x‖` tends to zero as `r → 0⁺` (also in `ℝ≥0∞` form), and
the analogous statement for the averages of an `ℝ≥0∞`-valued function whose integral is finite
near every point, over closed balls and over open balls.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal Topology

namespace IsUnifLocDoublingMeasure

variable {α E : Type*} [PseudoMetricSpace α] [MeasurableSpace α] (μ : Measure α)
  [IsUnifLocDoublingMeasure μ] [SecondCountableTopology α] [BorelSpace α]
  [IsLocallyFiniteMeasure μ] [NormedAddCommGroup E]

/-- For `0 ≤ K`, the closed balls `closedBall x r` centred at `x` tend to `x` along the Vitali
family `vitaliFamily μ K` as `r → 0⁺`. -/
theorem tendsto_closedBall_self_filterAt {K : ℝ} (hK : 0 ≤ K) (x : α) :
    Tendsto (closedBall x) (𝓝[>] 0) ((vitaliFamily μ K).filterAt x) :=
  tendsto_closedBall_filterAt μ (fun _ => x) id tendsto_id
    (eventually_mem_nhdsWithin.mono fun _ hr => mem_closedBall_self (mul_nonneg hK (le_of_lt hr)))

/-- **Lebesgue differentiation theorem along concentric closed balls.** For a uniformly locally
doubling measure, almost every point `x` is a Lebesgue point of a locally integrable function `f`:
the mean oscillation `⨍_{closedBall x r} ‖f - f x‖` tends to zero as `r → 0⁺`. -/
theorem ae_tendsto_average_closedBall_norm_sub {f : α → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍ y in closedBall x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [(vitaliFamily μ 1).ae_tendsto_average_norm_sub hf] with x hx
  exact hx.comp (tendsto_closedBall_self_filterAt μ zero_le_one x)

/-- **Lebesgue differentiation theorem along concentric closed balls, for `ℝ≥0∞`-valued
functions.** For a uniformly locally doubling measure and an a.e. measurable `f` whose integral
is finite near every point (that is, `μ.withDensity f` is locally finite), the averages
`⨍_{closedBall x r} f` tend to `f x` as `r → 0⁺` for almost every `x`. -/
theorem ae_tendsto_setLAverage_closedBall {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    [IsLocallyFiniteMeasure (μ.withDensity f)] :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍⁻ y in closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [(vitaliFamily μ 1).ae_tendsto_rnDeriv (μ.withDensity f),
    Measure.rnDeriv_withDensity₀ μ hf] with x hx h'x
  rw [← h'x]
  refine (hx.comp (tendsto_closedBall_self_filterAt μ zero_le_one x)).congr fun r => ?_
  rw [Function.comp_apply, setLAverage_eq, withDensity_apply _ measurableSet_closedBall]

/-- **Lebesgue differentiation theorem along concentric closed balls, in `ℝ≥0∞` form.** For a
uniformly locally doubling measure and a locally integrable `f`, for almost every `x` the ratio
`(∫_{closedBall x r} ‖f - f x‖) / μ (closedBall x r)` tends to zero as `r → 0⁺`. -/
theorem ae_tendsto_lintegral_closedBall_eNorm_sub_div {f : α → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => (∫⁻ y in closedBall x r, ‖f y - f x‖ₑ ∂μ) / μ (closedBall x r))
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [(vitaliFamily μ 1).ae_tendsto_lintegral_eNorm_sub_div hf] with x hx
  exact hx.comp (tendsto_closedBall_self_filterAt μ zero_le_one x)

/-- **Lebesgue differentiation theorem along concentric open balls, for `ℝ≥0∞`-valued
functions.** For a uniformly locally doubling measure and an a.e. measurable `f` whose integral
is finite near every point (that is, `μ.withDensity f` is locally finite), the averages
`⨍_{ball x r} f` tend to `f x` as `r → 0⁺` for almost every `x`. Each open ball `ball x r` is the
increasing union of the closed balls of smaller radius, so its average is a limit of averages
over closed balls, and this follows from `ae_tendsto_setLAverage_closedBall`. -/
theorem ae_tendsto_setLAverage_ball {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    [IsLocallyFiniteMeasure (μ.withDensity f)] :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍⁻ y in ball x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [ae_tendsto_setLAverage_closedBall μ hf] with x hx
  -- The integral of `f` is finite on some ball `ball x ε`.
  obtain ⟨ε, hε, hεfin⟩ : ∃ ε > 0, μ.withDensity f (ball x ε) ≠ ∞ := by
    obtain ⟨s, hs, hsfin⟩ := (μ.withDensity f).finiteAt_nhds x
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
    exact ⟨ε, hε, ((measure_mono hεs).trans_lt hsfin).ne⟩
  -- It suffices that the averages over `ball x r` eventually lie in each closed neighbourhood `V`
  -- of `f x`; those over `closedBall x s` lie in `V` for all `s ∈ (0, δ)`.
  rw [(closed_nhds_basis (f x)).tendsto_right_iff]
  rintro V ⟨hV, hVc⟩
  obtain ⟨δ, hδ, hδV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hx hV)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hε)] with r hr
  rw [id_eq]
  obtain ⟨u, hu_mono, hu_mem, hu_lim⟩ := exists_seq_strictMono_tendsto' hr.1
  have huV (n : ℕ) : ⨍⁻ y in closedBall x (u n), f y ∂μ ∈ V :=
    hδV ⟨(hu_mem n).1, (hu_mem n).2.trans (hr.2.trans_le (min_le_left _ _))⟩
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · -- On a null ball all the averages vanish.
    have hz (s : Set α) (hs : s ⊆ ball x r) : ⨍⁻ y in s, f y ∂μ = 0 := by
      rw [setLAverage_eq, setLIntegral_measure_zero _ _ (measure_mono_null hs h0),
        ENNReal.zero_div]
    simpa only [hz _ Subset.rfl, hz _ (closedBall_subset_ball (hu_mem 0).2)] using huV 0
  -- `ball x r` is the increasing union of the closed balls `closedBall x (u n)`.
  have hU : ⋃ n, closedBall x (u n) = ball x r := by
    refine (iUnion_subset fun n => closedBall_subset_ball (hu_mem n).2).antisymm fun y hy => ?_
    obtain ⟨n, hn⟩ := (hu_lim.eventually (le_mem_nhds (mem_ball.1 hy))).exists
    exact mem_iUnion.2 ⟨n, mem_closedBall.2 hn⟩
  have hmono : Monotone fun n => closedBall x (u n) :=
    fun _ _ hmn => closedBall_subset_closedBall (hu_mono.monotone hmn)
  have hnum := tendsto_measure_iUnion_atTop (μ := μ.withDensity f) hmono
  have hden := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at hnum hden
  have hfin : μ.withDensity f (ball x r) ≠ ∞ := ne_top_of_le_ne_top hεfin
    (measure_mono (ball_subset_ball (hr.2.le.trans (min_le_right _ _))))
  refine hVc.mem_of_tendsto (b := atTop) ?_ (.of_forall huV)
  simp only [setLAverage_eq, ← withDensity_apply f measurableSet_closedBall,
    ← withDensity_apply f measurableSet_ball]
  exact ENNReal.Tendsto.div hnum (Or.inr h0) hden (Or.inr hfin)

end IsUnifLocDoublingMeasure
