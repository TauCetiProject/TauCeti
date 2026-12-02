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

The open-ball statement is reduced to the closed-ball one by exhaustion: for any measure, the
integrals of a function over the closed balls `closedBall x s` tend to its integral over the open
ball `ball x r` as `s → r⁻` (`MeasureTheory.tendsto_setLIntegral_closedBall_nhdsLT`), and so do
the averages, provided the ball has finite measure or the function has finite integral over it
(`MeasureTheory.tendsto_setLAverage_closedBall_nhdsLT`).
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]

/-- The closed balls `closedBall x s` exhaust the open ball `ball x r` as `s → r⁻`, so the
integrals of `f` over them tend to its integral over `ball x r`. -/
theorem tendsto_setLIntegral_closedBall_nhdsLT (μ : Measure α) (f : α → ℝ≥0∞) (x : α) (r : ℝ) :
    Tendsto (fun s => ∫⁻ y in closedBall x s, f y ∂μ) (𝓝[<] r)
      (𝓝 (∫⁻ y in ball x r, f y ∂μ)) := by
  -- `ball x r` is the increasing union of the closed balls `closedBall x (u n)` with `u n ↑ r`.
  obtain ⟨u, hu_mono, hu_lt, hu_lim⟩ := exists_seq_strictMono_tendsto r
  have hU : ⋃ n, closedBall x (u n) = ball x r := by
    refine (iUnion_subset fun n => closedBall_subset_ball (hu_lt n)).antisymm fun y hy => ?_
    obtain ⟨n, hn⟩ := (hu_lim.eventually (le_mem_nhds (mem_ball.1 hy))).exists
    exact mem_iUnion.2 ⟨n, mem_closedBall.2 hn⟩
  have hmono : Monotone fun n => closedBall x (u n) :=
    fun _ _ hmn => closedBall_subset_closedBall (hu_mono.monotone hmn)
  have hlim := tendsto_atTop_iSup fun _ _ hmn => lintegral_mono_set (μ := μ) (f := f) (hmono hmn)
  rw [← setLIntegral_iUnion_of_directed f hmono.directed_le, hU] at hlim
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => eventually_nhdsWithin_of_forall
    fun s hs => (lintegral_mono_set (closedBall_subset_ball hs)).trans_lt hb⟩
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hb)).exists
  filter_upwards [Ioo_mem_nhdsLT (hu_lt n)] with s hs
  exact hn.trans_le (lintegral_mono_set (closedBall_subset_closedBall hs.1.le))

/-- If the open ball `ball x r` has finite measure or `f` has finite integral over it, the
averages of `f` over the closed balls `closedBall x s` tend to its average over `ball x r` as
`s → r⁻`. -/
theorem tendsto_setLAverage_closedBall_nhdsLT {μ : Measure α} {f : α → ℝ≥0∞} {x : α} {r : ℝ}
    (hfin : μ (ball x r) ≠ ∞ ∨ ∫⁻ y in ball x r, f y ∂μ ≠ ∞) :
    Tendsto (fun s => ⨍⁻ y in closedBall x s, f y ∂μ) (𝓝[<] r)
      (𝓝 (⨍⁻ y in ball x r, f y ∂μ)) := by
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · -- On a null ball all the averages vanish.
    have hz (s : Set α) (hs : s ⊆ ball x r) : ⨍⁻ y in s, f y ∂μ = 0 := by
      rw [setLAverage_eq, setLIntegral_measure_zero _ _ (measure_mono_null hs h0),
        ENNReal.zero_div]
    rw [hz _ Subset.rfl]
    exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs =>
      (hz _ (closedBall_subset_ball hs)).symm)
  have hden := tendsto_setLIntegral_closedBall_nhdsLT μ 1 x r
  simp only [Pi.one_apply, setLIntegral_one] at hden
  simp only [setLAverage_eq]
  exact ENNReal.Tendsto.div (tendsto_setLIntegral_closedBall_nhdsLT μ f x r) (Or.inr h0) hden
    hfin

end MeasureTheory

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
`⨍_{ball x r} f` tend to `f x` as `r → 0⁺` for almost every `x`. For small `r` the average over
`ball x r` is a limit of averages over closed balls of smaller radius
(`MeasureTheory.tendsto_setLAverage_closedBall_nhdsLT`), so this follows from
`ae_tendsto_setLAverage_closedBall`. -/
theorem ae_tendsto_setLAverage_ball {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    [IsLocallyFiniteMeasure (μ.withDensity f)] :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍⁻ y in ball x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [ae_tendsto_setLAverage_closedBall μ hf] with x hx
  -- The integral of `f` is finite on some ball `ball x ε`.
  obtain ⟨ε, hε, hεfin⟩ : ∃ ε > 0, ∫⁻ y in ball x ε, f y ∂μ ≠ ∞ := by
    obtain ⟨s, hs, hsfin⟩ := (μ.withDensity f).finiteAt_nhds x
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨ε, hε, ?_⟩
    rw [← withDensity_apply f measurableSet_ball]
    exact ((measure_mono hεs).trans_lt hsfin).ne
  -- It suffices that the averages over `ball x r` eventually lie in each closed neighbourhood `V`
  -- of `f x`. Those over `closedBall x s` lie in `V` for all `s ∈ (0, δ)`, and for `r < δ` they
  -- tend to the average over `ball x r` as `s → r⁻`.
  rw [(closed_nhds_basis (f x)).tendsto_right_iff]
  rintro V ⟨hV, hVc⟩
  obtain ⟨δ, hδ, hδV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hx hV)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hε)] with r hr
  refine hVc.mem_of_tendsto (tendsto_setLAverage_closedBall_nhdsLT (.inr (ne_top_of_le_ne_top
    hεfin (lintegral_mono_set (ball_subset_ball (hr.2.le.trans (min_le_right _ _))))))) ?_
  filter_upwards [Ioo_mem_nhdsLT hr.1] with s hs
  exact hδV ⟨hs.1, hs.2.trans (hr.2.trans_le (min_le_left _ _))⟩

end IsUnifLocDoublingMeasure
