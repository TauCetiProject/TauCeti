/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Compact pieces and exhaustions in `Lᵖ`

Weak formulations of partial differential equations pair a function of `Lᵖ` with a bounded,
compactly supported test function, and a priori estimates on the whole space are obtained by
cutting a function off to larger and larger balls. This file collects the measure-theoretic steps
these arguments share, for `1 ≤ p < ∞` where needed.

* A measurable function vanishing off a compact set `K` and bounded on `K` by a multiple of `‖g‖`
  for some `g ∈ Lᵖ`, `1 ≤ p`, is integrable
  (`MeasureTheory.MemLp.integrable_of_norm_le_mul_of_isCompact`).
* If `F k` differs from `F₀` only on a compact set, and there by at most `M ‖g k‖` with
  `g k → 0` in `Lᵖ` along a filter, then `∫ F k → ∫ F₀`
  (`TauCeti.tendsto_integral_of_norm_sub_le_of_isCompact`). This passes an integral identity
  against a test function to an `Lᵖ` limit.
* If functions `Φ k` converge to `g` almost everywhere along a countably generated filter and
  frequently `‖Φ k‖_{Lᵖ} ≤ C`, then `‖g‖_{Lᵖ} ≤ C`, by Fatou's lemma. No measurability is assumed
  (`TauCeti.eLpNorm_le_of_ae_tendsto_of_frequently_le`).
* If functions `Φ k` converge to `g` almost everywhere along a countably generated filter and
  `‖Φ k‖_{Lᵖ} ≤ Y + ε k` with `ε k → 0`, then `‖g‖_{Lᵖ} ≤ Y`, by Fatou's lemma
  (`TauCeti.eLpNorm_le_of_ae_tendsto_of_eLpNorm_le_add`). This turns estimates for the cutoffs
  of a function into an estimate for the function.
* For `g ∈ Lᵖ`, `p < ∞`, the restrictions of `g` to the closed balls `B(x₀, k)` converge to `g`
  in `Lᵖ` (`TauCeti.tendsto_eLpNorm_indicator_closedBall_sub`).
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory.MemLp

variable {X F G : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [T2Space X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup F]
  [NormedAddCommGroup G] {p : ℝ≥0∞}

/-- A measurable function vanishing off a compact set `K` and bounded on `K` by a multiple of
`‖g‖` for some `g ∈ Lᵖ`, `1 ≤ p`, is integrable. -/
theorem integrable_of_norm_le_mul_of_isCompact {g : X → F} (hg : MemLp g p μ) (hp : 1 ≤ p)
    {K : Set X} (hK : IsCompact K) {h : X → G} (hh : AEStronglyMeasurable h μ) {M : ℝ}
    (hb : ∀ x ∈ K, ‖h x‖ ≤ M * ‖g x‖) (h0 : ∀ x ∉ K, h x = 0) : Integrable h μ := by
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hgK : IntegrableOn (fun y => ‖g y‖) K μ := ((hg.restrict K).integrable hp).norm
  refine ((hgK.integrable_indicator hK.measurableSet).const_mul M).mono' hh
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact hb x hx
  · rw [indicator_of_notMem hx, h0 x hx, norm_zero, mul_zero]

end MeasureTheory.MemLp

namespace TauCeti

open MeasureTheory

section Compact

variable {ι X V G : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [T2Space X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup V]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Passing an integral to an `Lᵖ` limit on a compact set.** If `F k` differs from `F₀` only on a
compact set `K`, and there by at most `M ‖g k‖`, and `g k → 0` in `Lᵖ` along a filter `l`,
`1 ≤ p`, then `∫ F k → ∫ F₀` along `l`. -/
theorem tendsto_integral_of_norm_sub_le_of_isCompact {l : Filter ι} {F : ι → X → G}
    {F₀ : X → G} (hF : ∀ k, Integrable (F k) μ) (hF₀ : AEStronglyMeasurable F₀ μ)
    {g : ι → X → V} (hg : ∀ k, AEStronglyMeasurable (g k) μ) {K : Set X} (hK : IsCompact K)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ k, ∀ x ∈ K, ‖F k x - F₀ x‖ ≤ M * ‖g k x‖)
    (h0 : ∀ k, ∀ x ∉ K, F k x = F₀ x)
    (hlim : Tendsto (fun k => eLpNorm (g k) p μ) l (𝓝 0)) :
    Tendsto (fun k => ∫ x, F k x ∂μ) l (𝓝 (∫ x, F₀ x ∂μ)) := by
  refine tendsto_integral_of_L1 F₀ hF₀ (Eventually.of_forall hF) ?_
  have hp1 : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p ⊤ with rfl | hp
    · simp
    · have h1p : (1 : ℝ) ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp (Fact.out (p := 1 ≤ p))
      exact sub_nonneg.2 ((div_le_one (by linarith)).2 h1p)
  have hT : Tendsto (fun k => ENNReal.ofReal M *
      (eLpNorm (g k) p μ * μ K ^ (1 - 1 / p.toReal))) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hlim
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg hp1 hK.measure_lt_top.ne)))
      (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => zero_le)
    fun k => ?_
  calc ∫⁻ x, ‖F k x - F₀ x‖ₑ ∂μ = ∫⁻ x in K, ‖F k x - F₀ x‖ₑ ∂μ :=
        (setLIntegral_eq_of_support_subset fun x hx => by_contra fun hxK =>
          hx (by simp [h0 k x hxK])).symm
    _ ≤ ∫⁻ x in K, ENNReal.ofReal M * ‖g k x‖ₑ ∂μ := setLIntegral_mono' hK.measurableSet
          fun x hx => by
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hM]
            exact ENNReal.ofReal_le_ofReal (hb k x hx)
    _ = ENNReal.ofReal M * eLpNorm (g k) 1 (μ.restrict K) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eLpNorm_one_eq_lintegral_eNorm]
          exact (hg k).restrict
    _ ≤ ENNReal.ofReal M * (eLpNorm (g k) p (μ.restrict K) *
          (μ.restrict K) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)) := by
          gcongr
          exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ Fact.out (hg k).restrict
    _ ≤ _ := by
          rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one]
          gcongr
          exact Measure.restrict_le_self

end Compact

section Exhaustion

variable {ι α F : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

/-- **Fatou's lemma for `Lᵖ` seminorms, without measurability.** If functions `Φ k` converge to `g`
almost everywhere along a countably generated filter and `‖Φ k‖_{Lᵖ} ≤ C` frequently, then
`‖g‖_{Lᵖ} ≤ C`. For `C < ∞` the bound makes `Φ k` almost everywhere strongly measurable whenever it
holds, so measurability is not assumed, unlike in `MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto`. -/
theorem eLpNorm_le_of_ae_tendsto_of_frequently_le [SeminormedAddGroup F]
    {u : Filter ι} [IsCountablyGenerated u] {g : α → F} {Φ : ι → α → F}
    (hΦ : ∀ᵐ x ∂μ, Tendsto (fun k => Φ k x) u (𝓝 (g x))) {C : ℝ≥0∞}
    (hb : ∃ᶠ k in u, eLpNorm (Φ k) p μ ≤ C) : eLpNorm g p μ ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  -- Along a sequence on which the bound always holds, every approximant is measurable.
  obtain ⟨v, hv, hvb⟩ := exists_seq_forall_of_frequently hb
  have hm k : AEStronglyMeasurable (Φ (v k)) μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top hC (hvb k))
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun k => Φ (v k) x) atTop (𝓝 (g x)) :=
    hΦ.mono fun x hx => hx.comp hv
  exact Lp.eLpNorm_le_of_ae_tendsto (.of_forall hvb) hm
    (aestronglyMeasurable_of_tendsto_ae atTop hm hlim) hlim

/-- **An `Lᵖ` bound through approximants.** If functions `Φ k` converge to `g` almost everywhere
along a countably generated filter `u ≠ ⊥` and eventually `‖Φ k‖_{Lᵖ} ≤ Y + ε k` with `ε k → 0`,
then `‖g‖_{Lᵖ} ≤ Y`, by Fatou's lemma. No measurability is assumed: for `Y < ∞` the bound makes
`Φ k` almost everywhere strongly measurable for eventually every `k`, hence also its limit `g`. -/
theorem eLpNorm_le_of_ae_tendsto_of_eLpNorm_le_add [SeminormedAddGroup F]
    {u : Filter ι} [NeBot u] [IsCountablyGenerated u] {g : α → F} {Φ : ι → α → F}
    (hΦ : ∀ᵐ x ∂μ, Tendsto (fun k => Φ k x) u (𝓝 (g x)))
    {Y : ℝ≥0∞} {ε : ι → ℝ≥0∞} (hε : Tendsto ε u (𝓝 0))
    (hb : ∀ᶠ k in u, eLpNorm (Φ k) p μ ≤ Y + ε k) :
    eLpNorm g p μ ≤ Y := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hbη : ∀ᶠ k in u, eLpNorm (Φ k) p μ ≤ Y + η := by
    filter_upwards [hb, hε.eventually (Iic_mem_nhds (ENNReal.coe_pos.2 hη))] with k hbk hk
    exact hbk.trans (add_le_add_right hk _)
  exact eLpNorm_le_of_ae_tendsto_of_frequently_le hΦ hbη.frequently

variable [NormedAddCommGroup F]

/-- **Cutting off to balls converges in `Lᵖ`.** For `g ∈ Lᵖ`, `p < ∞`, the restrictions of `g`
to the closed balls `B(x₀, k)` converge to `g` in `Lᵖ`. -/
theorem tendsto_eLpNorm_indicator_closedBall_sub [PseudoMetricSpace α] [OpensMeasurableSpace α]
    (hp : p ≠ ⊤) {g : α → F} (hg : MemLp g p μ) (x₀ : α) :
    Tendsto (fun k : ℕ => eLpNorm ((closedBall x₀ k).indicator g - g) p μ) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hp
    (Eventually.of_forall fun k => hg.aestronglyMeasurable.indicator measurableSet_closedBall) hg
    (Eventually.of_forall fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · by_cases hx : x ∈ closedBall x₀ k
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (dist x x₀)] with k hk
    rw [indicator_of_mem (mem_closedBall.2 hk)]

end Exhaustion

end TauCeti
