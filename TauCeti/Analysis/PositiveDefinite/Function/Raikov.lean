/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.PositiveDefinite.PositiveType
public import TauCeti.MeasureTheory.Function.Lp.LeftTranslation
import TauCeti.Analysis.RCLike.Basic
import TauCeti.GroupTheory.PositiveDefinite.Integral
import TauCeti.MeasureTheory.Integral.Average.Indicator
import TauCeti.MeasureTheory.Integral.Average.Tendsto
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.Probability.ConditionalProbability

/-!
# Raikov's theorem

Let `G` be a locally compact group with a left Haar measure `μ` that is inner regular for compact
sets on sets of finite measure, as regular and inner regular Haar measures are. On the set `P₁(G)`
of continuous functions of positive type with `φ 1 = 1`, Raikov's theorem identifies two
topologies: uniform convergence on compact sets, which is the compact-open topology of `C(G, 𝕜)`,
and convergence of all the integrals `∫ f φ dμ` against `f ∈ L¹(G, μ)`, which is the weak-* topology
of `L^∞(G, μ)` when `μ` is σ-finite. Neither second countability of `G` nor σ-finiteness of `μ` is
assumed. The statement fails on the larger set `P≤1(G)`: on the circle the characters converge to
`0` against every integrable function, while their values at `1` stay equal to `1`.

## Main results

* `TauCeti.tendsto_iff_forall_tendsto_integral_mul_of_mem_positiveTypeOne`: **Raikov's theorem**.

## Implementation notes

Uniform convergence on compact sets implies convergence of the integrals for every uniformly bounded
family, by `TauCeti.MeasureTheory.tendsto_integral_smul_of_tendsto_of_norm_le`. For the converse, a
normalized function `χ` of positive type is compared with its smoothing `x ↦ ∫ χ (x * y) dν(y)`,
where `ν` is normalized Haar measure on a compact neighbourhood `V` of `1`. The integrated estimate
`Matrix.PosSemidef.norm_apply_sub_integral_apply_mul_sq_le` bounds their distance, uniformly on
`G`, by `√(2 (1 - re ∫ χ dν))`, and the average `∫ χ dν` is close to `1` for
the limit, by `ContinuousAt.tendsto_setAverage_shrinkingCompactNhds`, and hence eventually for the
members of a convergent family. The smoothings are the pairings of `χ` with the left translates of
the normalized indicator of `V`, so they converge uniformly on compact sets by
`MeasureTheory.Lp.tendstoUniformlyOn_integral_leftTranslation_smul`.

## References

* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, New Mathematical Monographs
  11, Cambridge University Press (2008), Proposition C.4.2 and Theorem C.5.6.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexOrder ENNReal

namespace TauCeti

variable {𝕜 G : Type*} [RCLike 𝕜] [MeasurableSpace G] {μ : Measure G} [Group G]

section LeftInvariant

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- Smoothing a normalized continuous function `χ` of positive type by pairing with the left
translates of the normalized indicator `f_V` of `V` moves it by at most
`√(2 (1 - re ∫ f_V χ))`, uniformly on `G`. -/
private theorem norm_sub_integral_leftTranslation_mul_sq_le [TopologicalSpace G]
    [OpensMeasurableSpace G] {V : Set G} (hV : MeasurableSet V) (hμV0 : μ V ≠ 0) (hμV : μ V ≠ ∞)
    {χ : G → 𝕜} (hχ : χ ∈ positiveTypeOne 𝕜 G) (x : G) :
    ‖χ x - ∫ z, Lp.leftTranslation μ 1 𝕜 x
        (indicatorConstLp 1 hV hμV ((μ.real V)⁻¹ : 𝕜)) z * χ z ∂μ‖ ^ 2 ≤
      2 * (1 - RCLike.re (∫ z, indicatorConstLp 1 hV hμV ((μ.real V)⁻¹ : 𝕜) z * χ z ∂μ)) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ V) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hμV0 hμV
  obtain ⟨hc, hp, h1⟩ := mem_positiveTypeOne.mp hχ
  have h := hp.norm_apply_sub_integral_apply_mul_sq_le hc.measurable
    (ProbabilityTheory.cond μ V) x
  rwa [h1, RCLike.one_re, mul_one,
    ← Lp.integral_leftTranslation_indicatorConstLp_inv_smul (𝕜 := 𝕜) (p := 1) hV hμV χ x,
    ← integral_indicatorConstLp_inv_smul (𝕜 := 𝕜) (p := 1) hV hμV χ] at h

end LeftInvariant

variable [TopologicalSpace G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [BorelSpace G]
  [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]

/-- The substantial half of Raikov's theorem: convergence in `P₁(G)` against every `L¹` function
implies uniform convergence on compact sets. -/
private theorem tendsto_of_forall_tendsto_integral_mul_of_mem_positiveTypeOne {ι : Type*}
    {l : Filter ι} {φ : ι → C(G, 𝕜)} {ψ : C(G, 𝕜)}
    (hφ : ∀ᶠ i in l, ⇑(φ i) ∈ positiveTypeOne 𝕜 G) (hψ : ⇑ψ ∈ positiveTypeOne 𝕜 G)
    (h : ∀ f : Lp 𝕜 1 μ, Tendsto (fun i ↦ ∫ g, f g * φ i g ∂μ) l (𝓝 (∫ g, f g * ψ g ∂μ))) :
    Tendsto φ l (𝓝 ψ) := by
  refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun K hK ↦
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  set η : ℝ := (ε / 3) ^ 2 / 4 with hη_def
  have hη : 0 < η := by positivity
  -- Smooth with the normalized indicator `F₀` of a neighbourhood `V` of `1` over which the
  -- average of `ψ` is `η`-close to `1`.
  obtain ⟨U, hU, hUψ⟩ := eventually_shrinkingCompactNhds.mp <| Metric.tendsto_nhds.mp
    (ψ.continuous.continuousAt.tendsto_setAverage_shrinkingCompactNhds (x := 1) (m := μ)
      ψ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter) η hη
  obtain ⟨V, ⟨hV1, hVc, hVcl⟩, hVU⟩ := (isCompact_isClosed_basis_nhds (1 : G)).mem_iff.mp hU
  have hVm : MeasurableSet V := hVcl.measurableSet
  have hV0 : μ V ≠ 0 := (μ.measure_pos_of_mem_nhds hV1).ne'
  have hVtop : μ V ≠ ∞ := hVc.measure_lt_top.ne
  set F₀ : Lp 𝕜 1 μ := indicatorConstLp 1 hVm hVtop ((μ.real V)⁻¹ : 𝕜) with hF₀
  have hψF : ‖∫ z, F₀ z * ψ z ∂μ - 1‖ < η := by
    have h := hUψ V hVU hVc hV1
    rw [(mem_positiveTypeOne.mp hψ).2.2, dist_eq_norm] at h
    simp_rw [← smul_eq_mul, hF₀]
    rwa [integral_indicatorConstLp_inv_smul, ProbabilityTheory.integral_cond_eq_setAverage]
  have hunif := Lp.tendstoUniformlyOn_integral_leftTranslation_smul (C := 1)
    (.of_forall fun i ↦ (φ i).continuous.aestronglyMeasurable)
    (hφ.mono fun i hi ↦ .of_forall fun z ↦ by
      simpa using norm_apply_le_one_of_mem_positiveTypeOne hi z) h F₀ hK
  simp only [smul_eq_mul] at hunif
  filter_upwards [hφ, Metric.tendsto_nhds.mp (h F₀) η hη,
    Metric.tendstoUniformlyOn_iff.mp hunif (ε / 3) (by positivity)] with i hi hiF hiu x hx
  -- Both `ψ` and `φ i` are within `ε / 3` of their smoothings at `x`.
  have hclose {χ : G → 𝕜} (hχ : χ ∈ positiveTypeOne 𝕜 G)
      (hχF : ‖∫ z, F₀ z * χ z ∂μ - 1‖ < 2 * η) :
      ‖χ x - ∫ z, Lp.leftTranslation μ 1 𝕜 x F₀ z * χ z ∂μ‖ < ε / 3 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity)
      ((norm_sub_integral_leftTranslation_mul_sq_le hVm hV0 hVtop hχ x).trans_lt ?_)
    have := RCLike.one_sub_re_le_norm_sub_one (∫ z, F₀ z * χ z ∂μ)
    rw [hη_def] at hχF
    linarith
  have hψx := hclose hψ (hψF.trans (by linarith))
  have hφx := hclose hi (by
    rw [dist_eq_norm] at hiF
    linarith [norm_sub_le_norm_sub_add_norm_sub (∫ z, F₀ z * φ i z ∂μ) (∫ z, F₀ z * ψ z ∂μ) 1])
  have hiu := hiu x hx
  rw [dist_eq_norm] at hiu ⊢
  linarith [norm_sub_le_norm_sub_add_norm_sub (ψ x)
      (∫ z, Lp.leftTranslation μ 1 𝕜 x F₀ z * ψ z ∂μ) (φ i x),
    norm_sub_le_norm_sub_add_norm_sub (∫ z, Lp.leftTranslation μ 1 𝕜 x F₀ z * ψ z ∂μ)
      (∫ z, Lp.leftTranslation μ 1 𝕜 x F₀ z * φ i z ∂μ) (φ i x),
    norm_sub_rev (φ i x) (∫ z, Lp.leftTranslation μ 1 𝕜 x F₀ z * φ i z ∂μ)]

/-- **Raikov's theorem.** On a locally compact group with a left Haar measure `μ` that is inner
regular for compact sets on sets of finite measure, such as a regular Haar measure, continuous
functions of positive type with `φ 1 = 1` converge uniformly on compact sets, that is in the
compact-open topology of `C(G, 𝕜)`, exactly when they converge against every `f ∈ L¹(G, μ)`.
The family need only lie in `P₁(G)` eventually. -/
theorem tendsto_iff_forall_tendsto_integral_mul_of_mem_positiveTypeOne {ι : Type*} {l : Filter ι}
    {φ : ι → C(G, 𝕜)} {ψ : C(G, 𝕜)} (hφ : ∀ᶠ i in l, ⇑(φ i) ∈ positiveTypeOne 𝕜 G)
    (hψ : ⇑ψ ∈ positiveTypeOne 𝕜 G) :
    Tendsto φ l (𝓝 ψ) ↔
      ∀ f : Lp 𝕜 1 μ, Tendsto (fun i ↦ ∫ g, f g * φ i g ∂μ) l (𝓝 (∫ g, f g * ψ g ∂μ)) := by
  exact ⟨fun hT f ↦ MeasureTheory.tendsto_integral_smul_of_tendsto_of_norm_le hT
    (hφ.mono fun _ hi ↦ norm_apply_le_one_of_mem_positiveTypeOne hi) (L1.integrable_coeFn f),
    tendsto_of_forall_tendsto_integral_mul_of_mem_positiveTypeOne hφ hψ⟩

end TauCeti
