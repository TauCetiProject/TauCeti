/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.Topology.Algebra.Indicator
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Dominated convergence away from one point

This file packages the common application of dominated convergence in which a parameterized
family is controlled and converges pointwise away from one exceptional point. When that point has
measure zero, the pointwise hypotheses supply the almost-everywhere hypotheses of the dominated
convergence theorem. It also records the convergence of integrals against cutoffs
which equal one on a closed ball and are supported in shrinking larger balls, and against cutoffs
which equal one on balls exhausting a normed space. Subtracting cutoffs supported in shrinking
balls around a null point preserves the integral in the limit. Other results give the vanishing
of the integral of an
integrable function outside growing balls or over growing superlevel sets, the convergence of
integrals over sets converging pointwise almost everywhere, as well as
convergence after removing a shrinking neighbourhood of zero from an integrable function
vanishing at zero, and the convergence
of interval integrals `∫ Φ(t, y_i(t)) dt` of a continuous function along maps `y_i` which converge
pointwise, with `Φ` bounded along them or with values in a compact set, or along continuous paths
which converge uniformly, and of `∫ Φ_i(t, y_i(t)) dt` for uniformly converging `Φ_i` along maps
`y_i` which converge uniformly to a constant. An interval integral `∫ t in a..b, f x t` also
depends continuously on `x ∈ s` as soon as `f` is jointly continuous on `s ×ˢ uIcc a b`, including
at boundary points of `s` (such as the endpoints of a closed interval), where Mathlib's
`intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'` would require continuity
on the whole space. Finally, an almost-everywhere pointwise sum of integrable functions whose
integrated norms are summable is integrable, the integrals of countably many functions whose
sum of norms has finite integral sum to the integral of their sum, and the integrals of a series
whose partial sums of norms are dominated, paired with a field of continuous linear maps, sum to
the integral of the paired sum.

## Main declarations

* `MeasureTheory.tendsto_integral_zero_of_dominated_convergence`: dominated convergence to zero,
  which needs no measurability of the family.
* `ContinuousLinearMap.tendsto_integral_comp₂_of_norm_le`: dominated convergence for the integrals
  `∫ B (f i x) (g i x)` of a continuous bilinear map `B`, with separate bounds on the norms of the
  two families whose product is integrable.
* `TauCeti.tendsto_integral_mul_of_dominated_away`: dominated convergence for a family multiplied
  by a fixed weight, with domination and convergence away from a null point.
* `TauCeti.tendsto_integral_one_sub_smul`: subtracting `[0, 1]`-valued cutoffs vanishing off
  balls shrinking to a null point preserves the integral in the limit.
* `TauCeti.tendsto_integral_mul_of_bounded_cutoff`: multiplying an integrable function by bounded
  cutoffs tending pointwise to one preserves the integral in the limit.
* `TauCeti.tendsto_integral_smul_of_tendsto_ae`: integrals of an integrable function against
  uniformly bounded scalar multipliers converging almost everywhere converge.
* `TauCeti.tendsto_integral_smul_of_cutoff`: integrals against cutoffs equal to one on
  `closedBall x r` and vanishing off `ball x (r + h)` tend to the integral over `closedBall x r` as
  `h → 0⁺`.
* `TauCeti.tendsto_integral_smul_of_eq_one_ball`: integrals against `[0, 1]`-valued cutoffs equal
  to one on `ball 0 (R i)` with `R i → ∞` tend to the integral over the whole space.
* `MeasureTheory.IntegrableOn.tendsto_setIntegral_of_eventually_mem_iff`: if measurable sets `S u`
  converge pointwise almost everywhere to `S₀` inside a set on which `f` is integrable, then the
  integrals of `f` over `S u` converge to the one over `S₀`.
* `TauCeti.tendsto_setIntegral_compl_ball`: the integral of an integrable function outside
  `ball x R` tends to zero as `R → ∞`.
* `TauCeti.exists_pos_eventually_setIntegral_compl_ball_lt`: if integrals converge in total and on
  every ball to those of an integrable function, then for every `ε > 0` they are eventually less
  than `ε` outside some ball. For nonnegative functions this says that no mass escapes to infinity.
* `TauCeti.tendsto_setIntegral_setOf_le`: the integral of an integrable function over the
  superlevel set `{R ≤ ν}` of a measurable function `ν` tends to zero as `R → ∞`.
* `TauCeti.tendsto_integral_abs_gt`: removing a shrinking neighbourhood of zero recovers the
  integral of an integrable function vanishing at zero.
* `MeasureTheory.tendsto_setIntegral_of_eventually_mem_iff`: if the sets `S u` eventually lie in
  a measurable set on which `g` is integrable, and almost every point eventually lies in `S u`
  exactly when it lies in `S₀`, the integrals of `g` over `S u` tend to the integral over `S₀`.
* `TauCeti.tendsto_integral_min_one_abs_div_mul_atTop`: the integrals of `min 1 (|t| / L) * f t`
  over the real line tend to `0` as `L → ∞`.
* `TauCeti.tendsto_intervalIntegral_comp_of_tendsto_of_norm_le`,
  `TauCeti.tendsto_intervalIntegral_comp_of_tendsto`: for continuous `Φ`, the integrals
  `∫_{t₁}^{t₂} Φ(t, y_i(t)) dt` converge when the `y_i` converge pointwise and `Φ` is bounded
  along them, for instance when they stay in a compact set.
* `TauCeti.tendsto_intervalIntegral_comp_of_continuousOn`: the same for bounded `Φ` along
  `u ∘ y_i`, where `u` is continuous on a set containing the values of the `y_i`.
* `TauCeti.tendsto_intervalIntegral_comp_of_tendstoUniformlyOn`: the integrals
  `∫_{t₁}^{t₂} Φ i t (y i t) dt` tend to `∫_{t₁}^{t₂} Φ₀ t x dt` when the `Φ i` converge uniformly
  near `x` to `Φ₀`, continuous along `uIcc t₁ t₂ ×ˢ {x}`, and the `y i` converge uniformly to the
  constant `x`.
* `TauCeti.continuousOn_parametric_intervalIntegral_of_continuousOn`: an interval integral of a
  function continuous on `s ×ˢ uIcc a b` is continuous in the parameter on `s`.
* `TauCeti.tendsto_intervalIntegral_norm_sub_of_dominated`:
  `∫ t in a..b, ‖P(t, z) - P(t, z₀)‖ ∂μ → 0` as `z → z₀` within `U` when `z ↦ P(t, z)` is
  continuous on `U` and the norms are dominated on compact subsets of `U`.
* `TauCeti.tendsto_setIntegral_preimage_Ioo_zero`: integrals of an integrable function over the
  shells `{0 < w < η k}` tend to `0` as `η k` tends to `0`.
* `TauCeti.integrable_of_hasSum_of_summable_integral_norm`: an a.e. pointwise sum of integrable
  functions whose integrated norms are summable is integrable.
* `MeasureTheory.hasSum_integral_of_lintegral_tsum_enorm_ne_top`: for a countable family, the
  integrals `∫ x, K i x ∂μ` sum to `∫ x, ∑' i, K i x ∂μ` as soon as the sum of the norms has
  finite integral.
* `TauCeti.norm_integral_tsum_sub_integral_le`: the integral of an absolutely summable series
  differs from the integral of one term by at most the sum of the integrated norms of the others.
* `MeasureTheory.aestronglyMeasurable_of_ae_hasSum`: an a.e. sum of countably many
  a.e.-strongly measurable functions is a.e.-strongly measurable.
* `MeasureTheory.hasSum_integral_smul_of_tsum_lintegral_ne_top`: an absolutely integrable series
  of real functions can be integrated term by term against a function with values in a real
  normed space that is uniformly bounded where the summands are nonzero.
* `TauCeti.hasSum_integral_of_dominated_partialSums`: dominated convergence for countable
  `HasSum` series of Bochner integrals under a uniform integrable bound on finite partial sums.
* `MeasureTheory.hasSum_integral_apply_of_ae_hasSum`: if the partial sums of `‖fᵢ‖` are bounded
  by `G` and `‖φ‖ G` is integrable, the integrals `∫ φ(x) (fᵢ(x)) dμ` sum to `∫ φ(x) (F(x)) dμ`.
* `TendstoUniformlyOn.intervalIntegrable` and `TendstoUniformlyOn.tendsto_intervalIntegral`:
  uniform limits preserve interval integrability and commute with interval integration
  for eventually interval-integrable families along nontrivial filters.
* `TendstoUniformlyOn.tendsto_intervalIntegral_comp`: if `F i → f` uniformly on `[[a, b]]`, then
  `∫ g(t, F i t) dt → ∫ g(t, f t) dt` over `a..b` for every jointly continuous `g`.
-/

public section

namespace TauCeti

open Filter MeasureTheory Topology Set Metric Function

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- An a.e. limit along a countably generated filter of functions that are eventually
a.e.-strongly measurable is a.e.-strongly measurable. -/
theorem aestronglyMeasurable_of_tendsto_ae_of_eventually {ι β : Type*} [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] (l : Filter ι) [l.NeBot] [l.IsCountablyGenerated]
    {f : ι → α → β} {g : α → β} (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) : AEStronglyMeasurable g μ := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto l
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hf)
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n ↦ f (u (n + N)))
    (fun n ↦ hN _ (Nat.le_add_left N n)) ?_
  filter_upwards [lim] with x hx
  exact hx.comp (hu.comp (tendsto_add_atTop_nat N))

/-- **Dominated convergence to zero.** If the functions `f i` tend to `0` almost everywhere and are
eventually dominated by an integrable function, then their integrals tend to `0`. Unlike in
`MeasureTheory.tendsto_integral_filter_of_dominated_convergence`, no measurability of the `f i` is
needed: the integral of a function that is not almost everywhere strongly measurable is `0`. -/
theorem _root_.MeasureTheory.tendsto_integral_zero_of_dominated_convergence {ι E : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → α → E} {bound : α → ℝ} (hbound : Integrable bound μ)
    (hf : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, f i x ∂μ) l (𝓝 0) := by
  classical
  -- Replace the functions that are not measurable by `0`; this does not change the integrals.
  set g : ι → α → E := fun i ↦ if AEStronglyMeasurable (f i) μ then f i else 0
  have hg (i : ι) : ∫ x, g i x ∂μ = ∫ x, f i x ∂μ := by
    by_cases h : AEStronglyMeasurable (f i) μ
    · simp only [g, ite_eq_left h]
    · simp only [g, ite_eq_right h, Pi.zero_apply, integral_zero,
        integral_non_aestronglyMeasurable h]
  have hgf (i : ι) (x : α) : ‖g i x‖ ≤ ‖f i x‖ := by
    by_cases h : AEStronglyMeasurable (f i) μ <;> simp [g, h]
  have key := tendsto_integral_filter_of_dominated_convergence (F := g) (f := fun _ ↦ (0 : E))
    bound (.of_forall fun i ↦ ?_)
    (hf.mono fun i hi ↦ hi.mono fun x hx ↦ (hgf i x).trans hx) hbound
    (hlim.mono fun x hx ↦ squeeze_zero_norm (hgf · x) (by simpa using hx.norm))
  · simpa only [hg, integral_zero] using key
  · by_cases h : AEStronglyMeasurable (f i) μ
    · simpa only [g, ite_eq_left h] using h
    · simpa only [g, ite_eq_right h] using aestronglyMeasurable_zero

/-- **Dominated convergence for a continuous bilinear map.** Let `l` be a countably generated filter
and let `f i`, `g i` be, eventually along `l`, a.e. strongly measurable with `‖f i x‖ ≤ F x` and
`‖g i x‖ ≤ G x` for a.e. `x`, where `F * G` is integrable. If `f i → f₀` and `g i → g₀` almost
everywhere, then `∫ B (f i x) (g i x) → ∫ B (f₀ x) (g₀ x)`. -/
theorem _root_.ContinuousLinearMap.tendsto_integral_comp₂_of_norm_le {𝕜 ι V W E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    (B : V →L[𝕜] W →L[𝕜] E) {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α → V} {g : ι → α → W}
    {f₀ : α → V} {g₀ : α → W} {F G : α → ℝ} (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (hg : ∀ᶠ i in l, AEStronglyMeasurable (g i) μ) (hF : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ ≤ F x)
    (hG : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖g i x‖ ≤ G x) (hFG : Integrable (fun x ↦ F x * G x) μ)
    (hf₀ : ∀ᵐ x ∂μ, Tendsto (f · x) l (𝓝 (f₀ x))) (hg₀ : ∀ᵐ x ∂μ, Tendsto (g · x) l (𝓝 (g₀ x))) :
    Tendsto (fun i ↦ ∫ x, B (f i x) (g i x) ∂μ) l (𝓝 (∫ x, B (f₀ x) (g₀ x) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖B‖ * (F x * G x))
    ((hf.and hg).mono fun i hi ↦ B.aestronglyMeasurable_comp₂ hi.1 hi.2) ?_ (hFG.const_mul _) ?_
  · filter_upwards [hF, hG] with i hi hi'
    filter_upwards [hi, hi'] with x hx hx'
    exact (B.le_of_opNorm₂_le_of_le le_rfl hx hx').trans_eq (mul_assoc _ _ _)
  · filter_upwards [hf₀, hg₀] with x hx hx'
    exact (B.continuous₂.tendsto (f₀ x, g₀ x)).comp (hx.prodMk_nhds hx')

/-- The almost everywhere sum of a countable family of almost everywhere strongly measurable
functions is almost everywhere strongly measurable. -/
theorem _root_.MeasureTheory.aestronglyMeasurable_of_ae_hasSum {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] {f : ι → α → E} {F : α → E} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hF : ∀ᵐ x ∂μ, HasSum (fun i ↦ f i x) (F x)) : AEStronglyMeasurable F μ :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun s ↦ Finset.aestronglyMeasurable_fun_sum s fun i _ ↦ hf i) hF

/-- **Integrability of an a.e. series.** If the integrals of the norms of integrable functions
`G i` over a countable index type are summable and `g x` is the sum of the `G i x` for almost
every `x`, then `g` is integrable. Mathlib's
`MeasureTheory.hasSum_integral_of_summable_integral_norm` computes the integral of `∑' i, G i`;
this lemma identifies an a.e. pointwise sum `g` as integrable. When `E` is complete the series of
the `G i` converges in `L¹`, and the statement also follows from
`MeasureTheory.Lp.ae_eq_of_hasSum_of_ae_hasSum`; the proof here does not use completeness. -/
theorem integrable_of_hasSum_of_summable_integral_norm {E ι : Type*} [NormedAddCommGroup E]
    [Countable ι] {G : ι → α → E} {g : α → E} (hG : ∀ n, Integrable (G n) μ)
    (hsum : Summable fun n ↦ ∫ x, ‖G n x‖ ∂μ) (hg : ∀ᵐ x ∂μ, HasSum (fun n ↦ G n x) (g x)) :
    Integrable g μ := by
  have hmeas : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_ae_hasSum (fun n ↦ (hG n).aestronglyMeasurable) hg
  have hle : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ ∑' n, ‖G n x‖ₑ := by
    filter_upwards [hg] with x hx
    rw [← hx.tsum_eq]
    exact eNorm_tsum_le_tsum_eNorm
  refine ⟨hmeas, hasFiniteIntegral_iff_eNorm.2 ?_⟩
  calc ∫⁻ x, ‖g x‖ₑ ∂μ ≤ ∫⁻ x, ∑' n, ‖G n x‖ₑ ∂μ := lintegral_mono_ae hle
    _ = ∑' n, ∫⁻ x, ‖G n x‖ₑ ∂μ := lintegral_tsum fun n ↦ (hG n).aestronglyMeasurable.eNorm
    _ = ∑' n, ENNReal.ofReal (∫ x, ‖G n x‖ ∂μ) :=
      tsum_congr fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hG n)).symm
    _ = ENNReal.ofReal (∑' n, ∫ x, ‖G n x‖ ∂μ) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Term by term integration.** If the sum of the norms of countably many a.e. strongly measurable
functions `K i` has finite integral, the integrals of the `K i` sum to the integral of
`∑' i, K i`. -/
theorem _root_.MeasureTheory.hasSum_integral_of_lintegral_tsum_enorm_ne_top {ι E : Type*}
    [Countable ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ι → α → E}
    (hK : ∀ i, AEStronglyMeasurable (K i) μ) (h_fin : ∫⁻ x, ∑' i, ‖K i x‖ₑ ∂μ ≠ ⊤) :
    HasSum (fun i ↦ ∫ x, K i x ∂μ) (∫ x, ∑' i, K i x ∂μ) := by
  rw [lintegral_tsum fun i ↦ (hK i).eNorm] at h_fin
  refine hasSum_integral_of_summable_integral_norm
    (fun i ↦ ⟨hK i, (hasFiniteIntegral_def _ _).2 (ne_top_of_tsum_ne_top h_fin i).lt_top⟩) ?_
  simpa only [integral_norm_eq_lintegral_eNorm (hK _)] using ENNReal.summable_toReal h_fin

/-- The norm of the error after removing one integrated term from an integrated series is at most
the sum of the integrated norms of all other terms, provided those norms are summable and each
term is integrable. Adapted from TauCetiProject/TauCeti#50485 by sqrt-of-2 and from the
summation step of `New.Exchange.norm_poincare_period_sub_le` in
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). -/
theorem norm_integral_tsum_sub_integral_le {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Countable ι] (i₀ : ι) {f : ι → α → E} (hf : ∀ i, Integrable (f i) μ)
    (hs : Summable fun i : ({i₀}ᶜ : Set ι) ↦ ∫ x, ‖f i x‖ ∂μ) :
    ‖(∫ x, ∑' i, f i x ∂μ) - ∫ x, f i₀ x ∂μ‖ ≤
      ∑' i : ({i₀}ᶜ : Set ι), ∫ x, ‖f i x‖ ∂μ := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [integral_of_not_completeSpace hE, sub_self, norm_zero]
    exact tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hsAll : Summable fun i ↦ ∫ x, ‖f i x‖ ∂μ :=
    (finite_singleton i₀).summable_compl_iff.mp hs
  have ht : HasSum (fun i ↦ ∫ x, f i x ∂μ) (∫ x, ∑' i, f i x ∂μ) :=
    hasSum_integral_of_summable_integral_norm hf hsAll
  have hn : Summable fun i : ({i₀}ᶜ : Set ι) ↦ ‖∫ x, f i x ∂μ‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun i ↦ norm_integral_le_integral_norm (f i)) hs
  have heq : (∫ x, f i₀ x ∂μ) + (∑' i : ({i₀}ᶜ : Set ι), ∫ x, f i x ∂μ) =
      ∑' i, ∫ x, f i x ∂μ := by
    rw [← tsum_singleton i₀ fun i ↦ ∫ x, f i x ∂μ]
    exact Summable.tsum_add_tsum_compl
      ((finite_singleton i₀).summable fun i ↦ ∫ x, f i x ∂μ) hn.of_norm
  rw [← ht.tsum_eq, ← heq, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hn).trans
    (hn.tsum_le_tsum (fun i ↦ norm_integral_le_integral_norm (f i)) hs)

open scoped ENNReal in
/-- An absolutely integrable series of real functions can be integrated term by term
against an almost everywhere strongly measurable function with values in a real normed space
that is uniformly bounded almost everywhere on the nonzero set of each summand. This is
`MeasureTheory.hasSum_integral_of_summable_integral_norm` applied to the weighted summands. -/
theorem _root_.MeasureTheory.hasSum_integral_smul_of_tsum_lintegral_ne_top
    {X ι F : Type*} [MeasurableSpace X] [Countable ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {w : ι → X → ℝ}
    {v : X → ℝ} (hw : ∀ i, AEStronglyMeasurable (w i) μ)
    (hmass : (∑' i, ∫⁻ y, ‖w i y‖ₑ ∂μ) ≠ ∞)
    (hv : ∀ᵐ y ∂μ, HasSum (fun i ↦ w i y) (v y))
    {g : X → F} (hg : AEStronglyMeasurable g μ) {C : ℝ}
    (hC : ∀ i, ∀ᵐ y ∂μ, w i y ≠ 0 → ‖g y‖ ≤ C) :
    HasSum (fun i ↦ ∫ y, w i y • g y ∂μ) (∫ y, v y • g y ∂μ) := by
  have hle (i : ι) : ∀ᵐ y ∂μ, ‖w i y • g y‖ₑ ≤ ‖C * w i y‖ₑ :=
    (hC i).mono fun y hy ↦ by
      by_cases hw0 : w i y = 0
      · simp [hw0]
      rw [mul_comm C, eNorm_smul, eNorm_mul]
      gcongr
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hy hw0).trans (Real.le_norm_self C))
  have hright (i : ι) : Integrable (fun y ↦ w i y • g y) μ := by
    have hwi : Integrable (w i) μ := ⟨hw i, (le_tsum _ i).trans_lt hmass.lt_top⟩
    exact (hwi.const_mul C).mono_eNorm ((hw i).smul hg) (hle i)
  have hmass' : (∑' i : ι, ∫⁻ y, ‖w i y • g y‖ₑ ∂μ) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (b := ‖C‖ₑ) hmass eNorm_ne_top) ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun i ↦ ?_
    rw [mul_comm, ← lintegral_const_mul' _ _ eNorm_ne_top]
    exact lintegral_mono_ae (by simpa only [eNorm_mul] using hle i)
  have habs : Summable (fun i : ι ↦ ∫ y, ‖w i y • g y‖ ∂μ) := by
    have he : Summable (fun i : ι ↦ ‖∫ y, ‖w i y • g y‖ ∂μ‖) :=
      tsum_eNorm_ne_top_iff_summable_norm.mp (by
        simpa only [eNorm_integral_norm_eq_lintegral_eNorm (hright _)] using hmass')
    simpa only [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))] using he
  convert hasSum_integral_of_summable_integral_norm hright habs using 1
  exact integral_congr_ae (hv.mono fun y hy ↦ (hy.smul_const (g y)).tsum_eq.symm)

/-- **Dominated convergence for countable `HasSum` series of Bochner integrals.** If `ι` is
countable, each `F a` is a.e. strongly measurable, the finite partial sums `∑ a ∈ s, F a x` are
uniformly dominated a.e. by an integrable function `g : α → ℝ`, and `HasSum (F · x) (f x)` holds
for a.e. `x`, then `HasSum (fun a ↦ ∫ x, F a x ∂μ) (∫ x, f x ∂μ)`. -/
theorem hasSum_integral_of_dominated_partialSums {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ι → α → E} {f : α → E}
    (hmeas : ∀ a : ι, AEStronglyMeasurable (F a) μ)
    {g : α → ℝ} (hg : Integrable g μ)
    (hbound : ∀ s : Finset ι, ∀ᵐ x ∂μ, ‖∑ a ∈ s, F a x‖ ≤ g x)
    (hlim : ∀ᵐ x ∂μ, HasSum (F · x) (f x)) :
    HasSum (fun a : ι ↦ ∫ x, F a x ∂μ) (∫ x, f x ∂μ) := by
  have hint (a : ι) : Integrable (F a) μ :=
    hg.mono' (hmeas a) (by simpa using hbound {a})
  have htend : Tendsto (fun s : Finset ι ↦ ∫ x, ∑ a ∈ s, F a x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence g
      (.of_forall fun s ↦ Finset.aestronglyMeasurable_fun_sum s fun a _ ↦ hmeas a)
      (.of_forall hbound) hg hlim
  exact htend.congr fun s ↦ integral_finsetSum s fun a _ ↦ hint a

/-- **Paired integrals of a dominated series.** Let the partial sums of norms of a countable
family `fᵢ` be bounded by `G`, with almost everywhere sum `F`. For every almost everywhere strongly
measurable field `φ` of continuous linear maps such that `‖φ‖ G` is integrable, the integrals
`∫ φ(x) (fᵢ(x)) dμ` have sum `∫ φ(x) (F(x)) dμ`. -/
theorem _root_.MeasureTheory.hasSum_integral_apply_of_ae_hasSum {ι 𝕜 E Z : Type*} [Countable ι]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] [NormedSpace ℝ Z] {f : ι → α → E} {G : α → ℝ} {F : α → E}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hfG : ∀ᵐ x ∂μ, ∀ s : Finset ι, ∑ i ∈ s, ‖f i x‖ ≤ G x)
    (hF : ∀ᵐ x ∂μ, HasSum (fun i ↦ f i x) (F x)) {φ : α → E →L[𝕜] Z}
    (hφ : AEStronglyMeasurable φ μ) (hφG : Integrable (fun x ↦ ‖φ x‖ * G x) μ) :
    HasSum (fun i ↦ ∫ x, φ x (f i x) ∂μ) (∫ x, φ x (F x) ∂μ) := by
  refine hasSum_integral_of_dominated_partialSums
    (fun i ↦ (ContinuousLinearMap.id 𝕜 (E →L[𝕜] Z)).aestronglyMeasurable_comp₂ hφ (hf i)) hφG
    (fun s ↦ ?_) (hF.mono fun x hx ↦ (φ x).hasSum hx)
  filter_upwards [hfG] with x hx
  calc ‖∑ i ∈ s, φ x (f i x)‖ ≤ ∑ i ∈ s, ‖φ x (f i x)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ‖φ x‖ * ‖f i x‖ := Finset.sum_le_sum fun i _ ↦ (φ x).le_opNorm _
    _ ≤ ‖φ x‖ * G x := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hx s) (norm_nonneg _)

/-- **Dominated convergence away from one point.** Suppose `K i` is eventually a.e.-strongly
measurable, and `K i` is eventually dominated by `K₀` and converges to it away from a point
`x₀` with `μ {x₀} = 0`. If `K₀ * w` is integrable, then the integrals of `K i * w` converge to the
integral of `K₀ * w`. No measurability hypothesis on `w` is needed.

The exceptional point is useful for regularizations of singular kernels. The statement is for an
arbitrary countably generated filter and an arbitrary measure space.
-/
theorem tendsto_integral_mul_of_dominated_away {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {x₀ : α} (hx₀ : μ {x₀} = 0) {K : ι → α → ℝ} {K₀ w : α → ℝ}
    (hK : ∀ᶠ i in l, AEStronglyMeasurable (K i) μ)
    (hint : Integrable (fun x ↦ K₀ x * w x) μ)
    (hle : ∀ᶠ i in l, ∀ x ≠ x₀, |K i x| ≤ |K₀ x|)
    (hlim : ∀ x ≠ x₀, Tendsto (fun i ↦ K i x) l (𝓝 (K₀ x))) :
    Tendsto (fun i ↦ ∫ x, K i x * w x ∂μ) l (𝓝 (∫ x, K₀ x * w x ∂μ)) := by
  have hae : ∀ᵐ x ∂μ, x ≠ x₀ := compl_mem_ae_iff.2 hx₀
  rcases eq_or_neBot l with rfl | hl
  · exact tendsto_bot
  -- The limit `K₀` is a.e.-strongly measurable, being an a.e. limit along a sequence.
  have hK₀ : AEStronglyMeasurable K₀ μ :=
    aestronglyMeasurable_of_tendsto_ae_of_eventually l hK
      (by filter_upwards [hae] with x hx using hlim x hx)
  -- Where `K₀ = 0` the family vanishes, so `K i * w = K i * (K₀ * w / K₀)` a.e.
  have hmeas : ∀ᶠ i in l, AEStronglyMeasurable (fun x ↦ K i x * w x) μ := by
    filter_upwards [hK, hle] with i hi hle'
    refine (hi.mul (hint.aemeasurable.div hK₀.aemeasurable).aestronglyMeasurable).congr ?_
    filter_upwards [hae] with x hx
    by_cases h0 : K₀ x = 0
    · have : K i x = 0 := abs_nonpos_iff.1 (by simpa [h0] using hle' x hx)
      simp [this]
    · simp only [Pi.mul_apply, Pi.div_apply]
      rw [mul_div_cancel_left₀ _ h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖K₀ x * w x‖)
    hmeas ?_ hint.norm ?_
  · filter_upwards [hle] with i hi
    filter_upwards [hae] with x hx
    simp only [norm_mul, Real.norm_eq_abs]
    gcongr ?_ * _
    exact hi x hx
  · filter_upwards [hae] with x hx
    exact (hlim x hx).mul_const _

/-- **Dominated convergence against bounded multipliers.** If scalar multipliers `c i`, eventually
almost everywhere strongly measurable and almost everywhere bounded by a common constant `K`,
converge almost everywhere to `d`, then `∫ c i • g → ∫ d • g` for every integrable `g`. -/
theorem tendsto_integral_smul_of_tendsto_ae {𝕜 F ι : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {l : Filter ι}
    [l.IsCountablyGenerated] {c : ι → α → 𝕜} {d : α → 𝕜} {g : α → F} {K : ℝ}
    (hg : Integrable g μ) (hc : ∀ᶠ i in l, AEStronglyMeasurable (c i) μ)
    (hK : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖c i x‖ ≤ K)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ c i x) l (𝓝 (d x))) :
    Tendsto (fun i ↦ ∫ x, c i x • g x ∂μ) l (𝓝 (∫ x, d x • g x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ K * ‖g x‖)
    (hc.mono fun i hi ↦ hi.smul hg.aestronglyMeasurable) (hK.mono fun i hi ↦ ?_)
    (hg.norm.const_mul K) ?_
  · filter_upwards [hi] with x hx
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  · filter_upwards [hlim] with x hx
    exact hx.smul_const (g x)

/-- Cutoffs `ρ n` with values in `[0, 1]` that vanish off balls `B(p, 2 r n)` with `r n → 0` do
not change integrals in the limit when `μ {p} = 0`: `∫ (1 - ρ n) • g → ∫ g`
for every integrable `g`. -/
theorem tendsto_integral_one_sub_smul {E F ι : Type*} [MetricSpace E]
    [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} {p : E} {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ} (hp : μ {p} = 0)
    (hr0 : Tendsto r l (𝓝 0)) {ρ : ι → E → ℝ}
    (hρm : ∀ n, AEStronglyMeasurable (ρ n) μ)
    (hρ01 : ∀ n x, 0 ≤ ρ n x ∧ ρ n x ≤ 1) (hρ0 : ∀ n x, 2 * r n < dist x p → ρ n x = 0)
    {g : E → F} (hg : Integrable g μ) :
    Tendsto (fun n ↦ ∫ x, (1 - ρ n x) • g x ∂μ) l (𝓝 (∫ x, g x ∂μ)) := by
  -- Away from `p`, the cutoffs eventually vanish.
  have hρlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ρ n x) l (𝓝 0) := by
    filter_upwards [compl_mem_ae_iff.2 hp] with x hx
    have hxp := mem_compl_singleton_iff.mp hx
    have hev : ∀ᶠ n in l, 2 * r n < dist x p :=
      (hr0.const_mul 2).eventually (gt_mem_nhds (by simpa using dist_pos.2 hxp))
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (hρ0 n x hn).symm)
  -- Dominated convergence for the multipliers `1 - ρ n → 1`, bounded by `1`.
  have hcK (n : ι) : ∀ᵐ x ∂μ, ‖1 - ρ n x‖ ≤ 1 := .of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs] using
      abs_sub_le_of_nonneg_of_le zero_le_one le_rfl (hρ01 n x).1 (hρ01 n x).2
  have hclim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ 1 - ρ n x) l (𝓝 (1 : ℝ)) := by
    filter_upwards [hρlim] with x hx
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hx
  simpa only [one_smul] using tendsto_integral_smul_of_tendsto_ae (c := fun n x ↦ 1 - ρ n x) hg
    (.of_forall fun n ↦ aestronglyMeasurable_const.sub (hρm n)) (.of_forall hcK)
    hclim

/-- Integrals of errors supported in shrinking balls tend to zero when the error is bounded
by the inverse radius times an integrable density whose scaled ball integral tends to zero. -/
theorem tendsto_integral_zero_of_norm_le_inv_mul {E F G ι : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {μ : Measure E} {p : E} {u : E → F} {l : Filter ι} {f : ι → E → G}
    {r : ι → ℝ} (hr : ∀ j, 0 < r j) (hr₀ : Tendsto r l (𝓝 0)) {K : ℝ}
    (hu : ∀ j, IntegrableOn u (ball p (3 * r j)) μ)
    (hp : Tendsto (fun s ↦ s⁻¹ * ∫ x in ball p s, ‖u x‖ ∂μ) (𝓝[>] 0) (𝓝 0))
    (hf : ∀ j x, ‖f j x‖ ≤ K * (r j)⁻¹ * ‖u x‖)
    (hf₀ : ∀ j x, 2 * r j < dist x p → f j x = 0) :
    Tendsto (fun j ↦ ∫ x, f j x ∂μ) l (𝓝 0) := by
  have h3 : Tendsto (fun j ↦ 3 * r j) l (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using hr₀.const_mul 3, .of_forall fun j ↦ mul_pos three_pos (hr j)⟩
  have hlim : Tendsto (fun j ↦ (3 * K) *
      ((3 * r j)⁻¹ * ∫ x in ball p (3 * r j), ‖u x‖ ∂μ)) l (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (hp.comp h3).const_mul (3 * K)
  refine squeeze_zero_norm (fun j ↦ ?_) hlim
  calc
    ‖∫ x, f j x ∂μ‖ ≤ ∫ x, (ball p (3 * r j)).indicator
        (fun x ↦ K * (r j)⁻¹ * ‖u x‖) x ∂μ := by
      refine norm_integral_le_of_norm_le
        (IntegrableOn.integrable_indicator ((hu j).norm.const_mul _) measurableSet_ball)
        (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ ball p (3 * r j)
      · rw [indicator_of_mem hx]
        exact hf j x
      · have hx' : 3 * r j ≤ dist x p := le_of_not_gt fun h ↦ hx (mem_ball.2 h)
        rw [indicator_of_notMem hx, hf₀ j x (by linarith only [hx', hr j]), norm_zero]
    _ = (3 * K) * ((3 * r j)⁻¹ * ∫ x in ball p (3 * r j), ‖u x‖ ∂μ) := by
      rw [integral_indicator measurableSet_ball, integral_const_mul]
      field_simp [(hr j).ne']

/-- Cutoffs bounded in absolute value by one and tending pointwise to one recover the integral
of an integrable real-valued function. -/
theorem tendsto_integral_mul_of_bounded_cutoff {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {χ : ι → α → ℝ} {f : α → ℝ} (hf : Integrable f μ)
    (hχ : ∀ i, AEStronglyMeasurable (χ i) μ) (hbound : ∀ i x, |χ i x| ≤ 1)
    (hlim : ∀ x, Tendsto (fun i ↦ χ i x) l (𝓝 1)) :
    Tendsto (fun i ↦ ∫ x, χ i x * f x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
  simpa only [smul_eq_mul, one_mul] using tendsto_integral_smul_of_tendsto_ae hf (.of_forall hχ)
    (.of_forall fun i ↦ .of_forall fun x ↦ hbound i x) (.of_forall hlim)

/-- Removing a shrinking neighbourhood of zero recovers the integral of an integrable
function vanishing at zero. The measure may charge zero, and the cutoff parameter approaches
zero from either side. -/
theorem tendsto_integral_abs_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {f : ℝ → E} (hf : Integrable f μ) (hf₀ : f 0 = 0) :
    Tendsto (fun ε : ℝ ↦ ∫ x in {x : ℝ | ε < |x|}, f x ∂μ) (𝓝 0)
      (𝓝 (∫ x, f x ∂μ)) := by
  have hs (ε : ℝ) : MeasurableSet {x : ℝ | ε < |x|} := by measurability
  simp_rw [← integral_indicator (hs _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
    (.of_forall fun ε ↦ hf.aestronglyMeasurable.indicator (hs ε))
    (.of_forall fun ε ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ _) hf.norm ?_
  apply ae_of_all
  intro x
  by_cases hx : x = 0
  · simp [hx, hf₀, indicator_apply]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_nhds (abs_pos.mpr hx)] with ε hε
    simp only [indicator_apply, mem_ofPred_eq, ite_eq_left hε]

/-- The integral of `min 1 (|t| / L) * f t` tends to `0` as `L → ∞`. For `f = ‖ψ ·‖` this is the
part of `ψ` removed by the triangular cutoff `(1 - |t| / L)⁺`. No integrability is needed: if
`min 1 |t| * f t` is not integrable, then by convention the integrals are `0` for all `L ≥ 1`. -/
theorem tendsto_integral_min_one_abs_div_mul_atTop (f : ℝ → ℝ) (μ : Measure ℝ) :
    Tendsto (fun L ↦ ∫ t, min 1 (|t| / L) * f t ∂μ) atTop (𝓝 0) := by
  by_cases hf : Integrable (fun t ↦ min 1 |t| * f t) μ
  · -- For `L ≥ 1` the integrand is dominated by the one at `L = 1`.
    refine tendsto_integral_zero_of_dominated_convergence hf.norm ?_ (.of_forall fun t ↦ ?_)
    · filter_upwards [eventually_ge_atTop 1] with L hL
      refine .of_forall fun t ↦ ?_
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact min_le_min_left _ (div_le_self (abs_nonneg t) hL)
    · have h : Tendsto (fun L : ℝ ↦ |t| / L) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).min h).mul_const (f t)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    refine (integral_undef fun h ↦ hf ?_).symm
    have hL₀ : 0 < L := one_pos.trans_le hL
    -- The quotient `min 1 |t| / min 1 (|t| / L)` is at most `L`.
    refine (h.bdd_mul (f := fun t ↦ min 1 |t| / min 1 (|t| / L)) (c := L)
      (by fun_prop : Measurable fun t : ℝ ↦
        min 1 |t| / min 1 (|t| / L)).aestronglyMeasurable (.of_forall fun t ↦ ?_)).congr
      (.of_forall fun t ↦ ?_)
    · rw [Real.norm_of_nonneg (by positivity)]
      refine div_le_of_le_mul₀ (by positivity) hL₀.le ?_
      rw [mul_min_of_nonneg _ _ hL₀.le, mul_one, mul_div_cancel₀ _ hL₀.ne']
      exact min_le_min_right _ hL
    · rcases eq_or_ne t 0 with rfl | ht
      · simp
      · have : min 1 (|t| / L) ≠ 0 := (lt_min one_pos (by positivity)).ne'
        field_simp

/-- **Dominated convergence for shrinking cutoffs.** Let `f : α → E` be measurable, and let the
cutoffs `ψ h : E → ℝ`, for `h > 0`, be measurable with absolute value at most one, equal to one
on `closedBall x r` and vanishing off `ball x (r + h)`. If `g` is integrable on
`f ⁻¹' closedBall x (r + δ)` for some `δ > 0`, then the integrals of `ψ h (f y) • g y` tend to the
integral of `g` over `f ⁻¹' closedBall x r` as `h → 0⁺`. -/
theorem tendsto_integral_smul_of_cutoff {E G : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : α → E}
    (hf : Measurable f) {g : α → G} {x : E} {r δ : ℝ}
    (hδ : 0 < δ) (hint : IntegrableOn g (f ⁻¹' closedBall x (r + δ)) μ)
    {ψ : ℝ → E → ℝ} (hψm : ∀ h, 0 < h → Measurable (ψ h))
    (hψle : ∀ h, 0 < h → ∀ y, |ψ h y| ≤ 1)
    (hψ1 : ∀ h, 0 < h → EqOn (ψ h) 1 (closedBall x r))
    (hψR : ∀ h, 0 < h → support (ψ h) ⊆ ball x (r + h)) :
    Tendsto (fun h => ∫ y, ψ h (f y) • g y ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y in f ⁻¹' closedBall x r, g y ∂μ)) := by
  have hψ0 (h : ℝ) (hh : 0 < h) : ∀ y ∉ ball x (r + h), ψ h y = 0 :=
    support_subset_iff'.1 (hψR h hh)
  rw [← integral_indicator (measurableSet_closedBall.preimage hf)]
  refine tendsto_integral_filter_of_dominated_convergence
    ((f ⁻¹' closedBall x (r + δ)).indicator fun y => ‖g y‖) ?_ ?_
    (IntegrableOn.integrable_indicator hint.norm (measurableSet_closedBall.preimage hf)) ?_
  · filter_upwards [Ioc_mem_nhdsGT hδ] with h hh
    have hψS : ∀ y ∉ f ⁻¹' closedBall x (r + δ), ψ h (f y) = 0 := fun y hy =>
      hψ0 h hh.1 (f y) fun h' => hy (ball_subset_closedBall
        (ball_subset_ball (by linarith [hh.2]) h'))
    have hind : (fun y => ψ h (f y) • g y) =
        (f ⁻¹' closedBall x (r + δ)).indicator fun y => ψ h (f y) • g y :=
      (indicator_eq_self.2 fun y hy => by_contra fun hy' => hy (by rw [hψS y hy', zero_smul])).symm
    rw [hind, aestronglyMeasurable_indicator_iff (measurableSet_closedBall.preimage hf)]
    exact ((hψm h hh.1).comp hf).aestronglyMeasurable.smul hint.aestronglyMeasurable
  -- The cutoffs are bounded by one and vanish off `closedBall x (r + δ)` once `h ≤ δ`.
  · filter_upwards [Ioc_mem_nhdsGT hδ] with h hh
    refine .of_forall fun y => ?_
    by_cases hy : f y ∈ closedBall x (r + δ)
    · rw [indicator_of_mem (mem_preimage.2 hy), norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hψle h hh.1 _)
    · rw [indicator_of_notMem (mt mem_preimage.1 hy),
        hψ0 h hh.1 (f y) fun h' => hy (ball_subset_closedBall
          (ball_subset_ball (by linarith [hh.2]) h')), zero_smul, norm_zero]
  -- Pointwise, the cutoffs tend to the indicator of `closedBall x r`.
  · refine .of_forall fun y => tendsto_const_nhds.congr' ?_
    by_cases hy : f y ∈ closedBall x r
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simp [indicator_of_mem (mem_preimage.2 hy), hψ1 h hh hy]
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (not_le.1 hy))] with h hh
      simp [indicator_of_notMem (mt mem_preimage.1 hy),
        hψ0 h hh.1 (f y) fun h' => (mem_ball.1 h').not_ge (by linarith [hh.2])]

/-- **Integrals against cutoffs exhaust the space.** If the cutoffs `χ i` take values in `[0, 1]`
and equal `1` on `ball 0 (R i)` with `R i → ∞`, then `∫ χ i • f → ∫ f` for integrable `f`. -/
theorem tendsto_integral_smul_of_eq_one_ball {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {χ : ι → E → ℝ} {R : ι → ℝ} {μ : Measure E}
    (hR : Tendsto R l atTop) (hχm : ∀ i, AEStronglyMeasurable (χ i) μ)
    (hχ1 : ∀ i x, ‖x‖ < R i → χ i x = 1) (hχI : ∀ i x, χ i x ∈ Set.Icc (0 : ℝ) 1)
    {f : E → F} (hf : Integrable f μ) :
    Tendsto (fun i ↦ ∫ x, χ i x • f x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
    (.of_forall fun i ↦ (hχm i).smul hf.aestronglyMeasurable)
    (.of_forall fun i ↦ .of_forall fun x ↦ ?_) hf.norm (.of_forall fun x ↦ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (hχI i x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχI i x).2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hR.eventually_gt_atTop ‖x‖] with i hi
    rw [hχ1 i x hi, one_smul]

/-- **Dominated convergence for integrals over varying sets.** If almost every point is eventually
in `S u` exactly when it is in `S₀`, and `S u` is eventually measurable and contained in a
measurable set on which `f` is integrable, then the integrals of `f` over `S u` tend to its integral
over `S₀`. -/
theorem _root_.MeasureTheory.IntegrableOn.tendsto_setIntegral_of_eventually_mem_iff
    {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} [l.IsCountablyGenerated]
    {f : α → F} {S : ι → Set α} {S₀ B : Set α} (hf : IntegrableOn f B μ) (hB : MeasurableSet B)
    (hSm : ∀ᶠ u in l, MeasurableSet (S u)) (hS₀ : MeasurableSet S₀)
    (hS : ∀ᵐ x ∂μ, ∀ᶠ u in l, x ∈ S u ↔ x ∈ S₀) (hSB : ∀ᶠ u in l, S u ⊆ B) :
    Tendsto (fun u ↦ ∫ x in S u, f x ∂μ) l (𝓝 (∫ x in S₀, f x ∂μ)) := by
  rw [← integral_indicator hS₀]
  refine Tendsto.congr' (hSm.mono fun u hu ↦ integral_indicator hu) ?_
  refine tendsto_integral_filter_of_dominated_convergence (B.indicator fun x ↦ ‖f x‖) ?_ ?_
    (IntegrableOn.integrable_indicator (f := fun x ↦ ‖f x‖) hf.norm hB) ?_
  · filter_upwards [hSm, hSB] with u hum hu
    exact ((hf.mono_set hu).integrable_indicator hum).aestronglyMeasurable
  · filter_upwards [hSB] with u hu
    refine ae_of_all _ fun x ↦ ?_
    rw [norm_indicator_eq_indicator_norm]
    exact indicator_le_indicator_of_subset hu (fun _ ↦ norm_nonneg _) x
  · filter_upwards [hS] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with u hu
    by_cases hx₀ : x ∈ S₀ <;> simp [hx₀, hu]

/-- **Tails of an integral over superlevel sets vanish.** For integrable `g` and measurable
`ν : X → ℝ`, the integral of `g` over `{y | R ≤ ν y}` tends to `0` as `R → ∞`. -/
theorem tendsto_setIntegral_setOf_le {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure X} {g : X → F} (hg : Integrable g μ) {ν : X → ℝ}
    (hν : Measurable ν) :
    Tendsto (fun R : ℝ ↦ ∫ y in {y | R ≤ ν y}, g y ∂μ) atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone (μ := μ) (f := g) (s := fun R : ℝ ↦ {y | R ≤ ν y})
    (fun _ ↦ measurableSet_le measurable_const hν) (fun _ _ hRS _ hy ↦ hRS.trans hy)
    ⟨0, hg.integrableOn⟩
  have hempty : ⋂ R : ℝ, {y | R ≤ ν y} = ∅ :=
    eq_empty_of_forall_notMem fun y hy ↦ (lt_add_one (ν y)).not_ge (mem_iInter.1 hy (ν y + 1))
  rwa [hempty, Measure.restrict_empty, integral_zero_measure] at h

/-- **Tails of an integral vanish.** For integrable `g`, the integral of `g` outside `ball x R`
tends to `0` as `R → ∞`. -/
theorem tendsto_setIntegral_compl_ball {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}
    {g : X → F} (hg : Integrable g μ) (x : X) :
    Tendsto (fun R : ℝ ↦ ∫ y in (ball x R)ᶜ, g y ∂μ) atTop (𝓝 0) := by
  have hset (R : ℝ) : {y | R ≤ dist y x} = (ball x R)ᶜ := by
    ext y
    simp
  simpa only [hset] using tendsto_setIntegral_setOf_le (ν := fun y ↦ dist y x) hg
    (continuous_id.dist continuous_const).measurable

/-- **Set integrals over pointwise converging sets.** If the sets `S u` are eventually measurable
and lie in a measurable set `T` on which `g` is integrable, and almost every point eventually lies
in `S u` exactly when it lies in `S₀`, then the integrals of `g` over `S u` tend to the integral
over `S₀`. -/
theorem _root_.MeasureTheory.tendsto_setIntegral_of_eventually_mem_iff {ι X F : Type*}
    [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {l : Filter ι}
    [l.IsCountablyGenerated] {S : ι → Set X} {S₀ T : Set X} {g : X → F}
    (hS : ∀ᶠ u in l, MeasurableSet (S u)) (hS₀ : MeasurableSet S₀) (hT : MeasurableSet T)
    (hg : IntegrableOn g T μ) (hST : ∀ᶠ u in l, S u ⊆ T)
    (h : ∀ᵐ p ∂μ, ∀ᶠ u in l, (p ∈ S u ↔ p ∈ S₀)) :
    Tendsto (fun u ↦ ∫ p in S u, g p ∂μ) l (𝓝 (∫ p in S₀, g p ∂μ)) := by
  rw [← integral_indicator hS₀]
  refine (tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖T.indicator g p‖)
    ((hS.and hST).mono fun u hu ↦
      ((hg.mono_set hu.2).integrable_indicator hu.1).aestronglyMeasurable)
    (hST.mono fun u hu ↦ .of_forall fun p ↦ norm_indicator_le_of_subset hu g p)
    (hg.integrable_indicator hT).norm
    (h.mono fun p hp ↦ tendsto_indicator_apply_of_eventually_mem_iff hp)).congr' ?_
  filter_upwards [hS] with u hu using integral_indicator hu

/-- **Integrals outside a large ball.** Let `f i` be integrable real functions whose integrals tend
to that of an integrable `ρ`, and whose integrals over every ball `ball x R` tend to that of `ρ`.
Then for every `ε > 0` there is a ball about `x` outside which the integrals of the `f i` are
eventually less than `ε`. For nonnegative `f i` this says that no mass escapes to infinity. -/
theorem exists_pos_eventually_setIntegral_compl_ball_lt {X ι : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {l : Filter ι} {f : ι → X → ℝ}
    {ρ : X → ℝ} (hf : ∀ i, Integrable (f i) μ) (hρ : Integrable ρ μ)
    (hfρ : Tendsto (fun i ↦ ∫ y, f i y ∂μ) l (𝓝 (∫ y, ρ y ∂μ))) (x : X)
    (hball : ∀ R, Tendsto (fun i ↦ ∫ y in ball x R, f i y ∂μ) l (𝓝 (∫ y in ball x R, ρ y ∂μ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ᶠ i in l, ∫ y in (ball x R)ᶜ, f i y ∂μ < ε := by
  -- Outside a large ball `ρ` has integral less than `ε / 2`.
  obtain ⟨R, hR, hR0⟩ := (((tendsto_setIntegral_compl_ball hρ x).eventually
    (gt_mem_nhds (half_pos hε))).and (eventually_gt_atTop 0)).exists
  have hρR := integral_add_compl (measurableSet_ball (x := x) (ε := R)) hρ
  refine ⟨R, hR0, ?_⟩
  filter_upwards [(hball R).eventually (lt_mem_nhds (by linarith :
      ∫ y, ρ y ∂μ - ε / 2 < ∫ y in ball x R, ρ y ∂μ)),
    hfρ.eventually (gt_mem_nhds (by linarith : ∫ y, ρ y ∂μ < ∫ y, ρ y ∂μ + ε / 2))] with i h1 h2
  linarith [integral_add_compl (measurableSet_ball (x := x) (ε := R)) (hf i)]

/-- **Dominated convergence for bounded continuous functions of converging maps.** Let
`Φ : ℝ × V → E` be continuous, and let the maps `y i : ℝ → V` be eventually continuous on
`uIoc t₁ t₂`, with `‖Φ(t, y i t)‖ ≤ C` there. If the `y i` converge pointwise on `uIoc t₁ t₂` to
`x`, then `∫_{t₁}^{t₂} Φ(t, y i t) dt` tends to `∫_{t₁}^{t₂} Φ(t, x t) dt`. -/
theorem tendsto_intervalIntegral_comp_of_tendsto_of_norm_le {ι V E : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [TopologicalSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × V → E} (hΦ : Continuous Φ) {y : ι → ℝ → V} {x : ℝ → V} {t₁ t₂ C : ℝ}
    (hy : ∀ᶠ i in l, ContinuousOn (y i) (uIoc t₁ t₂))
    (hC : ∀ᶠ i in l, ∀ t ∈ uIoc t₁ t₂, ‖Φ (t, y i t)‖ ≤ C)
    (hyx : ∀ t ∈ uIoc t₁ t₂, Tendsto (fun i ↦ y i t) l (𝓝 (x t))) :
    Tendsto (fun i ↦ ∫ t in t₁..t₂, Φ (t, y i t)) l (𝓝 (∫ t in t₁..t₂, Φ (t, x t))) :=
  intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (hy.mono fun _ hi ↦ (hΦ.comp_continuousOn (continuousOn_id.prodMk hi)).aestronglyMeasurable
      measurableSet_uIoc)
    (hC.mono fun _ hi ↦ Eventually.of_forall hi) intervalIntegrable_const
    (Eventually.of_forall fun t ht ↦ (hΦ.tendsto (t, x t)).comp
      (tendsto_const_nhds.prodMk_nhds (hyx t ht)))

/-- **Dominated convergence for bounded continuous functions along a map continuous on a set.**
Let `Φ : ℝ × V → E` be continuous and bounded by `C`, and let `u : X → V` be continuous on `S`. If
the maps `y i : ℝ → X` are eventually continuous on `uIoc t₁ t₂` with values there in `S`, and the
`u ∘ y i` converge pointwise on `uIoc t₁ t₂` to `x`, then `∫_{t₁}^{t₂} Φ(t, u(y i t)) dt` tends to
`∫_{t₁}^{t₂} Φ(t, x t) dt`. -/
theorem tendsto_intervalIntegral_comp_of_continuousOn {ι X V E : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [TopologicalSpace X] [TopologicalSpace V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : ℝ × V → E} (hΦ : Continuous Φ) {C : ℝ} (hC : ∀ p, ‖Φ p‖ ≤ C)
    {u : X → V} {S : Set X} (hu : ContinuousOn u S) {y : ι → ℝ → X} {x : ℝ → V} {t₁ t₂ : ℝ}
    (hy : ∀ᶠ i in l, ContinuousOn (y i) (uIoc t₁ t₂))
    (hyS : ∀ᶠ i in l, MapsTo (y i) (uIoc t₁ t₂) S)
    (hyx : ∀ t ∈ uIoc t₁ t₂, Tendsto (fun i ↦ u (y i t)) l (𝓝 (x t))) :
    Tendsto (fun i ↦ ∫ t in t₁..t₂, Φ (t, u (y i t))) l (𝓝 (∫ t in t₁..t₂, Φ (t, x t))) :=
  tendsto_intervalIntegral_comp_of_tendsto_of_norm_le hΦ
    ((hy.and hyS).mono fun _ hi ↦ hu.comp hi.1 hi.2) (Eventually.of_forall fun _ _ _ ↦ hC _) hyx

/-- **Dominated convergence for continuous functions of converging maps.** Let `Φ : ℝ × V → E`
be continuous, and let the maps `y i : ℝ → V` be continuous on `[t₁, t₂]` with values there in a
compact set `K`. If the `y i` converge pointwise on `[t₁, t₂]` to `x`, then
`∫_{t₁}^{t₂} Φ(t, y i t) dt` tends to `∫_{t₁}^{t₂} Φ(t, x t) dt`. -/
theorem tendsto_intervalIntegral_comp_of_tendsto {ι V E : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [TopologicalSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × V → E} (hΦ : Continuous Φ) {K : Set V} (hK : IsCompact K) {y : ι → ℝ → V}
    {x : ℝ → V} {t₁ t₂ : ℝ} (hy : ∀ i, ContinuousOn (y i) (uIcc t₁ t₂))
    (hyK : ∀ i, ∀ t ∈ uIcc t₁ t₂, y i t ∈ K)
    (hyx : ∀ t ∈ uIcc t₁ t₂, Tendsto (fun i ↦ y i t) l (𝓝 (x t))) :
    Tendsto (fun i ↦ ∫ t in t₁..t₂, Φ (t, y i t)) l (𝓝 (∫ t in t₁..t₂, Φ (t, x t))) := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc.prod hK).exists_bound_of_continuousOn hΦ.continuousOn
  exact tendsto_intervalIntegral_comp_of_tendsto_of_norm_le hΦ
    (Eventually.of_forall fun i ↦ (hy i).mono uIoc_subset_uIcc)
    (Eventually.of_forall fun i t ht ↦
      hC _ ⟨uIoc_subset_uIcc ht, hyK i t (uIoc_subset_uIcc ht)⟩)
    fun t ht ↦ hyx t (uIoc_subset_uIcc ht)

/-- **Integrals along maps converging to a point, for uniformly converging integrands.** Let the
functions `Φ i : ℝ → V → E` converge uniformly on `uIcc t₁ t₂ ×ˢ U` to `Φ₀` for some
neighbourhood `U` of `x`, where `Φ₀` is jointly continuous at the points `(t, x)` with
`t ∈ uIcc t₁ t₂`. If the maps `y i : ℝ → V` converge uniformly on `uIcc t₁ t₂` to the constant
map at `x`, in the sense that they eventually take values in any given neighbourhood of `x` there,
then `∫_{t₁}^{t₂} Φ i t (y i t) dt` tends to `∫_{t₁}^{t₂} Φ₀ t x dt`, provided the integrands are
eventually integrable. No continuity of the `Φ i` or the `y i` is assumed, and the filter need not
be countably generated. -/
theorem tendsto_intervalIntegral_comp_of_tendstoUniformlyOn {ι V E : Type*} [TopologicalSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {l : Filter ι} {Φ : ι → ℝ → V → E} {Φ₀ : ℝ → V → E} {y : ι → ℝ → V} {x : V} {t₁ t₂ : ℝ}
    {U : Set V} (hU : U ∈ 𝓝 x) (hcont : ∀ t ∈ uIcc t₁ t₂, ContinuousAt (uncurry Φ₀) (t, x))
    (hunif : TendstoUniformlyOn (fun i ↦ uncurry (Φ i)) (uncurry Φ₀) l (uIcc t₁ t₂ ×ˢ U))
    (hint : ∀ᶠ i in l, IntervalIntegrable (fun t ↦ Φ i t (y i t)) μ t₁ t₂)
    (hy : ∀ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ t ∈ uIcc t₁ t₂, y i t ∈ U) :
    Tendsto (fun i ↦ ∫ t in t₁..t₂, Φ i t (y i t) ∂μ) l (𝓝 (∫ t in t₁..t₂, Φ₀ t x ∂μ)) := by
  have hcx : ∀ t ∈ uIcc t₁ t₂, ContinuousAt (fun t ↦ Φ₀ t x) t := fun t ht ↦
    (hcont t ht).comp (f := fun s ↦ (s, x)) (continuousAt_id.prodMk continuousAt_const)
  have hint₀ : IntervalIntegrable (fun t ↦ Φ₀ t x) μ t₁ t₂ :=
    ContinuousOn.intervalIntegrable fun t ht ↦ (hcx t ht).continuousWithinAt
  -- The integrands converge uniformly on `uIcc t₁ t₂` to `t ↦ Φ₀ t x`.
  have hunif' : TendstoUniformlyOn (fun i t ↦ Φ i t (y i t) - Φ₀ t x) 0 l (uIcc t₁ t₂) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    -- Near `x`, uniformly in `t ∈ uIcc t₁ t₂`, the limit is within `ε / 2` of its value at `x`,
    -- by compactness of `uIcc t₁ t₂`.
    have hnear : ∀ᶠ z in 𝓝 x, ∀ t ∈ uIcc t₁ t₂, dist (Φ₀ t z) (Φ₀ t x) < ε / 2 :=
      isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht ↦ by
        have h₁ : ContinuousAt (uncurry Φ₀ ∘ fun z : V × ℝ ↦ (z.2, z.1)) (x, t) :=
          (hcont t ht).comp_of_eq (continuousAt_snd.prodMk continuousAt_fst) rfl
        have h₂ : ContinuousAt ((fun s ↦ Φ₀ s x) ∘ Prod.snd) (x, t) :=
          (hcx t ht).comp_of_eq continuousAt_snd rfl
        have h : ContinuousAt (fun z : V × ℝ ↦ Φ₀ z.2 z.1 - Φ₀ z.2 x) (x, t) := h₁.sub h₂
        filter_upwards [h.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2))]
          with z hz
        simpa [dist_eq_norm, sub_self] using hz
    filter_upwards [hy _ hnear, hy _ hU,
      Metric.tendstoUniformlyOn_iff.1 hunif (ε / 2) (by positivity)] with i hi hiU hu t ht
    have h1 := hu (t, y i t) ⟨ht, hiU t ht⟩
    have h2 := hi t ht t ht
    simp only [uncurry_apply_pair] at h1
    rw [Pi.zero_apply, dist_zero_left, ← dist_eq_norm]
    linarith [dist_triangle (Φ i t (y i t)) (Φ₀ t (y i t)) (Φ₀ t x),
      dist_comm (Φ₀ t (y i t)) (Φ i t (y i t))]
  refine tendsto_sub_nhds_zero_iff.1
    ((hunif'.tendsto_intervalIntegral_nhds_zero (μ := μ)).congr' ?_)
  filter_upwards [hint] with i hi
  exact intervalIntegral.integral_sub hi hint₀

/-- If `f` is continuous on `s ×ˢ uIcc a b`, then the interval integral `∫ t in a..b, f x t ∂μ`
is continuous in `x` on `s`. Only the values of `f` on `s ×ˢ uIcc a b` matter, so this applies
for instance on a closed rectangle `[a', b'] ×ˢ [a, b]`, up to its boundary. -/
theorem continuousOn_parametric_intervalIntegral_of_continuousOn {X E : Type*}
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] {f : X → ℝ → E} {s : Set X} {a b : ℝ}
    (hf : ContinuousOn (uncurry f) (s ×ˢ uIcc a b)) :
    ContinuousOn (fun x ↦ ∫ t in a..b, f x t ∂μ) s := by
  intro x₀ hx₀
  have hint : ∀ x ∈ s, IntervalIntegrable (f x) μ a b := fun x hx ↦
    (hf.comp (Continuous.prodMk_right x).continuousOn fun _ ht ↦ ⟨hx, ht⟩).intervalIntegrable
  have hU : TendstoUniformlyOn (fun x t ↦ f x t - f x₀ t) 0 (𝓝[s] x₀) (uIcc a b) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    obtain ⟨v, hv, hvf⟩ := isCompact_uIcc.mem_uniformity_of_prod hf hx₀
      (Metric.dist_mem_uniformity hε)
    filter_upwards [hv] with x hx t ht
    simpa [dist_eq_norm, norm_sub_rev] using hvf x hx t ht
  refine tendsto_sub_nhds_zero_iff.mp ((hU.tendsto_intervalIntegral_nhds_zero (μ := μ)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact intervalIntegral.integral_sub (hint x hx) (hint x₀ hx₀)

/-- **Integrals over shrinking shells vanish.** If `w` is measurable and `η k` tends to `0`,
then the integral of an integrable `f` over the shells `{0 < w < η k}` tends to `0`, by dominated
convergence: the indicator of the `k`th shell tends to `0` at every point. -/
theorem tendsto_setIntegral_preimage_Ioo_zero {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure α} {f : α → F} (hf : Integrable f μ)
    {w : α → ℝ} (hw : Measurable w) {η : ℕ → ℝ} (hηlim : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x in w ⁻¹' Ioo 0 (η k), f x ∂μ) atTop (𝓝 0) := by
  have hmeas (k : ℕ) : MeasurableSet (w ⁻¹' Ioo 0 (η k)) := hw measurableSet_Ioo
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun x ↦ ‖f x‖)
    (F := fun k x ↦ (w ⁻¹' Ioo 0 (η k)).indicator f x) (f := fun _ ↦ (0 : F))
    (fun k ↦ hf.aestronglyMeasurable.indicator (hmeas k)) hf.norm
    (fun k ↦ .of_forall fun x ↦ norm_indicator_le_norm_self f x) (.of_forall fun x ↦ ?_)
  · simpa only [integral_indicator (hmeas _), integral_zero] using h
  · by_cases hx : 0 < w x
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hηlim.eventually (gt_mem_nhds hx)] with k hk
      exact (indicator_of_notMem (show x ∉ w ⁻¹' Ioo 0 (η k) from fun h' => h'.2.not_gt hk) f).symm
    · refine tendsto_const_nhds.congr fun k => ?_
      exact (indicator_of_notMem (show x ∉ w ⁻¹' Ioo 0 (η k) from fun h' => hx h'.1) f).symm

/-- **`L¹` continuity of a dominated family.** If `P(·, z)` is almost everywhere strongly
measurable on `[a, b]` for `z ∈ U`, `z ↦ P(t, z)` is continuous on `U` for almost every
`t ∈ [a, b]`, and on every compact `K ⊆ U` the norms `‖P(t, z)‖` are bounded by one integrable
function of `t`, then `∫ t in a..b, ‖P(t, z) - P(t, z₀)‖ ∂μ → 0` as `z → z₀` within `U`. The
domination is only required on compact sets, so this applies on an open set of parameters where
no single bound holds. -/
theorem tendsto_intervalIntegral_norm_sub_of_dominated {Z F : Type*} [TopologicalSpace Z]
    [FirstCountableTopology Z] [NormedAddCommGroup F] {μ : Measure ℝ} {P : ℝ → Z → F}
    {U : Set Z} {a b : ℝ} (hab : a ≤ b)
    (hmeas : ∀ z ∈ U, AEStronglyMeasurable (fun t ↦ P t z) (μ.restrict (Icc a b)))
    (hcont : ∀ᵐ t ∂μ, t ∈ Icc a b → ContinuousOn (P t) U)
    (hdom : ∀ K ⊆ U, IsCompact K → ∃ m : ℝ → ℝ, IntegrableOn m (Icc a b) μ ∧
      ∀ z ∈ K, ∀ᵐ t ∂μ, t ∈ Icc a b → ‖P t z‖ ≤ m t) {z₀ : Z} (hz₀ : z₀ ∈ U) :
    Tendsto (fun z ↦ ∫ t in a..b, ‖P t z - P t z₀‖ ∂μ) (𝓝[U] z₀) (𝓝 0) := by
  have hIoc : uIoc a b ⊆ Icc a b := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  -- Test along a sequence `w → z₀` within `U`; from some `N` on it lies in `U`.
  refine tendsto_iff_seq_tendsto.2 fun w hw ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hw.eventually self_mem_nhdsWithin)
  set v : ℕ → Z := fun n ↦ w (n + N)
  have hvU (n : ℕ) : v n ∈ U := hN _ (Nat.le_add_left N n)
  have hv : Tendsto v atTop (𝓝 z₀) :=
    (tendsto_nhdsWithin_iff.1 hw).1.comp (tendsto_add_atTop_nat N)
  -- The tail of the sequence with its limit is a compact subset of `U`, so it has one bound.
  obtain ⟨m, hm, hbound⟩ := hdom (insert z₀ (range v))
    (insert_subset hz₀ (range_subset_iff.2 hvU)) hv.isCompact_insert_range
  rw [← tendsto_add_atTop_iff_nat N]
  simpa using intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun n t ↦ ‖P t (v n) - P t z₀‖) (f := fun _ ↦ (0 : ℝ)) (fun t ↦ m t + m t)
    (Eventually.of_forall fun n ↦ ((hmeas _ (hvU n)).sub (hmeas z₀ hz₀)).norm.mono_measure
      (Measure.restrict_mono hIoc le_rfl))
    (Eventually.of_forall fun n ↦ by
      filter_upwards [hbound (v n) (mem_insert_of_mem _ (mem_range_self n)),
        hbound z₀ (mem_insert _ _)] with t ht ht₀ htI
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (ht (hIoc htI)) (ht₀ (hIoc htI))))
    (intervalIntegrable_iff.2 ((hm.add hm).mono_set hIoc))
    (by
      filter_upwards [hcont] with t ht htI
      exact tendsto_iff_norm_sub_tendsto_zero.1 ((ht (hIoc htI) z₀ hz₀).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hv, Eventually.of_forall hvU⟩)))

end TauCeti

section

open Filter MeasureTheory Topology Interval

variable {ι E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
  {l : Filter ι} {F : ι → ℝ → E} {f : ℝ → E} {a b : ℝ}

/-- A uniform limit on a closed interval is interval integrable if the approximants
are frequently interval integrable. -/
theorem TendstoUniformlyOn.intervalIntegrable (h : TendstoUniformlyOn F f l [[a, b]])
    (hF : ∃ᶠ i in l, IntervalIntegrable (F i) μ a b) : IntervalIntegrable f μ a b := by
  -- A sequence suffices for measurability even when the filter is not countably generated.
  choose i hi hdist using fun n : ℕ =>
    (hF.and_eventually
      (Metric.tendstoUniformlyOn_iff.mp h (1 / (n + 1 : ℝ)) (by positivity))).exists
  rw [intervalIntegrable_iff]
  have hint := fun n => intervalIntegrable_iff.mp (hi n)
  refine ((hint 0).norm.add
    (intervalIntegrable_iff.mp (intervalIntegrable_const (c := (1 : ℝ))))).mono' ?_ ?_
  · apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hint n).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun n => dist_nonneg)
      (fun n => (dist_comm _ _).le.trans (hdist n t (Set.uIoc_subset_uIcc ht)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    apply norm_le_norm_add_const_of_dist_le
    simpa using (hdist 0 t (Set.uIoc_subset_uIcc ht)).le

/-- Uniform convergence on a closed interval implies convergence of the interval integrals
when the approximants are eventually interval integrable. -/
theorem TendstoUniformlyOn.tendsto_intervalIntegral [NormedSpace ℝ E]
    (h : TendstoUniformlyOn F f l [[a, b]]) (hF : ∀ᶠ i in l, IntervalIntegrable (F i) μ a b) :
    Tendsto (fun i ↦ ∫ t in a..b, F i t ∂μ) l (𝓝 (∫ t in a..b, f t ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hf := h.intervalIntegrable hF.frequently
  have hsub := h.sub (TauCeti.tendstoUniformlyOn_const f l [[a, b]])
  rw [sub_self] at hsub
  refine tendsto_sub_nhds_zero_iff.mp
    ((hsub.tendsto_intervalIntegral_nhds_zero (μ := μ)).congr' ?_)
  filter_upwards [hF] with i hi
  simp only [Pi.sub_apply, intervalIntegral.integral_sub hi hf]

end

open Filter MeasureTheory Topology Set Function Interval in
/-- **Integrals along uniformly convergent paths.** If continuous paths `F i` converge uniformly on
`[[a, b]]` to `f`, then for every jointly continuous integrand `g`, the integrals of
`t ↦ g t (F i t)` over `a..b` converge to the integral of `t ↦ g t (f t)`. -/
theorem TendstoUniformlyOn.tendsto_intervalIntegral_comp {ι β E : Type*} [UniformSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {l : Filter ι} [l.IsCountablyGenerated] {F : ι → ℝ → β} {f : ℝ → β} {g : ℝ → β → E}
    {a b : ℝ} (hg : Continuous (uncurry g)) (hF : ∀ᶠ i in l, ContinuousOn (F i) [[a, b]])
    (h : TendstoUniformlyOn F f l [[a, b]]) :
    Tendsto (fun i ↦ ∫ t in a..b, g t (F i t) ∂μ) l (𝓝 (∫ t in a..b, g t (f t) ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  refine tendsto_intervalIntegral_of_continuousOn
    (hF.mono fun _ hi ↦ hg.comp_continuousOn (continuousOn_id.prodMk hi)) ?_
  exact (isCompact_uIcc.image_of_continuousOn
    (continuousOn_id.prodMk (h.continuousOn hF.frequently)))
    |>.comp_tendstoUniformlyOn (g := uncurry g) (fun _ _ ↦ hg.continuousAt)
      ((TauCeti.tendstoUniformlyOn_const id l _).prodMk_same h)
