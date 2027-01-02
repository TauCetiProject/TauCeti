/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Perturbation
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Minimum contrast estimation of summary functions

For a summary function estimate `Shat : ℝ → ℝ`, a parametric family `S : Θ → ℝ → ℝ` of summary
functions and a power `c`, the contrast on `[t₀, t₁]` is
`D(θ) = ∫_{t₀}^{t₁} (Shat(r)^c - S(θ, r)^c)² dr`. A minimum contrast estimate is a minimiser of
`D` over `Θ`.

## Main definitions

* `TauCeti.Probability.SummaryStatistics.contrast`: the contrast `D(θ)`.

## Main results

* `TauCeti.Probability.SummaryStatistics.contrast_nonneg`: for `t₀ ≤ t₁`, the contrast is
  nonnegative.
* `TauCeti.Probability.SummaryStatistics.continuous_contrast`: for `t₀ ≤ t₁`, `0 ≤ c`, a family
  `S` jointly continuous on `Θ × [t₀, t₁]` and an estimate `Shat` with `Shat ^ c` square
  integrable on `[t₀, t₁]`, the contrast is continuous in `θ`.
* `TauCeti.Probability.SummaryStatistics.exists_isMinOn_contrast`: on a nonempty compact
  parameter space the contrast attains its minimum.
* `TauCeti.Probability.SummaryStatistics.tendstoUniformly_contrast`: on a compact parameter space,
  the contrasts of estimates that converge uniformly on `[t₀, t₁]` to `S(θ₀, ·)` converge
  uniformly in `θ` to the contrast of `S(θ₀, ·)`.
* `TauCeti.Probability.SummaryStatistics.contrast_pos`: for `t₀ < t₁` and `0 < c`, the contrast of
  `S(θ₀, ·)` is positive at each `θ` with `S(θ, ·)` different from `S(θ₀, ·)` on `[t₀, t₁]`, when
  both are continuous and nonnegative there.
* `TauCeti.Probability.SummaryStatistics.contrast_le_two_mul_add`: the contrast of `S(θ₀, ·)` at `θ`
  is at most twice the sum of the contrasts of an estimate at `θ₀` and at `θ`.
* `TauCeti.Probability.SummaryStatistics.tendsto_minimumContrast_of_tendsto_contrast`,
  `TauCeti.Probability.SummaryStatistics.tendsto_minimumContrast_of_tendstoUniformlyOn`: consistency
  over a set of parameters that need not be compact, for a nonnegative family in which convergence
  of `S(u n, ·)` to `S(θ₀, ·)` almost everywhere on `[t₀, t₁]` forces `u n` to converge to `θ₀`. The
  estimates converge to `S(θ₀, ·)` in the mean square sense of the contrast, or uniformly.
* `TauCeti.Probability.SummaryStatistics.tendsto_minimumContrast`: on a compact
  parameter space, for an identifiable nonnegative jointly continuous family, `t₀ < t₁` and
  `0 < c`, along every filter the minimisers of the contrasts of estimates that converge
  uniformly on `[t₀, t₁]` to `S(θ₀, ·)` converge to `θ₀`.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, §10.1.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, (5.38), p. 218.
-/

public section

open MeasureTheory Filter Set Topology Function

namespace TauCeti

namespace Probability.SummaryStatistics

variable {Θ : Type*}

/-- The **contrast** `D(θ) = ∫_{t₀}^{t₁} (Shat(r)^c - S(r; θ)^c)² dr` between a summary function
estimate `Shat` and a parametric family `S`. -/
noncomputable def contrast (Shat : ℝ → ℝ) (S : Θ → ℝ → ℝ) (c t₀ t₁ : ℝ) (θ : Θ) : ℝ :=
  ∫ r in t₀..t₁, (Shat r ^ c - S θ r ^ c) ^ 2

/-- The defining equation of `contrast`. -/
theorem contrast_def (Shat : ℝ → ℝ) (S : Θ → ℝ → ℝ) (c t₀ t₁ : ℝ) (θ : Θ) :
    contrast Shat S c t₀ t₁ θ = ∫ r in t₀..t₁, (Shat r ^ c - S θ r ^ c) ^ 2 := (rfl)

/-- The contrast of `S(θ, ·)` vanishes at `θ`. -/
@[simp]
theorem contrast_self (S : Θ → ℝ → ℝ) (c t₀ t₁ : ℝ) (θ : Θ) :
    contrast (S θ) S c t₀ t₁ θ = 0 := by
  simp [contrast]

/-- For `t₀ ≤ t₁`, the contrast is nonnegative. -/
theorem contrast_nonneg (Shat : ℝ → ℝ) (S : Θ → ℝ → ℝ) (c : ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (θ : Θ) :
    0 ≤ contrast Shat S c t₀ t₁ θ :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _

/-- For `t₀ ≤ t₁`, `0 ≤ c`, a family jointly continuous on `Θ × [t₀, t₁]` and an estimate `Shat`
with `Shat ^ c` square integrable on `[t₀, t₁]`, the contrast is continuous. -/
theorem continuous_contrast [TopologicalSpace Θ] {S : Θ → ℝ → ℝ} {c t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hc : 0 ≤ c) (hS : ContinuousOn (uncurry S) (univ ×ˢ Icc t₀ t₁)) {Shat : ℝ → ℝ}
    (hShat : MemLp (fun r ↦ Shat r ^ c) 2 (volume.restrict (Icc t₀ t₁))) :
    Continuous (contrast Shat S c t₀ t₁) := by
  -- the powers `S θ r ^ c` as a continuous map `G` from `Θ` to `C([t₀, t₁], ℝ)`
  let F : C(Θ × Icc t₀ t₁, ℝ) := ⟨fun p ↦ S p.1 p.2 ^ c,
    ((Real.continuous_rpow_const hc).comp_continuousOn hS).comp_continuous
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
      fun p ↦ ⟨mem_univ _, p.2.property⟩⟩
  let G := F.curry
  have hG : ∀ θ r (hr : r ∈ Icc t₀ t₁), G θ ⟨r, hr⟩ = S θ r ^ c := fun θ r hr ↦
    (ContinuousMap.curry_apply F θ ⟨r, hr⟩).trans rfl
  -- the contrast is `Φ ∘ G` for `Φ g = ∫ r in t₀..t₁, (Shat r ^ c - g r) ^ 2`
  have hD : contrast Shat S c t₀ t₁ = (fun g : C(Icc t₀ t₁, ℝ) ↦
      ∫ r in t₀..t₁, (Shat r ^ c - g (projIcc t₀ t₁ ht r)) ^ 2) ∘ G := by
    funext θ
    refine (contrast_def Shat S c t₀ t₁ θ).trans (intervalIntegral.integral_congr fun r hr ↦ ?_)
    rw [uIcc_of_le ht] at hr
    rw [projIcc_of_mem (h := ht) hr, hG θ r hr]
  rw [hD]
  refine Continuous.comp (continuous_iff_continuousAt.2 fun g₁ ↦ ?_) G.continuous
  have hle : volume.restrict (uIoc t₀ t₁) ≤ volume.restrict (Icc t₀ t₁) := by
    rw [uIoc_of_le ht]
    exact Measure.restrict_mono Ioc_subset_Icc_self le_rfl
  -- dominated convergence, with the bound `2 (Shat r ^ c)² + 2 (‖g₁‖ + 1)²` near `g₁`
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun (g : C(Icc t₀ t₁, ℝ)) r ↦ (Shat r ^ c - g (projIcc t₀ t₁ ht r)) ^ 2)
    (bound := fun r ↦ 2 * (Shat r ^ c) ^ 2 + 2 * (‖g₁‖ + 1) ^ 2)
    (Eventually.of_forall fun g ↦ ((hShat.aestronglyMeasurable.sub
      (g.continuous.comp (continuous_projIcc (h := ht))).aestronglyMeasurable).pow
        2).mono_measure hle) ?_
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).2
      ((hShat.integrable_sq.const_mul 2).fun_add (integrable_const (2 * (‖g₁‖ + 1) ^ 2))))
    (ae_of_all _ fun r _ ↦
      ((continuous_const.sub (continuous_eval_const (projIcc t₀ t₁ ht r))).pow 2).continuousAt)
  filter_upwards [(continuous_norm.tendsto g₁).eventually (gt_mem_nhds (lt_add_one ‖g₁‖))]
    with g hg
  refine ae_of_all _ fun r _ ↦ ?_
  have h1 : |g (projIcc t₀ t₁ ht r)| ≤ ‖g₁‖ + 1 :=
    ((Real.norm_eq_abs _).symm.trans_le (g.norm_coe_le_norm _)).trans hg.le
  have h2 : g (projIcc t₀ t₁ ht r) ^ 2 ≤ (‖g₁‖ + 1) ^ 2 :=
    sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (Shat r ^ c + g (projIcc t₀ t₁ ht r))]

/-- **Existence of a minimum contrast estimate** on a nonempty compact parameter space, for
`t₀ ≤ t₁`, a power `0 ≤ c`, a family jointly continuous on `Θ × [t₀, t₁]` and an estimate `Shat`
with `Shat ^ c` square integrable on `[t₀, t₁]`. -/
theorem exists_isMinOn_contrast [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    {S : Θ → ℝ → ℝ} {c t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hc : 0 ≤ c)
    (hS : ContinuousOn (uncurry S) (univ ×ˢ Icc t₀ t₁)) {Shat : ℝ → ℝ}
    (hShat : MemLp (fun r ↦ Shat r ^ c) 2 (volume.restrict (Icc t₀ t₁))) :
    ∃ θ, IsMinOn (contrast Shat S c t₀ t₁) univ θ := by
  obtain ⟨θ, -, hθ⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_contrast ht hc hS hShat).continuousOn
  exact ⟨θ, hθ⟩

/-- On a compact parameter space, for `t₀ ≤ t₁`, `0 ≤ c` and a family jointly continuous on
`Θ × [t₀, t₁]`, the contrasts of almost everywhere strongly measurable estimates `Shat n` that
converge uniformly on `[t₀, t₁]` to `S(θ₀, ·)` converge uniformly in `θ` to the contrast of
`S(θ₀, ·)`. -/
theorem tendstoUniformly_contrast [TopologicalSpace Θ] [CompactSpace Θ] {ι : Type*}
    {l : Filter ι} {S : Θ → ℝ → ℝ} {c t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hc : 0 ≤ c)
    (hS : ContinuousOn (uncurry S) (univ ×ˢ Icc t₀ t₁)) {θ₀ : Θ} {Shat : ι → ℝ → ℝ}
    (hShatm : ∀ n, AEStronglyMeasurable (Shat n) (volume.restrict (Icc t₀ t₁)))
    (hunif : TendstoUniformlyOn Shat (S θ₀) l (Icc t₀ t₁)) :
    TendstoUniformly (fun n ↦ contrast (Shat n) S c t₀ t₁) (contrast (S θ₀) S c t₀ t₁) l := by
  obtain ⟨M, hM⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn hS
  have hSM : ∀ θ, ∀ r ∈ Icc t₀ t₁, |S θ r| ≤ M := fun θ r hr ↦ hM (θ, r) ⟨mem_univ _, hr⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hSM θ₀ t₀ (left_mem_Icc.2 ht))
  have hpowM : ∀ x : ℝ, |x| ≤ M + 1 → |x ^ c| ≤ (M + 1) ^ c := fun x hx ↦
    (Real.abs_rpow_le_abs_rpow _ _).trans (Real.rpow_le_rpow (abs_nonneg _) hx hc)
  have hS1 : ∀ θ, ∀ r ∈ Icc t₀ t₁, S θ r ∈ Icc (-(M + 1)) (M + 1) := fun θ r hr ↦ by
    obtain ⟨h1, h2⟩ := abs_le.1 (hSM θ r hr)
    exact ⟨by linarith, by linarith⟩
  have hF : ∀ᶠ n in l, ∀ r ∈ Icc t₀ t₁, Shat n r ∈ Icc (-(M + 1)) (M + 1) :=
    (Metric.tendstoUniformlyOn_iff.1 hunif 1 one_pos).mono fun n hn r hr ↦ by
      obtain ⟨h1, h2⟩ := abs_lt.1 (Real.dist_eq _ _ ▸ hn r hr)
      obtain ⟨h3, h4⟩ := abs_le.1 (hSM θ₀ r hr)
      exact ⟨by linarith, by linarith⟩
  have hpow : TendstoUniformlyOn (fun n r ↦ Shat n r ^ c) (fun r ↦ S θ₀ r ^ c) l (Icc t₀ t₁) :=
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (Real.continuous_rpow_const hc).continuousOn).comp_tendstoUniformlyOn_eventually hF
      (hS1 θ₀) hunif
  set L := 2 * (2 * (M + 1) ^ c) * (t₁ - t₀)
  have hL : 0 ≤ L := by
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ M + 1) c
    have := sub_nonneg.2 ht
    positivity
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hF, Metric.tendstoUniformlyOn_iff.1 hpow (ε / (L + 1)) (by positivity)]
    with n hn hn' θ
  have hbound : ∀ x y : ℝ, |x| ≤ M + 1 → |y| ≤ M + 1 → |x ^ c - y ^ c| ≤ 2 * (M + 1) ^ c :=
    fun x y hx hy ↦ (abs_sub _ _).trans (by linarith [hpowM x hx, hpowM y hy])
  have hSm : ∀ θ, AEMeasurable (fun r ↦ S θ r ^ c) (volume.restrict (Icc t₀ t₁)) := fun θ ↦
    ((hS.uncurry_left θ (mem_univ _)).aemeasurable measurableSet_Icc).pow_const c
  have hsub : uIoc t₀ t₁ ⊆ Icc t₀ t₁ := uIoc_of_le ht ▸ Ioc_subset_Icc_self
  rw [Real.dist_eq, abs_sub_comm]
  refine (intervalIntegral.abs_integral_sq_sub_integral_sq_le (δ := ε / (L + 1))
    ((((hShatm n).aemeasurable.pow_const c).fun_sub (hSm θ)).aestronglyMeasurable.mono_set hsub)
    (((hSm θ₀).fun_sub (hSm θ)).aestronglyMeasurable.mono_set hsub)
    (fun r hr ↦ hbound _ _ (abs_le.2 (hn r (hsub hr))) (abs_le.2 (hS1 θ r (hsub hr))))
    (fun r hr ↦ hbound _ _ (abs_le.2 (hS1 θ₀ r (hsub hr))) (abs_le.2 (hS1 θ r (hsub hr))))
    fun r hr ↦ ?_).trans_lt ?_
  · rw [sub_sub_sub_cancel_right, ← Real.dist_eq, dist_comm]
    exact (hn' r (hsub hr)).le
  · rw [abs_of_nonneg (sub_nonneg.2 ht)]
    calc 2 * (2 * (M + 1) ^ c) * (ε / (L + 1)) * (t₁ - t₀) = L * ε / (L + 1) := by ring
      _ < ε := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [hL]

/-- For `t₀ < t₁` and `0 < c`, if `S(θ₀, ·)` and `S(θ, ·)` are continuous and nonnegative on
`[t₀, t₁]` and differ at a point of `[t₀, t₁]`, then the contrast of `S(θ₀, ·)` is positive at
`θ`. -/
theorem contrast_pos {S : Θ → ℝ → ℝ} {c t₀ t₁ : ℝ} (ht : t₀ < t₁) (hc : 0 < c) {θ₀ θ : Θ}
    (hθ₀ : ContinuousOn (S θ₀) (Icc t₀ t₁)) (hθ : ContinuousOn (S θ) (Icc t₀ t₁))
    (h0 : ∀ r ∈ Icc t₀ t₁, 0 ≤ S θ₀ r) (h1 : ∀ r ∈ Icc t₀ t₁, 0 ≤ S θ r)
    (hne : ∃ r ∈ Icc t₀ t₁, S θ r ≠ S θ₀ r) :
    0 < contrast (S θ₀) S c t₀ t₁ θ := by
  obtain ⟨r, hr, hne⟩ := hne
  have hpow : S θ₀ r ^ c - S θ r ^ c ≠ 0 := sub_ne_zero.2 fun h ↦
    hne (Real.rpow_left_injOn hc.ne' (h1 r hr) (h0 r hr) h.symm)
  exact intervalIntegral.integral_pos ht
    ((((Real.continuous_rpow_const hc.le).comp_continuousOn hθ₀).sub
      ((Real.continuous_rpow_const hc.le).comp_continuousOn hθ)).pow 2)
    (fun _ _ ↦ sq_nonneg _) ⟨r, hr, lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hpow).symm⟩

/-- The contrast is the integral of the squared difference of the powers over `Icc t₀ t₁`. -/
private theorem contrast_eq_setIntegral (Shat : ℝ → ℝ) (S : Θ → ℝ → ℝ) (c : ℝ) {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (θ : Θ) :
    contrast Shat S c t₀ t₁ θ = ∫ r in Icc t₀ t₁, (Shat r ^ c - S θ r ^ c) ^ 2 := by
  rw [contrast_def, intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]

/-- For `t₀ ≤ t₁` and summary functions whose powers are square integrable on `[t₀, t₁]`, the
contrast of `S(θ₀, ·)` at `θ` is at most twice the sum of the contrasts of `Shat` at `θ₀` and at
`θ`. -/
theorem contrast_le_two_mul_add {S : Θ → ℝ → ℝ} {c t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {Shat : ℝ → ℝ}
    {θ₀ θ : Θ} (hShat : MemLp (fun r ↦ Shat r ^ c) 2 (volume.restrict (Icc t₀ t₁)))
    (hθ₀ : MemLp (fun r ↦ S θ₀ r ^ c) 2 (volume.restrict (Icc t₀ t₁)))
    (hθ : MemLp (fun r ↦ S θ r ^ c) 2 (volume.restrict (Icc t₀ t₁))) :
    contrast (S θ₀) S c t₀ t₁ θ ≤
      2 * (contrast Shat S c t₀ t₁ θ₀ + contrast Shat S c t₀ t₁ θ) := by
  have hint : ∀ {f g : ℝ → ℝ}, MemLp f 2 (volume.restrict (Icc t₀ t₁)) →
      MemLp g 2 (volume.restrict (Icc t₀ t₁)) →
      IntegrableOn (fun r ↦ (f r - g r) ^ 2) (Icc t₀ t₁) := fun hf hg ↦ (hf.sub hg).integrable_sq
  have h₀ := hint hShat hθ₀
  have h₁ := hint hShat hθ
  simp only [contrast_eq_setIntegral _ _ _ ht]
  rw [← integral_add h₀ h₁, ← integral_const_mul]
  refine integral_mono (hint hθ₀ hθ) ((h₀.fun_add h₁).const_mul 2) fun r ↦ ?_
  nlinarith [sq_nonneg (Shat r ^ c - S θ₀ r ^ c + (Shat r ^ c - S θ r ^ c))]

/-- If `t₁ < t₀` and every sequence in `T` that satisfies a condition almost everywhere on the empty
interval `[t₀, t₁]` converges to `θ₀`, then every family eventually in `T` converges to `θ₀`. -/
private theorem tendsto_of_forall_seq_of_lt [TopologicalSpace Θ] {ι : Type*} {l : Filter ι}
    {S : Θ → ℝ → ℝ} {T : Set Θ} {t₀ t₁ : ℝ} (ht : t₁ < t₀) {θ₀ : Θ}
    (hsep : ∀ u : ℕ → Θ, (∀ n, u n ∈ T) →
      (∀ᵐ r ∂volume.restrict (Icc t₀ t₁), Tendsto (fun n ↦ S (u n) r) atTop (𝓝 (S θ₀ r))) →
      Tendsto u atTop (𝓝 θ₀)) {θhat : ι → Θ} (hθhat : ∀ᶠ n in l, θhat n ∈ T) :
    Tendsto θhat l (𝓝 θ₀) := by
  refine tendsto_iff_forall_eventually_mem.2 fun U hU ↦ ?_
  filter_upwards [hθhat] with n hn
  have h := hsep (fun _ ↦ θhat n) (fun _ ↦ hn) (by simp [Icc_eq_empty_of_lt ht])
  exact (h.eventually hU).exists.choose_spec

/-- **Consistency of minimum contrast estimates for mean square convergence**, over a set `T` of
parameters that need not be compact. For `0 < c`, let `S(θ, ·)`, `θ ∈ T`, be nonnegative on
`[t₀, t₁]` with `S(θ, ·)^c` square integrable there, and let `θ₀ ∈ T` be such that every sequence
`u` in `T` for which `S(u n, r)` tends to `S(θ₀, r)` at almost every `r ∈ [t₀, t₁]` converges to
`θ₀`. Let `Shat n ^ c` be eventually square integrable on `[t₀, t₁]`, with contrast at `θ₀` tending
to `0`. Then the minimisers over `T` of the contrasts of `Shat n` converge to `θ₀`. -/
theorem tendsto_minimumContrast_of_tendsto_contrast [TopologicalSpace Θ] {ι : Type*} {l : Filter ι}
    {S : Θ → ℝ → ℝ} {T : Set Θ} {c t₀ t₁ : ℝ} (hc : 0 < c)
    (hS : ∀ θ ∈ T, MemLp (fun r ↦ S θ r ^ c) 2 (volume.restrict (Icc t₀ t₁)))
    (hS0 : ∀ θ ∈ T, ∀ r ∈ Icc t₀ t₁, 0 ≤ S θ r) {θ₀ : Θ} (hθ₀ : θ₀ ∈ T)
    (hsep : ∀ u : ℕ → Θ, (∀ n, u n ∈ T) →
      (∀ᵐ r ∂volume.restrict (Icc t₀ t₁), Tendsto (fun n ↦ S (u n) r) atTop (𝓝 (S θ₀ r))) →
      Tendsto u atTop (𝓝 θ₀))
    {Shat : ι → ℝ → ℝ}
    (hShat : ∀ᶠ n in l, MemLp (fun r ↦ Shat n r ^ c) 2 (volume.restrict (Icc t₀ t₁)))
    (hlim : Tendsto (fun n ↦ contrast (Shat n) S c t₀ t₁ θ₀) l (𝓝 0)) {θhat : ι → Θ}
    (hθhat : ∀ᶠ n in l, θhat n ∈ T)
    (hmin : ∀ᶠ n in l, IsMinOn (contrast (Shat n) S c t₀ t₁) T (θhat n)) :
    Tendsto θhat l (𝓝 θ₀) := by
  rcases lt_or_ge t₁ t₀ with ht | ht
  · exact tendsto_of_forall_seq_of_lt ht hsep hθhat
  let D : T → ℝ := fun θ ↦ contrast (S θ₀) S c t₀ t₁ θ
  have hD : Tendsto (fun n ↦ contrast (S θ₀) S c t₀ t₁ (θhat n)) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n ↦ contrast_nonneg _ _ _ ht _) ?_
      (by simpa using hlim.const_mul 4)
    filter_upwards [hShat, hθhat, hmin] with n hn hmem hmn
    have h := contrast_le_two_mul_add ht hn (hS θ₀ hθ₀) (hS _ hmem)
    linarith [isMinOn_iff.1 hmn θ₀ hθ₀]
  -- it suffices that parameters in `T` with small contrast to `S(θ₀, ·)` are close to `θ₀`
  suffices h : Tendsto ((↑) : T → Θ) (comap D (𝓝 0)) (𝓝 θ₀) by
    refine tendsto_iff_forall_eventually_mem.2 fun U hU ↦ ?_
    obtain ⟨V, hV, hsub⟩ := h hU
    filter_upwards [hθhat, hD.eventually hV] with n hn hnv
    exact @hsub ⟨θhat n, hn⟩ hnv
  refine tendsto_of_seq_tendsto fun u hu ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hDu : Tendsto (fun k ↦ D (u (ns k))) atTop (𝓝 0) := (tendsto_comap_iff.1 hu).comp hns
  -- along a subsequence, `S(u n, ·)^c` converges to `S(θ₀, ·)^c` almost everywhere on `[t₀, t₁]`
  obtain ⟨ms, -, hms⟩ := exists_subseq_ae_tendsto_of_tendsto_integral_norm_sub_sq
    (μ := volume.restrict (Icc t₀ t₁)) (f := fun k r ↦ S (u (ns k)) r ^ c)
    (g := fun r ↦ S θ₀ r ^ c)
    (.of_forall fun k ↦ ((hS _ (u (ns k)).property).sub (hS θ₀ hθ₀)).integrable_norm_pow
      two_ne_zero) (hDu.congr fun k ↦ by
      simp only [D, contrast_eq_setIntegral _ _ _ ht, norm_sub_rev (S (u (ns k)) _ ^ c),
        Real.norm_eq_abs, sq_abs])
  refine ⟨ms, hsep _ (fun k ↦ (u (ns (ms k))).property) ?_⟩
  filter_upwards [hms, ae_restrict_mem measurableSet_Icc] with r hr hrI
  have h := ((Real.continuous_rpow_const (inv_nonneg.2 hc.le)).tendsto _).comp hr
  simpa only [comp_def, Real.rpow_rpow_inv (hS0 _ hθ₀ r hrI) hc.ne',
    Real.rpow_rpow_inv (hS0 _ (Subtype.property _) r hrI) hc.ne'] using h

/-- **Consistency of minimum contrast estimates for uniform convergence**, over a set `T` of
parameters that need not be compact. For `0 < c`, let `S(θ, ·)`, `θ ∈ T`, be nonnegative on
`[t₀, t₁]` with `S(θ, ·)^c` square integrable there, and let `θ₀ ∈ T` be such that every sequence
`u` in `T` for which `S(u n, r)` tends to `S(θ₀, r)` at almost every `r ∈ [t₀, t₁]` converges to
`θ₀`. Then along every filter the minimisers over `T` of the contrasts of almost everywhere strongly
measurable estimates converging uniformly on `[t₀, t₁]` to `S(θ₀, ·)` converge to `θ₀`. -/
theorem tendsto_minimumContrast_of_tendstoUniformlyOn [TopologicalSpace Θ] {ι : Type*}
    {l : Filter ι} {S : Θ → ℝ → ℝ} {T : Set Θ} {c t₀ t₁ : ℝ} (hc : 0 < c)
    (hS : ∀ θ ∈ T, MemLp (fun r ↦ S θ r ^ c) 2 (volume.restrict (Icc t₀ t₁)))
    (hS0 : ∀ θ ∈ T, ∀ r ∈ Icc t₀ t₁, 0 ≤ S θ r) {θ₀ : Θ} (hθ₀ : θ₀ ∈ T)
    (hsep : ∀ u : ℕ → Θ, (∀ n, u n ∈ T) →
      (∀ᵐ r ∂volume.restrict (Icc t₀ t₁), Tendsto (fun n ↦ S (u n) r) atTop (𝓝 (S θ₀ r))) →
      Tendsto u atTop (𝓝 θ₀))
    {Shat : ι → ℝ → ℝ}
    (hShatm : ∀ᶠ n in l, AEStronglyMeasurable (Shat n) (volume.restrict (Icc t₀ t₁)))
    (hunif : TendstoUniformlyOn Shat (S θ₀) l (Icc t₀ t₁)) {θhat : ι → Θ}
    (hθhat : ∀ᶠ n in l, θhat n ∈ T)
    (hmin : ∀ᶠ n in l, IsMinOn (contrast (Shat n) S c t₀ t₁) T (θhat n)) :
    Tendsto θhat l (𝓝 θ₀) := by
  rcases lt_or_ge t₁ t₀ with ht | ht
  · exact tendsto_of_forall_seq_of_lt ht hsep hθhat
  -- `|Shat n ^ c - S(θ₀, ·) ^ c| ≤ η G` eventually, where `G = 1 + S(θ₀, ·) ^ c` is
  -- square integrable
  have hG : MemLp (fun r ↦ 1 + S θ₀ r ^ c) 2 (volume.restrict (Icc t₀ t₁)) :=
    (memLp_const 1).add (hS θ₀ hθ₀)
  have hbound : ∀ η > 0, ∀ᶠ n in l, ∀ r ∈ Icc t₀ t₁,
      |Shat n r ^ c - S θ₀ r ^ c| ≤ η * (1 + S θ₀ r ^ c) := fun η hη ↦ by
    obtain ⟨ε, hε, h⟩ := Real.exists_pos_forall_abs_rpow_sub_rpow_le hc.le hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif ε hε] with n hn r hr
    refine h _ _ (hS0 θ₀ hθ₀ r hr) ?_
    rw [← Real.dist_eq, dist_comm]
    exact (hn r hr).le
  have hdiff : ∀ᶠ n in l, MemLp (fun r ↦ Shat n r ^ c - S θ₀ r ^ c) 2
      (volume.restrict (Icc t₀ t₁)) := by
    filter_upwards [hbound 1 one_pos, hShatm] with n hn hm
    refine (hG.const_mul 1).mono' ((hm.aemeasurable.pow_const c).aestronglyMeasurable.sub
      (hS θ₀ hθ₀).aestronglyMeasurable) (ae_restrict_of_forall_mem measurableSet_Icc hn)
  refine tendsto_minimumContrast_of_tendsto_contrast hc hS hS0 hθ₀ hsep ?_ ?_ hθhat hmin
  · filter_upwards [hdiff] with n hn
    exact (hn.add (hS θ₀ hθ₀)).ae_eq (.of_forall fun r ↦ sub_add_cancel _ _)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set J := ∫ r in Icc t₀ t₁, (1 + S θ₀ r ^ c) ^ 2
  have : 0 ≤ J := integral_nonneg fun _ ↦ sq_nonneg _
  filter_upwards [hdiff, hbound √(ε / (J + 1)) (by positivity)] with n hn hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (contrast_nonneg _ _ _ ht _),
    contrast_eq_setIntegral _ _ _ ht]
  calc ∫ r in Icc t₀ t₁, (Shat n r ^ c - S θ₀ r ^ c) ^ 2
      ≤ ∫ r in Icc t₀ t₁, ε / (J + 1) * (1 + S θ₀ r ^ c) ^ 2 := by
        refine setIntegral_mono_on hn.integrable_sq (hG.integrable_sq.const_mul _)
          measurableSet_Icc fun r hr ↦ ?_
        rw [← Real.sq_sqrt (by positivity : 0 ≤ ε / (J + 1)), ← mul_pow]
        exact sq_le_sq' (abs_le.1 (hn' r hr)).1 (abs_le.1 (hn' r hr)).2
    _ = ε * J / (J + 1) := by rw [integral_const_mul, div_mul_eq_mul_div]
    _ < ε := (div_lt_iff₀ (by positivity)).2 (by linarith)

/-- **Consistency of minimum contrast estimates**: on a compact parameter space,
for `t₀ < t₁`, `0 < c` and a family that is jointly continuous and nonnegative on
`Θ × [t₀, t₁]` and identifiable on `[t₀, t₁]`, along every filter the minimisers of the contrasts
of almost everywhere strongly measurable estimates converging uniformly on `[t₀, t₁]` to
`S(θ₀, ·)` converge to `θ₀`. -/
theorem tendsto_minimumContrast [TopologicalSpace Θ] [CompactSpace Θ] {ι : Type*}
    {l : Filter ι} {S : Θ → ℝ → ℝ} {c t₀ t₁ : ℝ} (ht : t₀ < t₁) (hc : 0 < c)
    (hS : ContinuousOn (uncurry S) (univ ×ˢ Icc t₀ t₁)) (hS0 : ∀ θ, ∀ r ∈ Icc t₀ t₁, 0 ≤ S θ r)
    {θ₀ : Θ} (hident : ∀ θ, (∀ r ∈ Icc t₀ t₁, S θ r = S θ₀ r) → θ = θ₀) {Shat : ι → ℝ → ℝ}
    (hShatm : ∀ n, AEStronglyMeasurable (Shat n) (volume.restrict (Icc t₀ t₁)))
    (hunif : TendstoUniformlyOn Shat (S θ₀) l (Icc t₀ t₁)) {θhat : ι → Θ}
    (hmin : ∀ n θ, contrast (Shat n) S c t₀ t₁ (θhat n) ≤ contrast (Shat n) S c t₀ t₁ θ) :
    Tendsto θhat l (𝓝 θ₀) := by
  have hθ : ∀ θ, ContinuousOn (S θ) (Icc t₀ t₁) := fun θ ↦ hS.uncurry_left θ (mem_univ _)
  refine tendsto_minimumContrast_of_tendstoUniformlyOn (T := univ) hc (fun θ _ ↦
    ((Real.continuous_rpow_const hc.le).comp_continuousOn (hθ θ)).memLp_restrict_Icc 2)
    (fun θ _ ↦ hS0 θ) (mem_univ θ₀) (fun u _ hu ↦ ?_)
    (.of_forall hShatm) hunif (.of_forall fun _ ↦ mem_univ _) (.of_forall fun n θ _ ↦ hmin n θ)
  -- a cluster point of `u` gives the same summary function as `θ₀`
  refine tendsto_nhds_of_unique_mapClusterPt fun θ hcl ↦ hident θ ?_
  refine Measure.eqOn_Icc_of_ae_eq volume ht.ne ?_ (hθ θ) (hθ θ₀)
  filter_upwards [hu, ae_restrict_mem measurableSet_Icc] with r hr hrI
  have hcont : Continuous fun θ ↦ S θ r :=
    continuousOn_univ.1 (hS.uncurry_right r hrI)
  exact eq_of_nhds_neBot
    ((hcl.continuousAt_comp hcont.continuousAt).neBot.mono (inf_le_inf_left _ hr))

/-- The check `Shat ≡ 1`, `S(θ, r) = θ`, `c = 1` on `[0, 1]` with `Θ = [0, 1]`: a minimum contrast
estimate exists. -/
example : ∃ θ : unitInterval,
    IsMinOn (contrast (fun _ ↦ 1) (fun (θ : unitInterval) _ ↦ (θ : ℝ)) 1 0 1) univ θ :=
  exists_isMinOn_contrast zero_le_one zero_le_one
    (by exact (continuous_subtypeVal.comp continuous_fst).continuousOn) (memLp_const _)

end Probability.SummaryStatistics

end TauCeti
