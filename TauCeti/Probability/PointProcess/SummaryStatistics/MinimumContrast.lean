/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UnitInterval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Statistics.Estimation.MinContrast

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
* `TauCeti.Probability.SummaryStatistics.tendsto_minimumContrast`: on a compact pseudometric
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
  rw [Real.dist_eq, abs_sub_comm]
  refine (intervalIntegral.abs_integral_sq_sub_integral_sq_le (δ := ε / (L + 1)) ht
    (((hShatm n).aemeasurable.pow_const c).fun_sub (hSm θ)).aestronglyMeasurable
    ((hSm θ₀).fun_sub (hSm θ)).aestronglyMeasurable
    (fun r hr ↦ hbound _ _ (abs_le.2 (hn r hr)) (abs_le.2 (hS1 θ r hr)))
    (fun r hr ↦ hbound _ _ (abs_le.2 (hS1 θ₀ r hr)) (abs_le.2 (hS1 θ r hr)))
    fun r hr ↦ ?_).trans_lt ?_
  · rw [sub_sub_sub_cancel_right, ← Real.dist_eq, dist_comm]
    exact (hn' r hr).le
  · calc 2 * (2 * (M + 1) ^ c) * (ε / (L + 1)) * (t₁ - t₀) = L * ε / (L + 1) := by ring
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

/-- **Consistency of minimum contrast estimates**: on a compact pseudometric parameter space,
for `t₀ < t₁`, `0 < c` and a family that is jointly continuous and nonnegative on
`Θ × [t₀, t₁]` and identifiable on `[t₀, t₁]`, along every filter the minimisers of the contrasts
of almost everywhere strongly measurable estimates converging uniformly on `[t₀, t₁]` to
`S(θ₀, ·)` converge to `θ₀`. -/
theorem tendsto_minimumContrast [PseudoMetricSpace Θ] [CompactSpace Θ] {ι : Type*}
    {l : Filter ι} {S : Θ → ℝ → ℝ} {c t₀ t₁ : ℝ} (ht : t₀ < t₁) (hc : 0 < c)
    (hS : ContinuousOn (uncurry S) (univ ×ˢ Icc t₀ t₁)) (hS0 : ∀ θ, ∀ r ∈ Icc t₀ t₁, 0 ≤ S θ r)
    {θ₀ : Θ} (hident : ∀ θ, (∀ r ∈ Icc t₀ t₁, S θ r = S θ₀ r) → θ = θ₀) {Shat : ι → ℝ → ℝ}
    (hShatm : ∀ n, AEStronglyMeasurable (Shat n) (volume.restrict (Icc t₀ t₁)))
    (hunif : TendstoUniformlyOn Shat (S θ₀) l (Icc t₀ t₁)) {θhat : ι → Θ}
    (hmin : ∀ n θ, contrast (Shat n) S c t₀ t₁ (θhat n) ≤ contrast (Shat n) S c t₀ t₁ θ) :
    Tendsto θhat l (𝓝 θ₀) := by
  set K := contrast (S θ₀) S c t₀ t₁
  have hθ₀ := hS.uncurry_left θ₀ (mem_univ _)
  have hU := tendstoUniformly_contrast ht.le hc.le hS hShatm hunif
  have hθ₀c := (Real.continuous_rpow_const hc.le).comp_continuousOn hθ₀
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ₀c
  have hKc : UniformContinuous K := CompactSpace.uniformContinuous_of_continuous <|
    continuous_contrast ht.le hc.le hS <| MemLp.of_bound
      (hθ₀c.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_mem measurableSet_Icc).mono hC)
  -- the conditions of `tendstoInMeasure_of_isMinContrast` for the Dirac law at `()`
  have hsub : ∀ α ∈ (univ : Set Θ), α ≠ θ₀ → ∀ ε > 0, Tendsto (fun n ↦ Measure.dirac ()
      {_ω : Unit | contrast (Shat n) S c t₀ t₁ α - contrast (Shat n) S c t₀ t₁ θ₀ ≤ K α - ε})
      l (𝓝 0) := by
    intro α _ _ ε hε
    have hlim := (hU.tendsto_at α).sub (hU.tendsto_at θ₀)
    rw [contrast_self, sub_zero] at hlim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually (lt_mem_nhds (sub_lt_self _ hε))] with n hn
    exact (measure_mono_null (t := ∅) (fun _ hω ↦ (hn.not_ge hω).elim) measure_empty).symm
  have hmod : ∀ δ > 0, ∃ ρ > 0, Tendsto (fun n ↦ Measure.dirac () {_ω : Unit | ∃ α ∈ univ,
      ∃ α' ∈ univ, dist α α' < ρ ∧
        δ ≤ |contrast (Shat n) S c t₀ t₁ α - contrast (Shat n) S c t₀ t₁ α'|}) l (𝓝 0) := by
    intro δ hδ
    obtain ⟨ρ, hρ, hKρ⟩ := Metric.uniformContinuous_iff.1 hKc (δ / 3) (by positivity)
    refine ⟨ρ, hρ, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Metric.tendstoUniformly_iff.1 hU (δ / 3) (by positivity)] with n hn
    refine (measure_mono_null (t := ∅) (fun _ hω ↦ ?_) measure_empty).symm
    obtain ⟨α, -, α', -, hd, hδ'⟩ := hω
    have h1 := abs_sub_lt_iff.1 (Real.dist_eq _ _ ▸ hn α)
    have h2 := abs_sub_lt_iff.1 (Real.dist_eq _ _ ▸ hn α')
    have h3 := abs_sub_lt_iff.1 (Real.dist_eq _ _ ▸ hKρ hd)
    exact hδ'.not_gt (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
  have key := tendstoInMeasure_of_isMinContrast (μ := Measure.dirac ()) isCompact_univ
    (fun n θ (_ : Unit) ↦ contrast (Shat n) S c t₀ t₁ θ) K
    (fun θ _ hθ ↦ contrast_pos ht hc hθ₀ (hS.uncurry_left θ (mem_univ _)) (hS0 θ₀) (hS0 θ)
      (by by_contra! h; exact hθ (hident θ h))) hsub hmod (fun n _ ↦ θhat n)
    fun n ↦ Eventually.of_forall fun _ ↦ ⟨mem_univ _, hmin n θ₀⟩
  rw [tendstoInMeasure_iff_dist] at key
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [(key ε hε).eventually (gt_mem_nhds zero_lt_one)] with n hn
  by_contra! h
  have h1 : Measure.dirac () {_x : Unit | ε ≤ dist (θhat n) θ₀} = 1 :=
    Measure.dirac_apply_of_mem h
  exact absurd h1 hn.ne

/-- The check `Shat ≡ 1`, `S(θ, r) = θ`, `c = 1` on `[0, 1]` with `Θ = [0, 1]`: a minimum contrast
estimate exists. -/
example : ∃ θ : unitInterval,
    IsMinOn (contrast (fun _ ↦ 1) (fun (θ : unitInterval) _ ↦ (θ : ℝ)) 1 0 1) univ θ :=
  exists_isMinOn_contrast zero_le_one zero_le_one
    (by exact (continuous_subtypeVal.comp continuous_fst).continuousOn) (memLp_const _)

end Probability.SummaryStatistics

end TauCeti
