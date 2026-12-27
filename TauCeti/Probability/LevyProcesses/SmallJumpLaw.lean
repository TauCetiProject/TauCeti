/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.LevyProcesses.ShellSum
public import Mathlib.Probability.Moments.Covariance

import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.MomentTransfer
import TauCeti.Probability.PointProcess.Poisson.CompensatedLimit
import TauCeti.Probability.PointProcess.Poisson.Covariance

/-!
# The law of the compensated sum of small marks

Let `N` be a Poisson random measure on `ℝ≥0 × ℝ` of intensity `Leb ⊗ ν`, with
`∫_{|r| ≤ 1} r² dν < ∞`, and let `M_t = ∫_{(0,t] × {|r| ≤ 1}} r (N - Leb ⊗ ν)(ds, dr)` be the
compensated sum of its small marks (`TauCeti.Probability.compensatedSmallJumps`), the limit of the
shell sums `M^n_t` over the marks with `(n + 1)⁻¹ < |r| ≤ 1`. This file shows that at every time the
shell sums converge to `M_t` in `L²`, and computes the law of `M_t`: its characteristic function is
`exp (t ∫_{|r| ≤ 1} (e^{iur} - 1 - iur) dν)`, its mean is `0`, and
`Cov (M_s, M_t) = min s t · ∫_{|r| ≤ 1} r² dν`.

When `ν` is the Lévy measure of a Lévy–Khintchine triplet, the law of `M_t` has `t` times the
triplet `(0, 0, ν|_{|r| ≤ 1})`. In the Lévy–Itô decomposition, this is the contribution of the small
jumps to the law of the process.

## Main results

All are stated for a Poisson random measure of intensity `Leb ⊗ ν`.

* `TauCeti.Probability.IsPoissonRandomMeasure.tendsto_eLpNorm_compensatedShellSum_sub`:
  `M^n_t → M_t` in `L²`.
* `TauCeti.Probability.IsPoissonRandomMeasure.memLp_two_compensatedSmallJumps` and
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_compensatedSmallJumps`: `M_t` is square
  integrable and centred.
* `TauCeti.Probability.IsPoissonRandomMeasure.covariance_compensatedSmallJumps`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_compensatedSmallJumps_sq` and
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_compensatedSmallJumps_sub_sq`: the
  covariances, and the second moments of `M_t` and of the increments.
* `TauCeti.Probability.IsPoissonRandomMeasure.charFun_map_compensatedSmallJumps`: the characteristic
  function of `M_t`.
* `TauCeti.Probability.IsPoissonRandomMeasure.hasLevyTriplet_map_compensatedSmallJumps`: the
  Lévy–Khintchine triplet of the law of `M_t`.

## References

* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2,
  Corollaries 9.10 and 9.11 and the proof of Theorem 9.12.
-/

public section

open Function MeasureTheory ProbabilityTheory Filter Set Complex
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × ℝ)}
  {ν : Measure ℝ}

/-- The mark of the points in the window `(0, t]` with mark in the shell `S_n`, extended by `0`. -/
private noncomputable def shellMark (t : ℝ≥0) (n : ℕ) : ℝ≥0 × ℝ → ℝ :=
  (Ioc 0 t ×ˢ smallJumpShell n).indicator Prod.snd

/-- The mark of the points in the window `(0, t]` with mark of size at most `1`, extended by `0`. -/
private noncomputable def smallMark (t : ℝ≥0) : ℝ≥0 × ℝ → ℝ :=
  (Ioc 0 t ×ˢ {r : ℝ | |r| ≤ 1}).indicator Prod.snd

private theorem measurableSet_abs_le_one : MeasurableSet {r : ℝ | |r| ≤ 1} :=
  measurableSet_le measurable_norm measurable_const

private theorem measurableSet_window (t : ℝ≥0) (n : ℕ) :
    MeasurableSet (Ioc 0 t ×ˢ smallJumpShell n) :=
  measurableSet_Ioc.prod (measurableSet_smallJumpShell n)

variable [SFinite ν]

/-- The product of two of the functions `smallMark` integrates to `min s t ∫_{|r| ≤ 1} r² dν`. -/
private theorem integral_smallMark_mul (s t : ℝ≥0) :
    ∫ p, smallMark s p * smallMark t p ∂(nnvolume.prod ν) =
      (min s t : ℝ≥0) * ∫ r in {r : ℝ | |r| ≤ 1}, r ^ 2 ∂ν := by
  have hprod : (fun p ↦ smallMark s p * smallMark t p) =
      (Ioc 0 (min s t) ×ˢ {r : ℝ | |r| ≤ 1}).indicator fun p ↦ p.2 ^ 2 := by
    ext p
    simp only [smallMark, indicator_apply, mem_prod, mem_Ioc, le_min_iff]
    by_cases h : 0 < p.1 <;> by_cases hs : p.1 ≤ s <;> by_cases ht : p.1 ≤ t <;>
      by_cases hr : |p.2| ≤ 1 <;> simp [h, hs, ht, hr, sq]
  rw [hprod, integral_indicator (measurableSet_Ioc.prod measurableSet_abs_le_one),
    Measure.setIntegral_nnvolume_prod_Ioc_fun_snd ν (fun r ↦ r ^ 2), tsub_zero, smul_eq_mul]

omit [MeasurableSpace Ω] in
/-- The shell sum is the compensated integral of `shellMark`. -/
private theorem compensatedShellSum_eq (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    compensatedShellSum N ν n t ω =
      ∫ p, shellMark t n p ∂N ω - ∫ p, shellMark t n p ∂(nnvolume.prod ν) := by
  rw [compensatedShellSum_def, shellMark, integral_indicator (measurableSet_window t n),
    integral_indicator (measurableSet_window t n),
    Measure.setIntegral_nnvolume_prod_Ioc_fun_snd ν (fun r ↦ r), tsub_zero, smul_eq_mul]

private theorem memLp_two_smallMark
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    MemLp (smallMark t) 2 (nnvolume.prod ν) := by
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) := ⟨by simp⟩
  have hsq : MemLp (fun r : ℝ ↦ r) 2 (ν.restrict {r | |r| ≤ 1}) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
      ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
        (ae_of_all _ fun r ↦ sq_nonneg r)).1 hν.ne)
  rw [smallMark, memLp_indicator_iff_restrict
    (measurableSet_Ioc.prod measurableSet_abs_le_one).nullMeasurableSet, ← Measure.prod_restrict]
  exact hsq.comp_snd _

private theorem memLp_two_shellMark
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) (n : ℕ) :
    MemLp (shellMark t n) 2 (nnvolume.prod ν) := by
  have h := (memLp_two_smallMark hν t).indicator (measurableSet_window t n).nullMeasurableSet
  rwa [smallMark, indicator_indicator, inter_eq_left.2
    (prod_mono subset_rfl (smallJumpShell_subset n))] at h

private theorem integrable_shellMark
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) (n : ℕ) :
    Integrable (shellMark t n) (nnvolume.prod ν) :=
  (integrable_indicator_iff (measurableSet_window t n)).2
    (integrableOn_snd_Ioc_prod_smallJumpShell (measure_smallJumpShell_lt_top hν n) t)

private theorem tendsto_eLpNorm_shellMark_sub
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    Tendsto (fun n ↦ eLpNorm (shellMark t n - smallMark t) 2 (nnvolume.prod ν)) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) ENNReal.ofNat_ne_top
    (.of_forall fun n ↦ (memLp_two_shellMark hν t n).aestronglyMeasurable)
    (memLp_two_smallMark hν t) (.of_forall fun n ↦ ae_of_all _ fun p ↦ ?_)
    (ae_of_all _ fun p ↦ ?_)
  · by_cases hp : p ∈ Ioc 0 t ×ˢ smallJumpShell n
    · simp [shellMark, smallMark, indicator_of_mem hp,
        indicator_of_mem (prod_mono subset_rfl (smallJumpShell_subset n) hp)]
    · simp [shellMark, indicator_of_notMem hp]
  · classical
    by_cases hp : p.2 = 0
    · simp [shellMark, smallMark, indicator_apply, hp]
    refine tendsto_const_nhds.congr' ?_
    by_cases hp1 : |p.2| ≤ 1
    · obtain ⟨n, hn⟩ := mem_iUnion.1 (iUnion_smallJumpShell.ge ⟨hp, hp1⟩)
      filter_upwards [eventually_ge_atTop n] with m hm
      have hpm : p.2 ∈ smallJumpShell m := monotone_smallJumpShell hm hn
      simp only [shellMark, smallMark, indicator_apply, mem_prod, hpm, mem_ofPred_eq, hp1]
    · simp [shellMark, smallMark, hp1]

/-- At every time, the shell sums converge to `M_t` almost surely. -/
private theorem IsPoissonRandomMeasure.ae_tendsto_compensatedShellSum
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ compensatedShellSum N ν n t ω) atTop
      (𝓝 (compensatedSmallJumps N ν t ω)) := by
  have hsub : ⋃ n, Ioc 0 t ×ˢ smallJumpShell n ⊆ Ioc 0 t ×ˢ {r : ℝ | |r| ≤ 1} :=
    iUnion_subset fun n ↦ prod_mono subset_rfl (smallJumpShell_subset n)
  have hmem : MemLp Prod.snd 2 ((nnvolume.prod ν).restrict (⋃ n, Ioc 0 t ×ˢ smallJumpShell n)) :=
    ((memLp_indicator_iff_restrict
      (measurableSet_Ioc.prod measurableSet_abs_le_one).nullMeasurableSet).1
        (memLp_two_smallMark hν t)).mono_measure (Measure.restrict_mono_set _ hsub)
  filter_upwards [hN.ae_exists_tendsto_setIntegral_sub_setIntegral (measurableSet_window t)
    (fun _ _ h ↦ prod_mono subset_rfl (monotone_smallJumpShell h))
    (fun n ↦ integrableOn_snd_Ioc_prod_smallJumpShell (measure_smallJumpShell_lt_top hν n) t)
    hmem] with ω hω
  refine TauCeti.Probability.tendsto_compensatedShellSum ?_
  simpa only [compensatedShellSum_eq, shellMark, integral_indicator (measurableSet_window t _)]
    using hω

/-- **The shell sums converge to the compensated sum of the small marks in `L²`.** -/
theorem IsPoissonRandomMeasure.tendsto_eLpNorm_compensatedShellSum_sub
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    Tendsto (fun n ↦ eLpNorm (compensatedShellSum N ν n t - compensatedSmallJumps N ν t) 2 P)
      atTop (𝓝 0) := by
  have h := hN.tendsto_eLpNorm_integral_sub_integral_sub (integrable_shellMark hν t)
    (memLp_two_shellMark hν t) (tendsto_eLpNorm_shellMark_sub hν t)
    (Y := compensatedSmallJumps N ν t)
  simp only [← compensatedShellSum_eq] at h
  exact h (hN.ae_tendsto_compensatedShellSum hν t)

/-- The compensated sum of the small marks is square integrable at every time. -/
theorem IsPoissonRandomMeasure.memLp_two_compensatedSmallJumps
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    MemLp (compensatedSmallJumps N ν t) 2 P := by
  have := hN.isProbabilityMeasure
  refine memLp_of_tendsto_eLpNorm_sub two_ne_zero (.of_forall fun n ↦ ?_)
    (hN.tendsto_eLpNorm_compensatedShellSum_sub hν t)
  rw [funext (compensatedShellSum_eq n t)]
  exact (hN.memLp_two_integral (integrable_shellMark hν t n) (memLp_two_shellMark hν t n)).sub
    (memLp_const _)

/-- **The compensated sum of the small marks is centred**: `E M_t = 0`. -/
theorem IsPoissonRandomMeasure.integral_compensatedSmallJumps
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    ∫ ω, compensatedSmallJumps N ν t ω ∂P = 0 := by
  refine hN.integral_eq_zero_of_tendsto_eLpNorm (l := atTop) (integrable_shellMark hν t)
    (memLp_two_shellMark hν t) ?_
  simpa only [← compensatedShellSum_eq] using hN.tendsto_eLpNorm_compensatedShellSum_sub hν t

/-- **The covariances of the compensated sum of the small marks**:
`Cov (M_s, M_t) = min s t · ∫_{|r| ≤ 1} r² dν`. -/
theorem IsPoissonRandomMeasure.covariance_compensatedSmallJumps
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (s t : ℝ≥0) :
    cov[compensatedSmallJumps N ν s, compensatedSmallJumps N ν t; P] =
      (min s t : ℝ≥0) * ∫ r in {r : ℝ | |r| ≤ 1}, r ^ 2 ∂ν := by
  have hlim (t : ℝ≥0) := hN.tendsto_eLpNorm_compensatedShellSum_sub hν t
  simp only [funext (compensatedShellSum_eq _ _)] at hlim
  simp only [covariance, hN.integral_compensatedSmallJumps hν, sub_zero]
  rw [hN.integral_mul_eq_of_tendsto_eLpNorm (integrable_shellMark hν s) (memLp_two_shellMark hν s)
    (integrable_shellMark hν t) (memLp_two_shellMark hν t) (tendsto_eLpNorm_shellMark_sub hν s)
    (tendsto_eLpNorm_shellMark_sub hν t) (hlim s) (hlim t), integral_smallMark_mul]

/-- **The second moment of the compensated sum of the small marks**:
`E M_t² = t ∫_{|r| ≤ 1} r² dν`. -/
theorem IsPoissonRandomMeasure.integral_compensatedSmallJumps_sq
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    ∫ ω, compensatedSmallJumps N ν t ω ^ 2 ∂P = t * ∫ r in {r : ℝ | |r| ≤ 1}, r ^ 2 ∂ν := by
  simpa [covariance, hN.integral_compensatedSmallJumps hν, sq] using
    hN.covariance_compensatedSmallJumps hν t t

/-- **The second moments of the increments**: `E (M_t - M_s)² = |t - s| ∫_{|r| ≤ 1} r² dν`. In
particular `M` is continuous in `L²`. -/
theorem IsPoissonRandomMeasure.integral_compensatedSmallJumps_sub_sq
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (s t : ℝ≥0) :
    ∫ ω, (compensatedSmallJumps N ν t ω - compensatedSmallJumps N ν s ω) ^ 2 ∂P =
      |(t : ℝ) - s| * ∫ r in {r : ℝ | |r| ≤ 1}, r ^ 2 ∂ν := by
  have hs := hN.memLp_two_compensatedSmallJumps hν s
  have ht := hN.memLp_two_compensatedSmallJumps hν t
  have hst := hN.covariance_compensatedSmallJumps hν s t
  simp only [covariance, hN.integral_compensatedSmallJumps hν, sub_zero] at hst
  have hmul : Integrable (fun ω ↦ 2 * (compensatedSmallJumps N ν s ω *
      compensatedSmallJumps N ν t ω)) P := (hs.integrable_mul ht).const_mul 2
  have hexp (ω : Ω) : (compensatedSmallJumps N ν t ω - compensatedSmallJumps N ν s ω) ^ 2 =
      compensatedSmallJumps N ν t ω ^ 2 + compensatedSmallJumps N ν s ω ^ 2 -
        2 * (compensatedSmallJumps N ν s ω * compensatedSmallJumps N ν t ω) := by ring
  have hadd : Integrable (fun ω ↦ compensatedSmallJumps N ν t ω ^ 2 +
      compensatedSmallJumps N ν s ω ^ 2) P := ht.integrable_sq.add hs.integrable_sq
  simp_rw [hexp]
  rw [integral_sub hadd hmul,
    integral_add ht.integrable_sq hs.integrable_sq, integral_const_mul, hst,
    hN.integral_compensatedSmallJumps_sq hν, hN.integral_compensatedSmallJumps_sq hν]
  rcases le_total s t with h | h
  · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]
    ring
  · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 h))]
    ring

/-- **The characteristic function of the compensated sum of the small marks**:
`E e^{iuM_t} = exp (t ∫_{|r| ≤ 1} (e^{iur} - 1 - iur) dν)`. -/
theorem IsPoissonRandomMeasure.charFun_map_compensatedSmallJumps
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) (u : ℝ) :
    charFun (P.map (compensatedSmallJumps N ν t)) u =
      cexp ((t : ℂ) *
        ∫ r in {r : ℝ | |r| ≤ 1}, (cexp ((u * r : ℝ) * I) - 1 - (u * r : ℝ) * I) ∂ν) := by
  have := hN.isProbabilityMeasure
  exact tendsto_nhds_unique ((tendstoInDistribution_of_ae_tendsto
    (fun n ↦ (measurable_compensatedShellSum hN.measurable ν n t).aemeasurable)
    (measurable_compensatedSmallJumps hN.measurable ν t).aemeasurable
    (hN.ae_tendsto_compensatedShellSum hν t)).tendsto_charFun u)
    (hN.tendsto_charFun_map_compensatedShellSum hν t u)

/-- **The Lévy–Khintchine triplet of the compensated sum of the small marks.** If `ν` is the Lévy
measure of a triplet, then the law of `M_t` has `t` times the triplet `(0, 0, ν|_{|r| ≤ 1})`. The
truncation of the triplet at `|r| ≤ 1` is what makes the drift vanish. -/
theorem IsPoissonRandomMeasure.hasLevyTriplet_map_compensatedSmallJumps {T : LevyTriplet}
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod T.levyMeasure)) (t : ℝ≥0) :
    HasLevyTriplet (P.map (compensatedSmallJumps N T.levyMeasure t))
      (t • T.jumpPart.restrict {r : ℝ | |r| ≤ 1}) := hasLevyTriplet_iff.2 fun u ↦ by
  rw [hN.charFun_map_compensatedSmallJumps T.setLIntegral_sq_lt_top, LevyTriplet.exponent_smul,
    ← LevyTriplet.jumpPart_restrict, LevyTriplet.exponent_jumpPart,
    LevyTriplet.restrict_levyMeasure]
  congr 2
  refine setIntegral_congr_fun measurableSet_abs_le_one fun r hr ↦ ?_
  simp [levyIntegrand_def, Real.truncate_of_abs_le hr]

end TauCeti.Probability
