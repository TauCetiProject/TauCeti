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
import TauCeti.MeasureTheory.Function.LpSeminorm.MomentTransfer
import TauCeti.Probability.LevyProcesses.CompensatedSmallJumps
import TauCeti.Probability.PointProcess.Poisson.CompensatedLimit
import TauCeti.Probability.PointProcess.Poisson.Covariance

/-!
# The law of the compensated sum of small marks

Let `N` be a Poisson random measure on `ℝ≥0 × ℝ` of intensity `Leb ⊗ ν`, with `ν` s-finite and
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

All are stated for a Poisson random measure of intensity `Leb ⊗ ν`, with `ν` as above.

* `TauCeti.Probability.IsPoissonRandomMeasure.ae_compensatedSmallJumps_eq_zero`: if `ν` gives no
  mass to the marks `r ≠ 0` with `|r| ≤ 1`, then almost surely `M_t = 0` for all `t`.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_tendsto_compensatedShellSum`: at every time `t`,
  `M^n_t → M_t` almost surely.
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

private theorem measurableSet_abs_le_one : MeasurableSet {r : ℝ | |r| ≤ 1} :=
  measurableSet_le measurable_norm measurable_const

variable [SFinite ν]

/-- **No small marks.** If `ν` gives no mass to the marks `r ≠ 0` with `|r| ≤ 1`, then almost surely
the compensated sum of the small marks vanishes at all times. The mass of `ν` at `0` may be
infinite. -/
theorem IsPoissonRandomMeasure.ae_compensatedSmallJumps_eq_zero
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : ∀ᵐ r ∂ν, |r| ≤ 1 → r = 0) :
    ∀ᵐ ω ∂P, ∀ t, compensatedSmallJumps N ν t ω = 0 := by
  have hshell (n : ℕ) : ν (smallJumpShell n) = 0 := by
    refine measure_mono_null (fun r hr ↦ mem_ofPred.2 fun h ↦ ?_) (ae_iff.1 hν)
    obtain ⟨hr1, hr2⟩ := mem_smallJumpShell.1 hr
    exact abs_pos.1 ((by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹).trans hr1) (h hr2)
  filter_upwards [ae_all_iff.2 fun n ↦ hN.ae_eq_zero (A := univ ×ˢ smallJumpShell n)
    (by simp [Measure.prod_prod, hshell n])] with ω hω t
  refine compensatedSmallJumps_eq_of_tendsto (tendsto_const_nhds.congr fun n ↦ ?_)
  rw [compensatedShellSum_def, setIntegral_measure_zero _ (hshell n), setIntegral_measure_zero _
    (measure_mono_null (prod_mono_left (subset_univ _)) (hω n)), mul_zero, sub_zero]

/-- The product of the marks of size at most `1` in the windows `(0, s]` and `(0, t]` integrates to
`min s t ∫_{|r| ≤ 1} r² dν`. -/
private theorem integral_indicator_snd_mul_indicator_snd (s t : ℝ≥0) :
    ∫ p, (Ioc 0 s ×ˢ {r : ℝ | |r| ≤ 1}).indicator Prod.snd p *
        (Ioc 0 t ×ˢ {r : ℝ | |r| ≤ 1}).indicator Prod.snd p ∂(nnvolume.prod ν) =
      (min s t : ℝ≥0) * ∫ r in {r : ℝ | |r| ≤ 1}, r ^ 2 ∂ν := by
  have hprod : (fun p : ℝ≥0 × ℝ ↦ (Ioc 0 s ×ˢ {r : ℝ | |r| ≤ 1}).indicator Prod.snd p *
      (Ioc 0 t ×ˢ {r : ℝ | |r| ≤ 1}).indicator Prod.snd p) =
      (Ioc 0 (min s t) ×ˢ {r : ℝ | |r| ≤ 1}).indicator fun p ↦ p.2 ^ 2 := by
    ext p
    simp only [← inter_indicator_mul, prod_inter_prod, Ioc_inter_Ioc, inter_self,
      max_self, sq]
  rw [hprod, integral_indicator (measurableSet_Ioc.prod measurableSet_abs_le_one),
    Measure.setIntegral_nnvolume_prod_Ioc_fun_snd ν (fun r ↦ r ^ 2), tsub_zero, smul_eq_mul]

/-- **At every time, the shell sums converge almost surely to the compensated sum of the small
marks.** -/
theorem IsPoissonRandomMeasure.ae_tendsto_compensatedShellSum
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ compensatedShellSum N ν n t ω) atTop
      (𝓝 (compensatedSmallJumps N ν t ω)) := by
  filter_upwards [hN.ae_tendstoUniformlyOn_compensatedShellSum hν] with ω hω
  exact (hω t).tendsto_at self_mem_Iic

/-- **The shell sums converge to the compensated sum of the small marks in `L²`.** -/
theorem IsPoissonRandomMeasure.tendsto_eLpNorm_compensatedShellSum_sub
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    Tendsto (fun n ↦ eLpNorm (compensatedShellSum N ν n t - compensatedSmallJumps N ν t) 2 P)
      atTop (𝓝 0) := by
  have h := hN.tendsto_eLpNorm_integral_sub_integral_sub
    (.of_forall fun n ↦
      integrable_indicator_snd_Ioc_prod_smallJumpShell (measure_smallJumpShell_lt_top hν n) t)
    (tendsto_eLpNorm_indicator_snd_Ioc_prod_smallJumpShell_sub hν t)
    (Y := compensatedSmallJumps N ν t)
  simp only [← compensatedShellSum_eq_integral_indicator_sub] at h
  exact h (hN.ae_tendsto_compensatedShellSum hν t)

/-- The compensated sum of the small marks is square integrable at every time. -/
theorem IsPoissonRandomMeasure.memLp_two_compensatedSmallJumps
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    MemLp (compensatedSmallJumps N ν t) 2 P := by
  have := hN.isProbabilityMeasure
  refine memLp_of_tendsto_eLpNorm_sub two_ne_zero (.of_forall fun n ↦ ?_)
    (hN.tendsto_eLpNorm_compensatedShellSum_sub hν t)
  rw [funext (compensatedShellSum_eq_integral_indicator_sub n t)]
  exact (hN.memLp_two_integral
    (integrable_indicator_snd_Ioc_prod_smallJumpShell (measure_smallJumpShell_lt_top hν n) t)
    (memLp_two_indicator_snd_Ioc_prod_smallJumpShell hν n t)).sub (memLp_const _)

/-- **The compensated sum of the small marks is centred**: `E M_t = 0`. -/
theorem IsPoissonRandomMeasure.integral_compensatedSmallJumps
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    ∫ ω, compensatedSmallJumps N ν t ω ∂P = 0 := by
  refine hN.integral_eq_zero_of_tendsto_eLpNorm (l := atTop) one_le_two
    (.of_forall fun n ↦
      integrable_indicator_snd_Ioc_prod_smallJumpShell (measure_smallJumpShell_lt_top hν n) t) ?_
  simpa only [← compensatedShellSum_eq_integral_indicator_sub] using
    hN.tendsto_eLpNorm_compensatedShellSum_sub hν t

/-- **The covariances of the compensated sum of the small marks**:
`Cov (M_s, M_t) = min s t · ∫_{|r| ≤ 1} r² dν`. -/
theorem IsPoissonRandomMeasure.covariance_compensatedSmallJumps
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (s t : ℝ≥0) :
    cov[compensatedSmallJumps N ν s, compensatedSmallJumps N ν t; P] =
      (min s t : ℝ≥0) * ∫ r in {r : ℝ | |r| ≤ 1}, r ^ 2 ∂ν := by
  have hlim (t : ℝ≥0) := hN.tendsto_eLpNorm_compensatedShellSum_sub hν t
  simp only [funext (compensatedShellSum_eq_integral_indicator_sub _ _)] at hlim
  simp only [covariance, hN.integral_compensatedSmallJumps hν, sub_zero]
  have hg₁ (t : ℝ≥0) (n : ℕ) :=
    integrable_indicator_snd_Ioc_prod_smallJumpShell (measure_smallJumpShell_lt_top hν n) t
  have hg₂ (t : ℝ≥0) (n : ℕ) := memLp_two_indicator_snd_Ioc_prod_smallJumpShell hν n t
  rw [hN.integral_mul_eq_of_tendsto_eLpNorm (.of_forall (hg₁ s)) (.of_forall (hg₂ s))
    (.of_forall (hg₁ t)) (.of_forall (hg₂ t))
    (tendsto_eLpNorm_indicator_snd_Ioc_prod_smallJumpShell_sub hν s)
    (tendsto_eLpNorm_indicator_snd_Ioc_prod_smallJumpShell_sub hν t) (hlim s) (hlim t),
    integral_indicator_snd_mul_indicator_snd]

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
  have := hN.isProbabilityMeasure
  have hs := hN.memLp_two_compensatedSmallJumps hν s
  have ht := hN.memLp_two_compensatedSmallJumps hν t
  have hcov := covariance_sub_sub ht hs ht hs
  simp only [hN.covariance_compensatedSmallJumps hν, min_self] at hcov
  simp only [covariance, Pi.sub_apply,
    integral_sub (ht.integrable one_le_two) (hs.integrable one_le_two),
    hN.integral_compensatedSmallJumps hν, sub_zero, ← sq] at hcov
  rw [hcov, min_comm t s]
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
drift is `0` because the compensator of the marks with `|r| ≤ 1` is exactly the truncation term of
the Lévy–Khintchine formula on these marks. -/
theorem IsPoissonRandomMeasure.hasLevyTriplet_map_compensatedSmallJumps {T : LevyTriplet}
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod T.levyMeasure)) (t : ℝ≥0) :
    HasLevyTriplet (P.map (compensatedSmallJumps N T.levyMeasure t))
      (t • (T.restrict {r : ℝ | |r| ≤ 1}).jumpPart) := hasLevyTriplet_iff.2 fun u ↦ by
  rw [hN.charFun_map_compensatedSmallJumps T.setLIntegral_sq_lt_top, LevyTriplet.exponent_smul,
    LevyTriplet.exponent_jumpPart, LevyTriplet.restrict_levyMeasure]
  congr 2
  refine setIntegral_congr_fun measurableSet_abs_le_one fun r hr ↦ ?_
  simp [levyIntegrand_def, Real.truncate_of_abs_le hr]

end TauCeti.Probability
