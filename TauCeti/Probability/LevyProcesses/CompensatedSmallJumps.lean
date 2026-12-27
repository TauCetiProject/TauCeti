/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.LevyProcesses.ShellSum
public import TauCeti.Probability.RandomMeasure.Filtration
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.Probability.LevyProcesses.LargeJumpSum
import TauCeti.Probability.LevyProcesses.Limit
import TauCeti.Probability.Martingale.MaximalInequality.TwoParameter
import TauCeti.Probability.PointProcess.Poisson.Covariance
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.PointProcess.Poisson.Martingale
import TauCeti.Topology.Order.Cadlag.UniformLimit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Order

/-!
# The compensated sum of the small marks converges uniformly on bounded time intervals

Let `N` be a Poisson random measure on `ℝ≥0 × ℝ` of intensity `Leb ⊗ ν`, with `ν` s-finite and
`∫_{|r| ≤ 1} r² dν < ∞`, and let

`M^n_t = ∫_{(0,t] × S_n} r N(ds, dr) - t ∫_{S_n} r ν(dr)`, `S_n = {r : (n + 1)⁻¹ < |r| ≤ 1}`,

be its shell sums (`TauCeti.Probability.compensatedShellSum`). Almost surely `M^n` converges, as
`n → ∞`, uniformly on every bounded time interval, and the limit, the compensated sum of the small
marks `M` (`TauCeti.Probability.compensatedSmallJumps`), has càdlàg paths. In the Lévy–Itô
decomposition `M` is the part of a Lévy process made of its jumps of size at most `1`. These jumps
need not be summable, so `M` is in general not a sum of jumps with a separate compensator, and its
path regularity comes from the uniform convergence. So does the Lévy property: every shell sum is a
Lévy process, and almost sure locally uniform limits of Lévy processes are Lévy processes.

The whole sequence converges, not only a subsequence. The shell sums are martingales in the time
`t` and, at every time at once, in the index `n`, since the shell `S_{n+1} \ S_n` contributes an
independent centred term. As the compensated Poisson integral is an `L²` isometry, the shell sums
at a fixed time form a Cauchy sequence in `L²`, and Doob's inequality in both parameters
(`TauCeti.ae_uniformCauchySeqOn_Iic_of_tendsto_eLpNorm`) gives uniform convergence.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.martingale_compensatedShellSum_time` and
  `TauCeti.Probability.IsPoissonRandomMeasure.martingale_compensatedShellSum_shell`: the shell sums
  are martingales in time and in the index of the shell.
* `TauCeti.Probability.IsPoissonRandomMeasure.tendsto_iSup_eLpNorm_compensatedShellSum_sub`: the
  shell sums at a fixed time are Cauchy in `L²`.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_tendstoUniformlyOn_compensatedShellSum`: almost
  surely the shell sums converge to `M` uniformly on every bounded time interval.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_isCadlag_compensatedSmallJumps`: almost every path
  of `M` is càdlàg.
* `TauCeti.Probability.IsPoissonRandomMeasure.isLevyProcess_compensatedSmallJumps`: `M` is a Lévy
  process.

## References

* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2,
  Corollary 9.10 and the proof of Theorem 9.12.
* J. L. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités de
  Saint-Flour, Lecture Notes in Mathematics 307, Springer, 1973; translated with notes by
  P. Ouwehand as *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, Section 3.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × ℝ)}
  {ν : Measure ℝ} [SFinite ν]

/-! ### The martingale properties -/

omit [MeasurableSpace Ω] in
/-- The shell sum is the integral of the marks over `(0, t] × S_n` against `N`, compensated by
the integral against the intensity `Leb ⊗ ν`. -/
private theorem compensatedShellSum_eq_sub_setIntegral (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    compensatedShellSum N ν n t ω = ∫ p in Ioc 0 t ×ˢ smallJumpShell n, p.2 ∂N ω -
      ∫ p in Ioc 0 t ×ˢ smallJumpShell n, p.2 ∂(nnvolume.prod ν) := by
  rw [compensatedShellSum_def, Measure.setIntegral_nnvolume_prod_Ioc_fun_snd ν (fun r ↦ r),
    tsub_zero, smul_eq_mul]

/-- The shell sums `M^{n i}_{t i}` form a martingale when the windows `(0, t i] × S_{n i}` are cut
out of one measurable set `D` by an increasing family of measurable sets `B i`. -/
private theorem IsPoissonRandomMeasure.martingale_compensatedShellSum_of_inter_eq {ι : Type*}
    [Preorder ι] (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) {B : ι → Set (ℝ≥0 × ℝ)}
    (hB : ∀ i, MeasurableSet (B i)) (hmono : Monotone B) {D : Set (ℝ≥0 × ℝ)}
    (hD : MeasurableSet D) {n : ι → ℕ} {t : ι → ℝ≥0}
    (hBD : ∀ i, B i ∩ D = Ioc 0 (t i) ×ˢ smallJumpShell (n i))
    (hn : ∀ i, ν (smallJumpShell (n i)) < ∞) :
    Martingale (fun i ↦ compensatedShellSum N ν (n i) (t i))
      (restrictFiltration N hN.measurable B hB hmono) P := by
  have h := hN.martingale_setIntegral_sub_setIntegral hB hmono
    (measurable_snd.stronglyMeasurable.indicator hD) fun i ↦ by
      rw [integrableOn_indicator_iff hD.nullMeasurableSet, inter_comm, hBD]
      exact integrableOn_snd_Ioc_prod_smallJumpShell (hn i) (t i)
  simp only [setIntegral_indicator hD, hBD, ← compensatedShellSum_eq_sub_setIntegral] at h
  exact h

/-- **The shell sums are martingales in time.** For a Poisson random measure `N` of intensity
`Leb ⊗ ν` and a shell `S_n` of finite `ν`-measure, `t ↦ M^n_t` is a martingale for the filtration
generated by the points of `N` up to time `t`, which does not depend on `n`. -/
theorem IsPoissonRandomMeasure.martingale_compensatedShellSum_time
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) {n : ℕ} (hn : ν (smallJumpShell n) < ∞) :
    Martingale (compensatedShellSum N ν n)
      (restrictFiltration N hN.measurable (fun t : ℝ≥0 ↦ Ioc 0 t ×ˢ (univ : Set ℝ))
        (fun _ ↦ measurableSet_Ioc.prod .univ)
        fun _ _ h ↦ prod_mono (Ioc_subset_Ioc_right h) subset_rfl) P :=
  hN.martingale_compensatedShellSum_of_inter_eq _ _
    (MeasurableSet.univ.prod (measurableSet_smallJumpShell n))
    (fun t ↦ by rw [prod_inter_prod, inter_univ, univ_inter]) fun _ ↦ hn

/-- **The shell sums are martingales in the index of the shell.** For a Poisson random measure `N`
of intensity `Leb ⊗ ν` whose shells all have finite `ν`-measure, `n ↦ M^n_t` is, for every time
`t`, a martingale for the filtration generated by the points of `N` with marks in `S_n`, which
does not depend on `t`. -/
theorem IsPoissonRandomMeasure.martingale_compensatedShellSum_shell
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hν : ∀ n, ν (smallJumpShell n) < ∞)
    (t : ℝ≥0) :
    Martingale (fun n ↦ compensatedShellSum N ν n t)
      (restrictFiltration N hN.measurable (fun n ↦ (univ : Set ℝ≥0) ×ˢ smallJumpShell n)
        (fun n ↦ MeasurableSet.univ.prod (measurableSet_smallJumpShell n))
        fun _ _ h ↦ prod_mono subset_rfl (monotone_smallJumpShell h)) P :=
  hN.martingale_compensatedShellSum_of_inter_eq _ _
    (measurableSet_Ioc.prod (MeasurableSet.univ (α := ℝ)))
    (fun n ↦ by rw [prod_inter_prod, inter_univ, univ_inter]) hν

/-! ### The shell sums at a fixed time are Cauchy in `L²` -/

/-- The marks of size at most `1` of the points with times in `(0, t]` are square integrable
against `Leb ⊗ ν` when `∫_{|r| ≤ 1} r² dν < ∞`. -/
private theorem memLp_two_indicator_snd
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    MemLp ((Ioc 0 t ×ˢ {r : ℝ | |r| ≤ 1}).indicator Prod.snd) 2 (nnvolume.prod ν) := by
  have hC : MeasurableSet {r : ℝ | |r| ≤ 1} := measurableSet_le measurable_norm measurable_const
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) := ⟨by simp⟩
  have hsq : MemLp (fun r : ℝ ↦ r) 2 (ν.restrict {r | |r| ≤ 1}) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
      ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
        (ae_of_all _ fun r ↦ sq_nonneg r)).1 hν.ne)
  rw [memLp_indicator_iff_restrict (measurableSet_Ioc.prod hC).nullMeasurableSet,
    ← Measure.prod_restrict]
  exact hsq.comp_snd _

/-- For `m ≤ n`, the `L²` distance between the shell sums `M^m_t` and `M^n_t` is at most the
`L²(Leb ⊗ ν)` norm of the marks of size at most `1` off the shell `S_m`. -/
private theorem IsPoissonRandomMeasure.eLpNorm_compensatedShellSum_sub_le
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) {m n : ℕ}
    (hmn : m ≤ n) :
    eLpNorm (compensatedShellSum N ν n t - compensatedShellSum N ν m t) 2 P ≤
      eLpNorm ((Ioc 0 t ×ˢ smallJumpShell m).indicator Prod.snd -
        (Ioc 0 t ×ˢ {r : ℝ | |r| ≤ 1}).indicator Prod.snd) 2 (nnvolume.prod ν) := by
  have hA (k : ℕ) : MeasurableSet (Ioc 0 t ×ˢ smallJumpShell k) :=
    measurableSet_Ioc.prod (measurableSet_smallJumpShell k)
  set g : ℕ → ℝ≥0 × ℝ → ℝ := fun k ↦ (Ioc 0 t ×ˢ smallJumpShell k).indicator Prod.snd with hg
  have hg₁ (k : ℕ) : Integrable (g k) (nnvolume.prod ν) :=
    (integrable_indicator_iff (hA k)).2
      (integrableOn_snd_Ioc_prod_smallJumpShell (measure_smallJumpShell_lt_top hν k) t)
  have hg₂ (k : ℕ) : MemLp (g k) 2 (nnvolume.prod ν) := by
    have h := (memLp_two_indicator_snd hν t).indicator (hA k).nullMeasurableSet
    rwa [indicator_indicator, inter_eq_left.2 (prod_mono subset_rfl (smallJumpShell_subset k))] at h
  -- The difference of the shell sums is the compensated integral of `g n - g m`.
  have hsub : compensatedShellSum N ν n t - compensatedShellSum N ν m t =ᵐ[P]
      fun ω ↦ ∫ p, (g n - g m) p ∂N ω - ∫ p, (g n - g m) p ∂(nnvolume.prod ν) := by
    filter_upwards [hN.ae_integrable (hg₁ n), hN.ae_integrable (hg₁ m)] with ω hn hm
    rw [integral_sub' hn hm, integral_sub' (hg₁ n) (hg₁ m), Pi.sub_apply,
      compensatedShellSum_eq_sub_setIntegral, compensatedShellSum_eq_sub_setIntegral]
    simp only [hg, integral_indicator (hA _)]
    ring
  rw [eLpNorm_congr_ae hsub,
    hN.eLpNorm_two_integral_sub_integral ((hg₁ n).sub (hg₁ m)) ((hg₂ n).sub (hg₂ m))]
  refine eLpNorm_mono ((hg₂ n).sub (hg₂ m)).aestronglyMeasurable fun p ↦ ?_
  have hmn' : Ioc 0 t ×ˢ smallJumpShell m ⊆ Ioc 0 t ×ˢ smallJumpShell n :=
    prod_mono subset_rfl (monotone_smallJumpShell hmn)
  have hsub' (k : ℕ) : Ioc 0 t ×ˢ smallJumpShell k ⊆ Ioc 0 t ×ˢ {r : ℝ | |r| ≤ 1} :=
    prod_mono subset_rfl (smallJumpShell_subset k)
  by_cases hm : p ∈ Ioc 0 t ×ˢ smallJumpShell m
  · simp [hg, indicator_of_mem hm, indicator_of_mem (hmn' hm), indicator_of_mem (hsub' m hm)]
  · simp only [hg, Pi.sub_apply, indicator_of_notMem hm, sub_zero, zero_sub, norm_neg]
    exact norm_indicator_le_of_subset (hsub' n) _ _

/-- **The shell sums at a fixed time are Cauchy in `L²`.** For a Poisson random measure `N` of
intensity `Leb ⊗ ν` with `∫_{|r| ≤ 1} r² dν < ∞`, the `L²` distances `‖M^n_t - M^m_t‖₂`, `n ≥ m`,
tend to `0` uniformly in `n` as `m → ∞`. -/
theorem IsPoissonRandomMeasure.tendsto_iSup_eLpNorm_compensatedShellSum_sub
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) (t : ℝ≥0) :
    Tendsto (fun m ↦ ⨆ n ≥ m,
      eLpNorm (compensatedShellSum N ν n t - compensatedShellSum N ν m t) 2 P) atTop (𝓝 0) := by
  have hsub (k : ℕ) : Ioc 0 t ×ˢ smallJumpShell k ⊆ Ioc 0 t ×ˢ {r : ℝ | |r| ≤ 1} :=
    prod_mono subset_rfl (smallJumpShell_subset k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) ENNReal.ofNat_ne_top (.of_forall fun m ↦
      (measurable_snd.indicator
        (measurableSet_Ioc.prod (measurableSet_smallJumpShell m))).aestronglyMeasurable)
      (memLp_two_indicator_snd hν t) (.of_forall fun m ↦ ae_of_all _ fun p ↦ ?_)
      (ae_of_all _ fun p ↦ ?_)) (fun _ ↦ zero_le)
    fun m ↦ iSup₂_le fun n hn ↦ hN.eLpNorm_compensatedShellSum_sub_le hν t hn
  · by_cases hp : p ∈ Ioc 0 t ×ˢ smallJumpShell m
    · simp [indicator_of_mem hp, indicator_of_mem (hsub m hp)]
    · simp [indicator_of_notMem hp]
  · have hmono : Monotone fun m ↦ Ioc 0 t ×ˢ smallJumpShell m :=
      fun _ _ h ↦ prod_mono subset_rfl (monotone_smallJumpShell h)
    -- The union of the shells misses only the mark `0`, which contributes nothing.
    have hlim : (⋃ m, Ioc 0 t ×ˢ smallJumpShell m).indicator Prod.snd p =
        (Ioc 0 t ×ˢ {r : ℝ | |r| ≤ 1}).indicator Prod.snd p := by
      rw [← prod_iUnion, iUnion_smallJumpShell]
      by_cases h0 : p.2 = 0 <;> simp [indicator_apply, h0]
    exact hlim ▸ (hmono.tendsto_indicator _ Prod.snd p).mono_right (pure_le_nhds _)

/-! ### Uniform convergence -/

/-- Almost every path of a shell sum of a Poisson random measure of intensity `Leb ⊗ ν` is càdlàg,
when the shell has finite `ν`-measure. -/
theorem IsPoissonRandomMeasure.ae_isCadlag_compensatedShellSum
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) {n : ℕ} (hn : ν (smallJumpShell n) < ∞) :
    ∀ᵐ ω ∂P, IsCadlag fun t ↦ compensatedShellSum N ν n t ω := by
  filter_upwards [hN.ae_isCadlag_setIntegral_Ioc_prod (f := fun r ↦ r) measurable_id
    (measurableSet_smallJumpShell n) hn] with ω hω
  simp only [compensatedShellSum_def]
  exact hω.sub (NNReal.continuous_coe.mul continuous_const).isCadlag

/-- **The compensated sum of the small marks converges uniformly on bounded time intervals.** For
a Poisson random measure `N` of intensity `Leb ⊗ ν` with `∫_{|r| ≤ 1} r² dν < ∞`, almost surely
the shell sums `M^n` converge to `M` uniformly on every interval `[0, T]`. -/
theorem IsPoissonRandomMeasure.ae_tendstoUniformlyOn_compensatedShellSum
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t ↦ compensatedShellSum N ν n t ω)
      (fun t ↦ compensatedSmallJumps N ν t ω) atTop (Iic T) := by
  have := hN.isProbabilityMeasure
  have hfin := measure_smallJumpShell_lt_top hν
  have hCauchy (k : ℕ) : ∀ᵐ ω ∂P,
      UniformCauchySeqOn (fun n t ↦ compensatedShellSum N ν n t ω) atTop (Iic (k : ℝ≥0)) :=
    ae_uniformCauchySeqOn_Iic_of_tendsto_eLpNorm
      (fun n ↦ hN.martingale_compensatedShellSum_time (hfin n))
      (fun t _ ↦ hN.martingale_compensatedShellSum_shell hfin t)
      (fun n ↦ (hN.ae_isCadlag_compensatedShellSum (hfin n)).mono fun _ h t _ ↦
        h.isRightContinuous t)
      ENNReal.one_lt_two ENNReal.ofNat_ne_top
      (hN.tendsto_iSup_eLpNorm_compensatedShellSum_sub hν k)
  filter_upwards [ae_all_iff.2 hCauchy] with ω hω T
  obtain ⟨k, hk⟩ := exists_nat_ge T
  exact ((hω k).tendstoUniformlyOn_of_tendsto fun t ht ↦ tendsto_compensatedShellSum
    (cauchySeq_tendsto_of_complete ((hω k).cauchySeq ht))).mono (Iic_subset_Iic.2 hk)

/-- **The compensated sum of the small marks has càdlàg paths**, almost surely, for a Poisson
random measure of intensity `Leb ⊗ ν` with `∫_{|r| ≤ 1} r² dν < ∞`. -/
theorem IsPoissonRandomMeasure.ae_isCadlag_compensatedSmallJumps
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) :
    ∀ᵐ ω ∂P, IsCadlag fun t ↦ compensatedSmallJumps N ν t ω := by
  filter_upwards [hN.ae_tendstoUniformlyOn_compensatedShellSum hν, ae_all_iff.2 fun n ↦
    hN.ae_isCadlag_compensatedShellSum (measure_smallJumpShell_lt_top hν n)] with ω hω hc
  exact (tendstoLocallyUniformly_of_forall_tendstoUniformlyOn_Iic hω).isCadlag (.of_forall hc)

/-- **The compensated sum of the small marks is a Lévy process.** For a Poisson random measure `N`
of intensity `Leb ⊗ ν` with `∫_{|r| ≤ 1} r² dν < ∞`, the limit `M` of the shell sums is a Lévy
process. The marks of size at most `1` need not be summable. -/
theorem IsPoissonRandomMeasure.isLevyProcess_compensatedSmallJumps
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hν : ∫⁻ r in {r : ℝ | |r| ≤ 1}, ENNReal.ofReal (r ^ 2) ∂ν < ∞) :
    IsLevyProcess (compensatedSmallJumps N ν) P :=
  .of_ae_tendstoLocallyUniformly
    (fun n ↦ hN.isLevyProcess_compensatedShellSum (measure_smallJumpShell_lt_top hν n))
    (measurable_compensatedSmallJumps hN.measurable ν)
    ((hN.ae_tendstoUniformlyOn_compensatedShellSum hν).mono fun _ ↦
      tendstoLocallyUniformly_of_forall_tendstoUniformlyOn_Iic)

end TauCeti.Probability
