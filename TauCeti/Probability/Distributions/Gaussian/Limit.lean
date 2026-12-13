/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.CharFun

/-!
# Limits of Gaussian laws

Gaussian laws are closed under limits. If the characteristic functions of real Gaussian laws
`N(mₙ, vₙ)` converge pointwise to the characteristic function of a measure `μ`, then the means
`mₙ` and the variances `vₙ` converge, and `μ` is the Gaussian law with the limit parameters
(`ProbabilityTheory.exists_tendsto_and_eq_gaussianReal_of_tendsto_charFun`). Degenerate laws are
allowed throughout: a limit of variances may be `0`, and then `μ` is a Dirac mass.

Consequently an almost sure limit of random vectors with Gaussian laws has a Gaussian law
(`ProbabilityTheory.hasGaussianLaw_of_ae_tendsto`), and an almost sure limit, index by index, of
Gaussian processes is a Gaussian process (`ProbabilityTheory.isGaussianProcess_of_ae_tendsto`). No
moment assumption is made on the limit. This is how sums of Gaussian series, such as random power
series with independent Gaussian coefficients, are shown to be Gaussian processes.

## Implementation notes

The variances are recovered from the modulus `exp (-vₙ u² / 2)` of the characteristic functions
at a point `u ≠ 0` where the limit does not vanish. Dividing out this factor, `exp (i u mₙ)`
converges for every `u`; averaging over `u ∈ [0, a]` for small `a` bounds the means, and the limit
of the characteristic functions identifies every cluster point of `(mₙ)` as the mean of `μ`.

## References

* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, §26 (characteristic functions).
-/

public section

open MeasureTheory Filter Topology Complex
open scoped NNReal Interval

namespace ProbabilityTheory

variable {ι : Type*} {l : Filter ι}

/-- The average of `u ↦ exp (i u x)` over `[0, a]` is small when `x` is large:
`‖∫ u in 0..a, exp (i u x)‖ ≤ 2 / |x|` for `x ≠ 0`. -/
private lemma norm_intervalIntegral_cexp_mul_I_le {x : ℝ} (hx : x ≠ 0) (a : ℝ) :
    ‖∫ u in (0 : ℝ)..a, cexp (u * x * I)‖ ≤ 2 / |x| := by
  have hc : (x : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hx) I_ne_zero
  have h := integral_exp_mul_complex (a := 0) (b := a) hc
  simp_rw [show ∀ u : ℝ, (u : ℂ) * x * I = x * I * u from fun u ↦ by ring, h]
  rw [norm_div, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  gcongr
  calc ‖cexp (x * I * a) - cexp (x * I * (0 : ℝ))‖
      ≤ ‖cexp (x * I * a)‖ + ‖cexp (x * I * (0 : ℝ))‖ := norm_sub_le _ _
    _ = 2 := by
      rw [show (x : ℂ) * I * a = ((x * a : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I]
      norm_num

/-- If `exp (i u mₙ)` converges for every `u` to a limit `ψ u` with `ψ` continuous and
`ψ 0 = 1`, then the sequence `mₙ` is eventually bounded. -/
private lemma exists_eventually_abs_le_of_tendsto_cexp [l.IsCountablyGenerated] {m : ι → ℝ}
    {ψ : ℝ → ℂ} (hψ : Continuous ψ) (hψ0 : ψ 0 = 1)
    (h : ∀ u : ℝ, Tendsto (fun n ↦ cexp (u * m n * I)) l (𝓝 (ψ u))) :
    ∃ R, ∀ᶠ n in l, |m n| ≤ R := by
  -- Choose `a > 0` with `‖ψ u - 1‖ ≤ 1 / 2` on `[0, a]`.
  obtain ⟨δ, hδ, hψδ⟩ := Metric.continuousAt_iff.1 (hψ.continuousAt (x := 0)) (1 / 2) (by norm_num)
  set a := δ / 2 with ha
  have ha0 : 0 < a := by positivity
  have hψa : ∀ u ∈ Ι (0 : ℝ) a, ‖ψ u - 1‖ ≤ 1 / 2 := by
    intro u hu
    rw [Set.uIoc_of_le ha0.le] at hu
    have hu' : dist u 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
      linarith [hu.2]
    simpa [hψ0, dist_eq_norm] using (hψδ hu').le
  -- The average of `ψ` over `[0, a]` has norm at least `a / 2`.
  have hJ : a / 2 ≤ ‖∫ u in (0 : ℝ)..a, ψ u‖ := by
    have hsub : ‖(∫ u in (0 : ℝ)..a, ψ u) - a‖ ≤ 1 / 2 * a := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hψa
      rw [intervalIntegral.integral_sub (hψ.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, real_smul, mul_one] at h1
      rwa [abs_of_pos ha0] at h1
    have := norm_sub_norm_le (a : ℂ) (∫ u in (0 : ℝ)..a, ψ u)
    rw [norm_sub_rev, norm_real, Real.norm_eq_abs, abs_of_pos ha0] at this
    linarith
  -- The averages of `u ↦ exp (i u mₙ)` converge to the average of `ψ`.
  have hI : Tendsto (fun n ↦ ∫ u in (0 : ℝ)..a, cexp (u * m n * I)) l
      (𝓝 (∫ u in (0 : ℝ)..a, ψ u)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
      (Eventually.of_forall fun n ↦ (by fun_prop : Continuous fun u : ℝ ↦
        cexp (u * m n * I)).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun u _ ↦ by
        rw [show (u : ℂ) * m n * I = ((u * m n : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I])
      intervalIntegrable_const (Eventually.of_forall fun u _ ↦ h u)
  have hev : ∀ᶠ n in l, a / 4 < ‖∫ u in (0 : ℝ)..a, cexp (u * m n * I)‖ :=
    hI.norm.eventually (lt_mem_nhds (by linarith))
  refine ⟨8 / a, hev.mono fun n hn ↦ ?_⟩
  rcases eq_or_ne (m n) 0 with h0 | h0
  · rw [h0, abs_zero]
    positivity
  · have hle := (hn.trans_le (norm_intervalIntegral_cexp_mul_I_le h0 a))
    have hpos : 0 < |m n| := abs_pos.2 h0
    rw [lt_div_iff₀ hpos] at hle
    rw [le_div_iff₀ ha0]
    linarith

/-- If `exp (i u mₙ)` converges to `ψ u`, then `ψ u = exp (i u m')` for every cluster point `m'`
of `(mₙ)`. -/
private lemma eq_cexp_of_mapClusterPt {m : ι → ℝ} {ψ : ℝ → ℂ} {m' : ℝ}
    (h : ∀ u : ℝ, Tendsto (fun n ↦ cexp (u * m n * I)) l (𝓝 (ψ u))) (hm' : MapClusterPt m' l m)
    (u : ℝ) : ψ u = cexp (u * m' * I) :=
  (eq_of_nhds_neBot <| (hm'.tendsto_comp
    ((by fun_prop : Continuous fun x : ℝ ↦ cexp (u * x * I)).tendsto m')).neBot.mono
      (inf_le_inf_left _ (h u))).symm

/-- If the characteristic functions of `N(mₙ, vₙ)` converge at a point `u₀ ≠ 0` to a nonzero
limit `z`, then the variances `vₙ` converge, to `-2 log ‖z‖ / u₀²`. -/
private lemma tendsto_variance_of_tendsto_charFun_gaussianReal {m : ι → ℝ} {v : ι → ℝ≥0}
    {u₀ : ℝ} {z : ℂ} (hu₀ : u₀ ≠ 0) (hz : z ≠ 0)
    (h : Tendsto (fun n ↦ charFun (gaussianReal (m n) (v n)) u₀) l (𝓝 z)) :
    Tendsto (fun n ↦ (v n : ℝ)) l (𝓝 (-2 * Real.log ‖z‖ / u₀ ^ 2)) := by
  have hv_eq : ∀ n, (v n : ℝ) =
      -2 * Real.log ‖charFun (gaussianReal (m n) (v n)) u₀‖ / u₀ ^ 2 := fun n ↦ by
    rw [TauCeti.Probability.norm_charFun_gaussianReal, Real.log_exp]
    field_simp
  simp_rw [hv_eq]
  exact ((h.norm.log (norm_ne_zero_iff.2 hz)).const_mul (-2)).div_const _

/-- **Limits of real Gaussian laws are Gaussian.** If the characteristic functions of the real
Gaussian laws `N(mₙ, vₙ)` converge pointwise to the characteristic function of a measure `μ` on
`ℝ`, then the means and the variances converge, and `μ` is the Gaussian law with the limit mean and
the limit variance. The limit variance may be `0`, in which case `μ` is a Dirac mass. -/
theorem exists_tendsto_and_eq_gaussianReal_of_tendsto_charFun [l.NeBot] [l.IsCountablyGenerated]
    {μ : Measure ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (h : ∀ u : ℝ, Tendsto (fun n ↦ charFun (gaussianReal (m n) (v n)) u) l (𝓝 (charFun μ u))) :
    ∃ m₀ : ℝ, ∃ v₀ : ℝ≥0, Tendsto m l (𝓝 m₀) ∧ Tendsto v l (𝓝 v₀) ∧
      μ = gaussianReal m₀ v₀ := by
  -- `μ` is a probability measure: its characteristic function is `1` at `0`.
  have hμ0 : charFun μ 0 = 1 := tendsto_nhds_unique (h 0) (by simp)
  have : IsProbabilityMeasure μ := by
    rw [charFun_zero, ofReal_eq_one, measureReal_def,
      ENNReal.toReal_eq_one_iff] at hμ0
    exact ⟨hμ0⟩
  -- A point `u₀ ≠ 0` where the limit characteristic function does not vanish.
  obtain ⟨u₀, hu₀, hφu₀⟩ : ∃ u₀ : ℝ, u₀ ≠ 0 ∧ charFun μ u₀ ≠ 0 := by
    have hne : ∀ᶠ u in 𝓝[≠] (0 : ℝ), charFun μ u ≠ 0 :=
      nhdsWithin_le_nhds (continuous_charFun.continuousAt.eventually_ne (by simp [hμ0]))
    obtain ⟨u, hu, hu'⟩ := (hne.and self_mem_nhdsWithin).exists
    exact ⟨u, hu', hu⟩
  -- The variances converge, read off from the modulus at `u₀`.
  set V := -2 * Real.log ‖charFun μ u₀‖ / u₀ ^ 2
  have hvV : Tendsto (fun n ↦ (v n : ℝ)) l (𝓝 V) :=
    tendsto_variance_of_tendsto_charFun_gaussianReal hu₀ hφu₀ (h u₀)
  have hV : 0 ≤ V := ge_of_tendsto' hvV fun n ↦ (v n).coe_nonneg
  have hv : Tendsto v l (𝓝 V.toNNReal) :=
    NNReal.tendsto_coe.1 (by rwa [Real.coe_toNNReal _ hV])
  -- Dividing out the modulus, `exp (i u mₙ)` converges to `ψ u` for every `u`.
  set ψ : ℝ → ℂ := fun u ↦ charFun μ u * cexp (V * u ^ 2 / 2)
  have hψ : ∀ u : ℝ, Tendsto (fun n ↦ cexp (u * m n * I)) l (𝓝 (ψ u)) := by
    intro u
    have hconv : Tendsto (fun n ↦ cexp ((v n : ℝ) * u ^ 2 / 2)) l (𝓝 (cexp (V * u ^ 2 / 2))) :=
      (continuous_exp.tendsto _).comp
        (((continuous_ofReal.tendsto _).comp hvV).mul_const _ |>.div_const _)
    refine ((h u).mul hconv).congr fun n ↦ ?_
    rw [charFun_gaussianReal, ← exp_add]
    ring_nf
  have hψc : Continuous ψ := by fun_prop
  -- Every cluster point `m'` of the means satisfies `μ = N(m', v₀)`.
  have hcluster : ∀ m', MapClusterPt m' l m → μ = gaussianReal m' V.toNNReal := by
    intro m' hm'
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    have hψu := eq_cexp_of_mapClusterPt hψ hm' u
    have hφ : charFun μ u = ψ u * cexp (-(V * u ^ 2 / 2)) := by
      simp only [ψ, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    rw [hφ, hψu, charFun_gaussianReal, ← exp_add, Real.coe_toNNReal _ hV]
    ring_nf
  -- The means are eventually bounded, and all their cluster points equal the mean of `μ`.
  obtain ⟨R, hR⟩ := exists_eventually_abs_le_of_tendsto_cexp hψc
    (by simp [ψ, hμ0]) hψ
  have hm : Tendsto m l (𝓝 (∫ x, x ∂μ)) := by
    refine (isCompact_Icc (a := -R) (b := R)).tendsto_nhds_of_unique_mapClusterPt
      (hR.mono fun n hn ↦ abs_le.1 hn) fun m' _ hm' ↦ ?_
    rw [hcluster m' hm', integral_id_gaussianReal]
  exact ⟨_, _, hm, hv, hcluster _ (ClusterPt.of_le_nhds hm)⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Almost sure limits of Gaussian random vectors are Gaussian.** If random vectors `X n` with
Gaussian laws converge almost surely to an almost everywhere measurable `Y`, then `Y` has a Gaussian
law. -/
theorem hasGaussianLaw_of_ae_tendsto [l.NeBot] [l.IsCountablyGenerated] {F : Type*}
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F] [MeasurableSpace F]
    [OpensMeasurableSpace F] {X : ι → Ω → F} {Y : Ω → F} (hX : ∀ n, HasGaussianLaw (X n) P)
    (hY : AEMeasurable Y P) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) l (𝓝 (Y ω))) :
    HasGaussianLaw Y P := by
  obtain ⟨n₀⟩ := l.nonempty_of_neBot
  have := (hX n₀).isProbabilityMeasure
  refine ⟨hY, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  have hL : Measurable L := L.continuous.measurable
  -- The characteristic function of the law of `L ∘ Z`, as an integral over `Ω`.
  have hcf : ∀ {Z : Ω → F}, AEMeasurable Z P → ∀ u : ℝ,
      charFun ((P.map Z).map L) u = ∫ ω, cexp (u * L (Z ω) * I) ∂P := by
    intro Z hZ u
    rw [AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hZ, charFun_apply_real,
      integral_map (hL.comp_aemeasurable hZ) (by fun_prop), Function.comp_def]
  obtain ⟨m₀, v₀, -, -, h⟩ := exists_tendsto_and_eq_gaussianReal_of_tendsto_charFun
    (l := l) (μ := (P.map Y).map L)
    (m := fun n ↦ (P.map (X n))[L]) (v := fun n ↦ Var[L; P.map (X n)].toNNReal) fun u ↦ by
      simp_rw [← (hX _).isGaussian_map.map_eq_gaussianReal L, hcf (hX _).aemeasurable,
        hcf hY]
      refine tendsto_integral_filter_of_norm_le_const
        (Eventually.of_forall fun n ↦ ((by fun_prop : Continuous fun x : F ↦
          cexp (u * L x * I)).measurable.comp_aemeasurable
            (hX n).aemeasurable).aestronglyMeasurable) ⟨1, Eventually.of_forall fun n ↦
          Eventually.of_forall fun ω ↦ ?_⟩ ?_
      · rw [show (u : ℂ) * L (X n ω) * I = ((u * L (X n ω) : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I]
      · filter_upwards [hlim] with ω hω
        exact ((by fun_prop : Continuous fun x : ℝ ↦ cexp (u * x * I)).tendsto _).comp
          ((L.continuous.tendsto _).comp hω)
  exact ⟨m₀, v₀, h⟩

/-- **Almost sure limits of Gaussian processes are Gaussian.** If Gaussian processes `X n` converge
almost surely to `Y t` at every index `t`, then `Y` is a Gaussian process. The processes need not be
centred, and their laws may be degenerate. -/
theorem isGaussianProcess_of_ae_tendsto [l.NeBot] [l.IsCountablyGenerated] {T E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : ι → T → Ω → E} {Y : T → Ω → E}
    (hX : ∀ n, IsGaussianProcess (X n) P)
    (hlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n t ω) l (𝓝 (Y t ω))) :
    IsGaussianProcess Y P where
  hasGaussianLaw I := by
    refine hasGaussianLaw_of_ae_tendsto (l := l) (X := fun n ω ↦ I.restrict (X n · ω))
      (fun n ↦ (hX n).hasGaussianLaw I) ?_ ?_
    · exact AEMeasurable.of_eval fun t ↦
        aemeasurable_of_tendsto_metrizable_ae l (fun n ↦ (hX n).aemeasurable t) (hlim t)
    · filter_upwards [ae_all_iff.2 fun t : I ↦ hlim t] with ω hω
      exact tendsto_pi_nhds.2 hω

end ProbabilityTheory
