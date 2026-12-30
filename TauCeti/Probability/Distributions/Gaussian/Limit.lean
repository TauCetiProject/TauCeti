/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.CharacterLimit
import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Limits of Gaussian laws

Gaussian laws are closed under limits. If the characteristic functions of real Gaussian laws
`N(mₙ, vₙ)` converge pointwise to the characteristic function of a measure `μ`, then the means
`mₙ` and the variances `vₙ` converge, and `μ` is the Gaussian law with the limit parameters
(`ProbabilityTheory.exists_tendsto_and_eq_gaussianReal_of_tendsto_charFun`). Degenerate laws are
allowed throughout: a limit of variances may be `0`, and then `μ` is a Dirac mass.

Consequently an almost sure limit of random vectors with Gaussian laws has a Gaussian law
(`ProbabilityTheory.hasGaussianLaw_of_ae_tendsto`), and an almost sure limit, index by index, of
Gaussian processes is a Gaussian process (`ProbabilityTheory.isGaussianProcess_of_ae_tendsto`).
This is how sums of Gaussian series, such as random power series with independent Gaussian
coefficients, are shown to be Gaussian processes.

If real Gaussian variables converge in distribution, then their means and variances converge to the
mean and variance of the limit
(`MeasureTheory.TendstoInDistribution.tendsto_integral_of_hasGaussianLaw`,
`MeasureTheory.TendstoInDistribution.tendsto_variance_of_hasGaussianLaw`). No moment assumption is
made on the limit, and the variables may live on different probability spaces. In particular this
holds for almost sure convergence (`ProbabilityTheory.tendsto_integral_of_ae_tendsto`,
`ProbabilityTheory.tendsto_variance_of_ae_tendsto`), and then the covariances of jointly Gaussian
pairs converge too (`ProbabilityTheory.tendsto_covariance_of_ae_tendsto`).

Gaussian vectors in a finite-dimensional space that converge in distribution have eventually bounded
moments of every order
(`MeasureTheory.TendstoInDistribution.exists_eventually_eLpNorm_le_of_hasGaussianLaw`), so the
expectations of a continuous function of polynomial growth converge too
(`MeasureTheory.TendstoInDistribution.tendsto_integral_comp_of_hasGaussianLaw`, and
`ProbabilityTheory.tendsto_integral_comp_of_ae_tendsto` for almost sure convergence). For a Gaussian
field on a finite-dimensional space, with finite-dimensional values and almost surely continuously
differentiable paths, this gives continuity in the point of the expectation of a continuous function
of polynomial growth of the value and the derivative of the field.

## Implementation notes

The variances are recovered from the modulus `exp (-vₙ u² / 2)` of the characteristic functions
at a point `u ≠ 0` where the limit does not vanish. Dividing out this factor, `exp (i u mₙ)`
converges for every `u`; averaging over `u ∈ [0, a]` for small `a` bounds the means, and the limit
of the characteristic functions identifies every cluster point of `(mₙ)` as the mean of `μ`. The
bound on the means is `TauCeti.exists_eventually_abs_le_of_tendsto_cexp`.

## References

* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, §26 (characteristic functions).
-/

public section

open MeasureTheory Filter Topology Complex
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι : Type*} {l : Filter ι}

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
    -- `exp (i u m')` is a cluster point of `exp (i u mₙ)`, whose limit is `ψ u`.
    have hψu : ψ u = cexp (u * m' * I) :=
      (eq_of_nhds_neBot <| (hm'.continuousAt_comp (f := fun x : ℝ ↦ cexp (u * x * I))
        (by fun_prop)).neBot.mono (inf_le_inf_left _ (hψ u))).symm
    have hφ : charFun μ u = ψ u * cexp (-(V * u ^ 2 / 2)) := by
      simp only [ψ, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    rw [hφ, hψu, charFun_gaussianReal, ← exp_add, Real.coe_toNNReal _ hV]
    ring_nf
  -- The means are eventually bounded, and all their cluster points equal the mean of `μ`.
  obtain ⟨R, hR⟩ := TauCeti.exists_eventually_abs_le_of_tendsto_cexp hψc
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
  -- The laws of `L ∘ X n` converge weakly to the law of `L ∘ Y`.
  have hconv := (tendstoInDistribution_of_ae_tendsto (fun n ↦ (hX n).aemeasurable) hY
    hlim).continuous_comp L.continuous
  obtain ⟨m₀, v₀, -, -, h⟩ := exists_tendsto_and_eq_gaussianReal_of_tendsto_charFun
    (l := l) (μ := (P.map Y).map L)
    (m := fun n ↦ (P.map (X n))[L]) (v := fun n ↦ Var[L; P.map (X n)].toNNReal) fun u ↦ by
      simp_rw [← (hX _).isGaussian_map.map_eq_gaussianReal L,
        AEMeasurable.map_map_of_aemeasurable hL.aemeasurable (hX _).aemeasurable,
        AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hY]
      simpa only [Measure.coe_toProbabilityMeasure] using
        TauCeti.tendsto_charFun_apply_of_tendsto hconv.tendsto (tendsto_const_nhds (x := u))
  exact ⟨m₀, v₀, h⟩

section TendstoInDistribution

variable {Ω' : ι → Type*} {mΩ' : ∀ i, MeasurableSpace (Ω' i)} {μ : ∀ i, Measure (Ω' i)}
  [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure P]

/-- If real random variables `X n` with Gaussian laws converge in distribution to `Y`, then their
means and variances converge to those of `Y`. -/
private lemma tendsto_integral_and_variance_of_tendstoInDistribution {X : ∀ i, Ω' i → ℝ} {Y : Ω → ℝ}
    (h : TendstoInDistribution X l Y μ P) (hX : ∀ n, HasGaussianLaw (X n) (μ n)) :
    Tendsto (fun n ↦ (μ n)[X n]) l (𝓝 P[Y]) ∧
      Tendsto (fun n ↦ Var[X n; μ n]) l (𝓝 Var[Y; P]) := by
  rcases l.eq_or_neBot with rfl | _
  · exact ⟨tendsto_bot, tendsto_bot⟩
  -- Convergence of the laws alone matters, so work along the filter that it induces on the indices,
  -- which is countably generated because the space of probability measures is metrizable.
  let l' : Filter ι := comap (fun n ↦ ((μ n).map (X n)).toProbabilityMeasure)
    (𝓝 (P.map Y).toProbabilityMeasure)
  have hconv : Tendsto (fun n ↦ ((μ n).map (X n)).toProbabilityMeasure) l'
    (𝓝 (P.map Y).toProbabilityMeasure) := tendsto_comap
  have hl : l ≤ l' := h.tendsto.le_comap
  have : l'.NeBot := .mono ‹_› hl
  have : l'.IsCountablyGenerated := comap.isCountablyGenerated _ _
  obtain ⟨m₀, v₀, hm, hv, hY⟩ := exists_tendsto_and_eq_gaussianReal_of_tendsto_charFun
    (l := l') (μ := P.map Y) (m := fun n ↦ (μ n)[X n]) (v := fun n ↦ Var[X n; μ n].toNNReal)
    fun u ↦ by
      simp_rw [← (hX _).map_eq_gaussianReal]
      simpa only [Measure.coe_toProbabilityMeasure] using
        TauCeti.tendsto_charFun_apply_of_tendsto hconv (tendsto_const_nhds (x := u))
  have hlaw : HasLaw Y (gaussianReal m₀ v₀) P := ⟨h.aemeasurable_limit, hY⟩
  rw [hlaw.integral_gaussianReal, hlaw.variance_gaussianReal]
  refine ⟨hm.mono_left hl, ((NNReal.tendsto_coe.2 hv).mono_left hl).congr fun n ↦ ?_⟩
  rw [Real.coe_toNNReal _ (variance_nonneg _ _)]

/-- **Means of limits in distribution of Gaussian variables.** If real random variables `X n` with
Gaussian laws, possibly on different probability spaces, converge in distribution to `Y`, then their
means converge to the mean of `Y`. No moment assumption is made on `Y`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.tendsto_integral_of_hasGaussianLaw
    {X : ∀ i, Ω' i → ℝ} {Y : Ω → ℝ} (h : TendstoInDistribution X l Y μ P)
    (hX : ∀ n, HasGaussianLaw (X n) (μ n)) : Tendsto (fun n ↦ (μ n)[X n]) l (𝓝 P[Y]) :=
  (tendsto_integral_and_variance_of_tendstoInDistribution h hX).1

/-- **Variances of limits in distribution of Gaussian variables.** If real random variables `X n`
with Gaussian laws, possibly on different probability spaces, converge in distribution to `Y`, then
their variances converge to the variance of `Y`. No moment assumption is made on `Y`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.tendsto_variance_of_hasGaussianLaw
    {X : ∀ i, Ω' i → ℝ} {Y : Ω → ℝ} (h : TendstoInDistribution X l Y μ P)
    (hX : ∀ n, HasGaussianLaw (X n) (μ n)) : Tendsto (fun n ↦ Var[X n; μ n]) l (𝓝 Var[Y; P]) :=
  (tendsto_integral_and_variance_of_tendstoInDistribution h hX).2

/-- The `Lᵖ` norms of real Gaussian variables converging in distribution are eventually bounded. -/
private lemma exists_eventually_eLpNorm_le_real {X : ∀ i, Ω' i → ℝ} {Y : Ω → ℝ}
    (h : TendstoInDistribution X l Y μ P) (hX : ∀ n, HasGaussianLaw (X n) (μ n))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) : ∃ M : ℝ≥0, ∀ᶠ n in l, eLpNorm (X n) p (μ n) ≤ M := by
  have hfin : eLpNorm id p (gaussianReal 0 1) ≠ ∞ := (memLp_id_gaussianReal' p hp).eLpNorm_ne_top
  have hB : Tendsto (fun n ↦ ‖√Var[X n; μ n]‖ₑ * eLpNorm id p (gaussianReal 0 1) + ‖(μ n)[X n]‖ₑ) l
      (𝓝 (‖√Var[Y; P]‖ₑ * eLpNorm id p (gaussianReal 0 1) + ‖P[Y]‖ₑ)) :=
    .add (ENNReal.Tendsto.mul_const (((Real.continuous_sqrt.tendsto _).comp
      (h.tendsto_variance_of_hasGaussianLaw hX)).eNorm) (.inr hfin))
      (h.tendsto_integral_of_hasGaussianLaw hX).eNorm
  have hne : ‖√Var[Y; P]‖ₑ * eLpNorm id p (gaussianReal 0 1) + ‖P[Y]‖ₑ ≠ ∞ := by finiteness
  refine ⟨(‖√Var[Y; P]‖ₑ * eLpNorm id p (gaussianReal 0 1) + ‖P[Y]‖ₑ).toNNReal + 1, ?_⟩
  filter_upwards [hB.eventually_lt_const (ENNReal.lt_add_right hne one_ne_zero)] with n hn
  calc eLpNorm (X n) p (μ n) = eLpNorm id p (gaussianReal (μ n)[X n] Var[X n; μ n].toNNReal) := by
        rw [← (hX n).map_eq_gaussianReal, eLpNorm_map_measure aestronglyMeasurable_id
          (hX n).aemeasurable, Function.id_comp]
    _ ≤ _ := TauCeti.Probability.eLpNorm_id_gaussianReal_le _ _ hp1
    _ ≤ _ := by
      rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
      simpa [ENNReal.coe_toNNReal hne] using hn.le

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {X : ∀ i, Ω' i → F} {Y : Ω → F}

/-- **Uniform moment bounds.** If random vectors `X n` with Gaussian laws in a finite-dimensional
space converge in distribution, then for every `p < ∞` their `Lᵖ` norms are eventually bounded. -/
theorem _root_.MeasureTheory.TendstoInDistribution.exists_eventually_eLpNorm_le_of_hasGaussianLaw
    (h : TendstoInDistribution X l Y μ P) (hX : ∀ n, HasGaussianLaw (X n) (μ n))
    {p : ℝ≥0∞} (hp : p ≠ ∞) : ∃ M : ℝ≥0, ∀ᶠ n in l, eLpNorm (X n) p (μ n) ≤ M := by
  wlog hp1 : 1 ≤ p generalizing p
  · obtain ⟨M, hM⟩ := this ENNReal.one_ne_top le_rfl
    exact ⟨M, hM.mono fun n hn ↦ (eLpNorm_le_eLpNorm_of_exponent_le (not_le.1 hp1).le).trans hn⟩
  have : Fact (1 ≤ p) := ⟨hp1⟩
  let b := Module.finBasis ℝ F
  let L (i : Fin (Module.finrank ℝ F)) : F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
  choose M hM using fun i ↦ exists_eventually_eLpNorm_le_real
    (h.continuous_comp (L i).continuous) (fun n ↦ (hX n).map_fun (L i)) hp1 hp
  refine ⟨∑ i, ‖b i‖₊ * M i, ?_⟩
  filter_upwards [eventually_all.2 hM] with n hn
  refine (b.eLpNorm_le_sum_enorm_mul_eLpNorm_coord
    (hX n).aemeasurable.aestronglyMeasurable).trans ?_
  push_cast
  simp only [eNorm_eq_nnNorm]
  gcongr with i
  simpa only [L, LinearMap.coe_toContinuousLinearMap', Function.comp_def] using hn i

/-- **Expectations of limits in distribution of Gaussian vectors.** If random vectors `X n` with
Gaussian laws in a finite-dimensional space, possibly on different probability spaces, converge in
distribution to `Y`, then `E[g (X n)] → E[g Y]` for every continuous real function `g` of polynomial
growth. No domination hypothesis is needed. -/
theorem _root_.MeasureTheory.TendstoInDistribution.tendsto_integral_comp_of_hasGaussianLaw
    (h : TendstoInDistribution X l Y μ P) (hX : ∀ n, HasGaussianLaw (X n) (μ n))
    {g : F → ℝ} (hg : Continuous g) {C : ℝ} {k : ℕ} (hgC : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ k) :
    Tendsto (fun n ↦ ∫ ω, g (X n ω) ∂μ n) l (𝓝 (∫ ω, g (Y ω) ∂P)) := by
  -- The exponent is raised to `k + 1`, which is positive.
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hgC 0)
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  obtain ⟨M, hM⟩ := h.exists_eventually_eLpNorm_le_of_hasGaussianLaw hX
    (p := .ofReal 2 * .ofReal (k + 1 : ℕ)) (by finiteness)
  refine h.tendsto_integral_comp_of_bound hg one_lt_two (M := C.toNNReal * (1 + M) ^ (k + 1)) ?_
  filter_upwards [hM] with n hn
  have hm : AEStronglyMeasurable (fun ω ↦ 1 + ‖X n ω‖) (μ n) :=
    ((hX n).aemeasurable.norm.const_add 1).aestronglyMeasurable
  have hadd : eLpNorm (fun ω ↦ 1 + ‖X n ω‖) (.ofReal 2 * .ofReal (k + 1 : ℕ)) (μ n) ≤ 1 + M := by
    have hq : (1 : ℝ≥0∞) ≤ .ofReal 2 * .ofReal (k + 1 : ℕ) := by
      rw [← ENNReal.ofReal_mul zero_le_two, ENNReal.one_le_ofReal]
      push_cast
      linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    refine (eLpNorm_add_le (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ ‖X n ω‖) hq).trans ?_
    gcongr
    · rw [eLpNorm_const _ (one_pos.trans_le hq).ne' (IsProbabilityMeasure.ne_zero (μ n))]
      simp
    · rwa [eLpNorm_norm _ (hX n).aemeasurable.aestronglyMeasurable]
  calc eLpNorm (g ∘ X n) (.ofReal 2) (μ n)
      ≤ .ofReal C * eLpNorm (fun ω ↦ ‖1 + ‖X n ω‖‖ ^ ((k + 1 : ℕ) : ℝ)) (.ofReal 2) (μ n) := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (hg.measurable.comp_aemeasurable (hX n).aemeasurable).aestronglyMeasurable
          (.of_forall fun ω ↦ (hgC _).trans ?_) _
        have h1 : ‖1 + ‖X n ω‖‖ = 1 + ‖X n ω‖ := Real.norm_of_nonneg (by positivity)
        simp only [Real.rpow_natCast, norm_pow, h1]
        gcongr
        · linarith [norm_nonneg (X n ω)]
        · exact k.le_succ
    _ ≤ (C.toNNReal * (1 + M) ^ (k + 1) : ℝ≥0) := by
        have hcast : ((C.toNNReal * (1 + M) ^ (k + 1) : ℝ≥0) : ℝ≥0∞) =
            .ofReal C * (1 + M) ^ (k + 1) := by
          push_cast
          rw [ENNReal.ofReal]
        rw [eLpNorm_norm_rpow _ hm hk, ENNReal.rpow_natCast, hcast]
        gcongr

end TendstoInDistribution

/-- **Means of almost sure limits of Gaussian variables.** If real random variables `X n` with
Gaussian laws converge almost surely to `Y`, then their means converge to the mean of `Y`. No moment
assumption is made on `Y`: if the filter is nontrivial, `Y` has a Gaussian law, hence a mean. -/
theorem tendsto_integral_of_ae_tendsto [l.IsCountablyGenerated] {X : ι → Ω → ℝ}
    {Y : Ω → ℝ} (hX : ∀ n, HasGaussianLaw (X n) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) l (𝓝 (Y ω))) :
    Tendsto (fun n ↦ P[X n]) l (𝓝 P[Y]) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  obtain ⟨n₀⟩ := l.nonempty_of_neBot
  have := (hX n₀).isProbabilityMeasure
  exact (tendstoInDistribution_of_ae_tendsto (fun n ↦ (hX n).aemeasurable)
    (aemeasurable_of_tendsto_metrizable_ae l (fun n ↦ (hX n).aemeasurable) hlim)
    hlim).tendsto_integral_of_hasGaussianLaw hX

/-- **Variances of almost sure limits of Gaussian variables.** If real random variables `X n` with
Gaussian laws converge almost surely to `Y`, then their variances converge to the variance of
`Y`. No moment assumption is made on `Y`: if the filter is nontrivial, `Y` has a Gaussian law, hence
finite variance. -/
theorem tendsto_variance_of_ae_tendsto [l.IsCountablyGenerated] {X : ι → Ω → ℝ}
    {Y : Ω → ℝ} (hX : ∀ n, HasGaussianLaw (X n) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) l (𝓝 (Y ω))) :
    Tendsto (fun n ↦ Var[X n; P]) l (𝓝 Var[Y; P]) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  obtain ⟨n₀⟩ := l.nonempty_of_neBot
  have := (hX n₀).isProbabilityMeasure
  exact (tendstoInDistribution_of_ae_tendsto (fun n ↦ (hX n).aemeasurable)
    (aemeasurable_of_tendsto_metrizable_ae l (fun n ↦ (hX n).aemeasurable) hlim)
    hlim).tendsto_variance_of_hasGaussianLaw hX

/-- **Covariances of almost sure limits of Gaussian pairs.** If the real random variables `X n` and
`Y n` are jointly Gaussian for each `n` and converge almost surely to `X₀` and `Y₀`, then their
covariances converge to the covariance of `X₀` and `Y₀`. -/
theorem tendsto_covariance_of_ae_tendsto [l.IsCountablyGenerated] {X Y : ι → Ω → ℝ}
    {X₀ Y₀ : Ω → ℝ} (hXY : ∀ n, HasGaussianLaw (fun ω ↦ (X n ω, Y n ω)) P)
    (hX : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) l (𝓝 (X₀ ω)))
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) l (𝓝 (Y₀ ω))) :
    Tendsto (fun n ↦ cov[X n, Y n; P]) l (𝓝 cov[X₀, Y₀; P]) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  obtain ⟨n₀⟩ := l.nonempty_of_neBot
  have := (hXY n₀).isProbabilityMeasure
  -- The covariance is a combination of the variances of `X`, `Y` and `X + Y`.
  have hcov {U V : Ω → ℝ} (h : HasGaussianLaw (fun ω ↦ (U ω, V ω)) P) :
      cov[U, V; P] = (Var[U + V; P] - Var[U; P] - Var[V; P]) / 2 := by
    rw [variance_add h.fst.memLp_two h.snd.memLp_two]
    ring
  have hlim := hX.and hY
  have h₀ : HasGaussianLaw (fun ω ↦ (X₀ ω, Y₀ ω)) P :=
    hasGaussianLaw_of_ae_tendsto hXY
      ((aemeasurable_of_tendsto_metrizable_ae l (fun n ↦ (hXY n).fst.aemeasurable) hX).prodMk
        (aemeasurable_of_tendsto_metrizable_ae l (fun n ↦ (hXY n).snd.aemeasurable) hY))
      (hlim.mono fun ω hω ↦ hω.1.prodMk_nhds hω.2)
  simp_rw [hcov (hXY _), hcov h₀]
  exact (((tendsto_variance_of_ae_tendsto (fun n ↦ (hXY n).add)
    (hlim.mono fun ω hω ↦ hω.1.add hω.2)).sub
    (tendsto_variance_of_ae_tendsto (fun n ↦ (hXY n).fst) hX)).sub
    (tendsto_variance_of_ae_tendsto (fun n ↦ (hXY n).snd) hY)).div_const 2

/-- **Almost sure limits of Gaussian processes are Gaussian.** If Gaussian processes `X n` converge
almost surely to `Y t` at every index `t`, then `Y` is a Gaussian process. The processes need not be
centred, and their laws may be degenerate. -/
theorem isGaussianProcess_of_ae_tendsto [l.NeBot] [l.IsCountablyGenerated] {T E : Type*}
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
    {X : ι → T → Ω → E} {Y : T → Ω → E}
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

/-- **Expectations of almost sure limits of Gaussian vectors.** If random vectors `X n` with
Gaussian laws in a finite-dimensional space converge almost surely to `Y`, then
`E[g (X n)] → E[g Y]` for every continuous real function `g` of polynomial growth. No domination
hypothesis is needed. -/
theorem tendsto_integral_comp_of_ae_tendsto [l.IsCountablyGenerated] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] {X : ι → Ω → F} {Y : Ω → F} (hX : ∀ n, HasGaussianLaw (X n) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) l (𝓝 (Y ω))) {g : F → ℝ} (hg : Continuous g) {C : ℝ}
    {k : ℕ} (hgC : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ k) :
    Tendsto (fun n ↦ ∫ ω, g (X n ω) ∂P) l (𝓝 (∫ ω, g (Y ω) ∂P)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  obtain ⟨n₀⟩ := l.nonempty_of_neBot
  have := (hX n₀).isProbabilityMeasure
  exact (tendstoInDistribution_of_ae_tendsto (fun n ↦ (hX n).aemeasurable)
    (aemeasurable_of_tendsto_metrizable_ae l (fun n ↦ (hX n).aemeasurable) hlim)
    hlim).tendsto_integral_comp_of_hasGaussianLaw hX hg hgC

end ProbabilityTheory
