/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Probability.RandomSums.FirstChaos.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Normed.Group.InfiniteSum
import TauCeti.Analysis.Normed.Module.WeaklyUnconditionallyCauchy
import TauCeti.MeasureTheory.Function.LpSeminorm.BoundedFamily
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.RandomSums.Expansion
import TauCeti.Probability.RandomSums.LpC0
import TauCeti.Probability.RandomSums.MomentBound.Complex
import TauCeti.Probability.RandomSums.MomentBound.Real
import TauCeti.Probability.RandomSums.Realization
import TauCeti.Probability.RandomSums.Unconditional

/-!
# Almost sure series in the first chaos

For independent symmetric scalar coordinates and finite `p ≥ 1`, a series with specified
`Lᵖ` limit converges almost surely to that limit exactly when it gives an unconditional
expansion in `Lᵖ`. For independent centered coordinates, comparison with a higher moment
makes the almost sure limit automatically `p`-integrable. This applies to unit and standard
Gaussian coordinates. If the Banach space contains no copy of `c₀`, bounded finite subsums
suffice for summability in the first chaos. For independent centered series it suffices to
bound the initial sums.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.3–6.4.
-/

public section

open Filter MeasureTheory ContinuousLinearMap TauCeti
open scoped ENNReal NNReal Topology ZeroAtInfty

/-- For finite `p ≥ 1` and a Banach space `E` containing no copy of `c₀`, every family in
the first chaos with uniformly bounded finite subsums is summable. The coordinates may be
arbitrary. -/
theorem TauCeti.firstChaos.summable_of_bounded_subsums
    {Ω ι κ 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ι → Lp 𝕜 p μ}
    (hp : p ≠ ∞) (hE : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] E) (K : ℝ≥0), ¬AntilipschitzWith K T)
    {f : κ → firstChaos a E} (hf : ∃ C, ∀ s : Finset κ, ‖∑ i ∈ s, f i‖ ≤ C) :
    Summable f := by
  refine summable_of_forall_not_antilipschitzWith (𝕜 := 𝕜) (fun T K hT ↦ ?_) hf
  exact Probability.forall_not_antilipschitzWith_Lp_of_forall_not_antilipschitzWith hp hE
    ((firstChaos a E).subtypeL.comp T) (K * 1)
    ((firstChaos a E).subtypeₗᵢ.isometry.antilipschitzWith.comp hT)

namespace ProbabilityTheory.iIndepFun

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ℕ → Lp 𝕜 p μ}

/-- The first chaos of independent symmetric coordinates in a Banach space consists
exactly of the `Lᵖ` functions representable by almost surely converging series. -/
theorem mem_firstChaos_iff_exists_ae_tendsto [CompleteSpace E]
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -a i ω) (a i) μ μ)
    (hp : p ≠ ∞) (F : Lp E p μ) :
    F ∈ firstChaos a E ↔ ∃ x : ℕ → E,
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a i ω • x i) atTop (𝓝 (F ω)) := by
  have hmean (i : ℕ) : ∫ ω, a i ω ∂μ = 0 := by
    simpa only [integral_neg, _root_.neg_eq_self] using (hs i).integral_eq
  refine (mem_firstChaos_iff a F).trans ?_
  refine Iff.trans ?_ ((hi.mem_closure_range_compLp_toSpanSingleton_iff hmean).trans
    (exists_congr fun x ↦ hi.hasSum_compLp_toSpanSingleton_iff_ae_tendsto hs hp x F))
  exact Metric.mem_closure_range_iff.symm

/-- For independent centered coordinates, a comparison with one higher moment along
the truncations makes almost sure convergence equivalent to summability in the first
chaos. No integrability of the pointwise limit is assumed. -/
theorem summable_chaosTerm_iff_ae_exists_tendsto_of_eLpNorm_le_mul
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ)
    (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0)
    {q : ℝ≥0∞} (hpq : p < q) (x : ℕ → E) {K : ℝ≥0}
    (hK : ∀ n, eLpNorm (fun ω ↦ ∑ i ∈ Finset.range n, a i ω • x i) q μ ≤
      K * eLpNorm (fun ω ↦ ∑ i ∈ Finset.range n, a i ω • x i) p μ) :
    Summable (fun i ↦ chaosTerm a i (x i)) ↔
      ∀ᵐ ω ∂μ, ∃ y : E, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a i ω • x i) atTop (𝓝 y) := by
  have := hi.isProbabilityMeasure
  constructor
  · rintro ⟨F, hF⟩
    have ht := hi.ae_tendsto_of_tendsto_sum_compLp_toSpanSingleton
      ((firstChaos.hasSum_coe_iff a x F).2 hF).tendsto_sum_nat
    exact ht.mono fun ω hω ↦ ⟨_, hω⟩
  · intro h
    -- Realize the pointwise limits by a measurable function before applying Vitali.
    let f (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range n, a i ω • x i
    have hf (n : ℕ) : MemLp (f n) p μ :=
      memLp_finsetSum (Finset.range n) (f := fun i ω ↦ a i ω • x i)
        fun i _ ↦ by
          simpa only [Function.comp_def, toSpanSingleton_apply] using
            (toSpanSingleton 𝕜 (x i)).comp_memLp' (Lp.memLp (a i))
    have hm := fun n ↦ (hf n).aestronglyMeasurable
    obtain ⟨S, -, hS⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae hm h
    have hbd : (⨆ n, eLpNorm (f n) p μ) < ∞ := by
      refine iSup_eLpNorm_lt_top_of_eLpNorm_le_mul_of_ae_bounded hpq hf hK ?_
      filter_upwards [hS] with ω hω
      obtain ⟨M, hM⟩ := hω.norm.bddAbove_range
      exact ⟨M, fun n ↦ hM (Set.mem_range_self n)⟩
    have hp₀ : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
    have hui : UniformIntegrable f p μ := by
      refine uniformIntegrable_of_eLpNorm_le hpq (ENNReal.mul_ne_top
        (ENNReal.coe_ne_top (r := K)) hbd.ne) fun n ↦ (hK n).trans ?_
      exact mul_le_mul' le_rfl (le_iSup (fun k ↦ eLpNorm (f k) p μ) n)
    have hmem := hui.memLp_of_ae_tendsto hS hp₀.ne'
    have hsum := (hi.hasSum_compLp_toSpanSingleton_iff hmean x (hmem.toLp S)).2 (by
      refine tendsto_Lp_finite_of_tendsto_ae Fact.out (hpq.trans_le le_top).ne
        hm (Lp.memLp _) hui.unifIntegrable ?_
      filter_upwards [hS, hmem.coeFn_toLp] with ω hω heq
      rwa [heq])
    have hchaos := (mem_firstChaos_iff a _).2
      (Metric.mem_closure_range_iff.1 (Lp.mem_closure_range_compLp_toSpanSingleton_of_hasSum hsum))
    exact ⟨⟨_, hchaos⟩, (firstChaos.hasSum_coe_iff a x _).1 hsum⟩

/-- In a Banach space containing no copy of `c₀`, an independent centered coefficient
series is summable in the first chaos exactly when its initial sums are bounded in norm.
The coordinates need not have the same distribution. -/
theorem summable_chaosTerm_iff_bounded [CompleteSpace E]
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0)
    (hp : p ≠ ∞) (hE : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] E) (K : ℝ≥0), ¬AntilipschitzWith K T)
    (x : ℕ → E) :
    Summable (fun i ↦ chaosTerm a i (x i)) ↔
      ∃ C : ℝ, ∀ n, ‖∑ i ∈ Finset.range n, chaosTerm a i (x i)‖ ≤ C := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := (summable_iff_cauchySeq_finset.1 h).exists_norm_sum_le
    exact ⟨C, fun n ↦ hC (Finset.range n)⟩
  · rintro ⟨C, hC⟩
    refine firstChaos.summable_of_bounded_subsums hp hE ⟨C, fun s ↦ ?_⟩
    refine le_trans ?_ (hC (s.sup id).succ)
    simp only [← Submodule.norm_coe, Submodule.coe_sum, coe_chaosTerm]
    exact hi.monotone_norm_sum_compLp_toSpanSingleton hmean x s.subset_range_sup_succ

private theorem summable_chaosTerm_iff_of_moment_comparison {ν : Measure 𝕜}
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (ha : ∀ i, HasLaw (a i) ν μ)
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) (hp : p ≠ ∞)
    (hb : 0 < p.toReal → ∃ s > p.toReal, ∃ K, MomentBound ν E (.ofReal s) (.ofReal p.toReal) K)
    (x : ℕ → E) :
    Summable (fun i ↦ chaosTerm a i (x i)) ↔
      ∀ᵐ ω ∂μ, ∃ y : E, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a i ω • x i) atTop (𝓝 y) := by
  have hmean (i : ℕ) : ∫ ω, a i ω ∂μ = 0 :=
    (ha i).integral_eq.trans (hν.elim (·.integral_id) (·.integral_id))
  have hp₀ := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  obtain ⟨s, hs, K, hK⟩ := hb hp₀
  rw [ENNReal.ofReal_toReal hp] at hK
  have hpq := (ENNReal.lt_ofReal_iff_toReal_lt hp).2 hs
  exact hi.summable_chaosTerm_iff_ae_exists_tendsto_of_eLpNorm_le_mul hmean hpq x
    fun n ↦ hi.eLpNorm_finsetSum_smul_le_of_momentBound ha hK x (Finset.range n)

/-- For independent real signs or standard real Gaussians, the coefficient series is
summable in the first chaos exactly when its ordered sums converge almost surely. -/
theorem summable_chaosTerm_iff_ae_exists_tendsto_real [NormedSpace ℝ E]
    {a : ℕ → Lp ℝ p μ} {ν : Measure ℝ}
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (ha : ∀ i, HasLaw (a i) ν μ)
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) (hp : p ≠ ∞) (x : ℕ → E) :
    Summable (fun i ↦ chaosTerm a i (x i)) ↔
      ∀ᵐ ω ∂μ, ∃ y : E, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a i ω • x i) atTop (𝓝 y) := by
  have := hi.isProbabilityMeasure
  have := (ha 0).isProbabilityMeasure_iff.1 inferInstance
  refine hi.summable_chaosTerm_iff_of_moment_comparison ha hν hp ?_ x
  exact fun hr ↦ ⟨p.toReal + 1, lt_add_one _, _,
    momentBound_of_isUnitLaw_or_isStandardGaussianLaw_real hν hr (by positivity)⟩

/-- For independent uniform phases or standard circular Gaussians, the coefficient series
is summable in the first chaos exactly when its ordered sums converge almost surely. -/
theorem summable_chaosTerm_iff_ae_exists_tendsto_complex [NormedSpace ℂ E]
    {a : ℕ → Lp ℂ p μ} {ν : Measure ℂ}
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (ha : ∀ i, HasLaw (a i) ν μ)
    (hν : ν.IsUnitLaw ∨ ν.IsStandardGaussianLaw) (hp : p ≠ ∞) (x : ℕ → E) :
    Summable (fun i ↦ chaosTerm a i (x i)) ↔
      ∀ᵐ ω ∂μ, ∃ y : E, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a i ω • x i) atTop (𝓝 y) := by
  have := hi.isProbabilityMeasure
  have := (ha 0).isProbabilityMeasure_iff.1 inferInstance
  refine hi.summable_chaosTerm_iff_of_moment_comparison ha hν hp ?_ x
  exact fun hr ↦ ⟨p.toReal + 1, lt_add_one _, _,
    momentBound_of_isUnitLaw_or_isStandardGaussianLaw hν hr (s := 1) le_rfl⟩

end ProbabilityTheory.iIndepFun
