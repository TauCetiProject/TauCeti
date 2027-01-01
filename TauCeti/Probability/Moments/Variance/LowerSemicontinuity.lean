/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.Probability.Moments.Variance

/-!
# Lower semicontinuity of the extended variance

Twice the extended variance of a random variable is the integral of the squared difference of two
independent copies. This integral is lower semicontinuous under convergence in distribution, and so
is the extended variance. No convergence of the means is assumed, and the variances may be infinite.

## Main results

* `MeasureTheory.TendstoInDistribution.evariance_le_liminf`: if `X i` converges to `Z` in
  distribution, then the extended variance of `Z` is at most the lower limit of those of `X i`. The
  variables may live on different probability spaces.
* `ProbabilityTheory.evariance_le_liminf_of_ae_tendsto`: the same for almost everywhere convergence
  on one probability space, along a countably generated filter.
* `ProbabilityTheory.memLp_two_and_variance_le_of_ae_tendsto`: if moreover the variables `X i` are
  square-integrable with variance at most `v i`, and `v i` converges to `V` along a nontrivial
  filter, then the limit is square-integrable with variance at most `V`.

## References

* Adapted from LML (https://github.com/anhhuyalex/LML at commit
  e3dc6da1d27aaa847ce32d7de27ab49ae4cc9dd9, Apache 2.0), file
  `LeanMachineLearning/ForMathlib/Probability/Moments/EVarianceLowerSemicontinuity.lean`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ProbabilityTheory

/-- Twice the extended variance of `Y` is the integral of `(x - y) ^ 2` under the product of two
copies of the law of `Y`. -/
private theorem lintegral_ofReal_sub_sq_prod_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂(μ.map Y).prod (μ.map Y) = 2 * evariance Y μ := by
  have := (Measure.isProbabilityMeasure_map_iff hY).2 ‹_›
  exact aestronglyMeasurable_id.lintegral_ofReal_sub_sq_prod.trans
    (congrArg _ (evariance_map aemeasurable_id hY))

/-- **The extended variance is lower semicontinuous under convergence in distribution.** The random
variables may live on different probability spaces, their variances may be infinite, and their means
need not converge. -/
theorem _root_.MeasureTheory.TendstoInDistribution.evariance_le_liminf {ι Ω' : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω'] {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {ν : Measure Ω'} [IsProbabilityMeasure ν] {l : Filter ι}
    {X : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ} (h : TendstoInDistribution X l Z μ ν) :
    evariance Z ν ≤ liminf (fun i ↦ evariance (X i) (μ i)) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hcont : Continuous fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hle := TauCeti.le_liminf_lintegral_of_tendsto_probabilityMeasure hcont.lowerSemicontinuous
    ((ProbabilityMeasure.continuous_prod.tendsto _).comp (h.tendsto.prodMk_nhds h.tendsto))
  simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_prod,
    Measure.coe_toProbabilityMeasure, lintegral_ofReal_sub_sq_prod_map h.aemeasurable_limit,
    fun i ↦ lintegral_ofReal_sub_sq_prod_map (h.forall_aemeasurable i)] at hle
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofNat_ne_top] at hle
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 hle

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {l : Filter ι}
  [l.IsCountablyGenerated] {X : ι → Ω → ℝ} {Z : Ω → ℝ}

/-- **Fatou's lemma for the extended variance.** On a probability space, if `X i` converges to `Z`
almost everywhere along a countably generated filter, then the extended variance of `Z` is at most
the lower limit of those of `X i`. -/
theorem evariance_le_liminf_of_ae_tendsto (hX : ∀ i, AEMeasurable (X i) μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) l (𝓝 (Z ω))) :
    evariance Z μ ≤ liminf (fun i ↦ evariance (X i) μ) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  · exact (tendstoInDistribution_of_ae_tendsto hX
      (aemeasurable_of_tendsto_metrizable_ae l hX hlim) hlim).evariance_le_liminf

/-- **A variance bound passes to an almost everywhere limit.** On a probability space, let `X i`
converge to `Z` almost everywhere along a nontrivial countably generated filter. If eventually `X i`
is square-integrable with variance at most `v i`, and `v i` converges to `V`, then `Z` is
square-integrable with variance at most `V`. -/
theorem memLp_two_and_variance_le_of_ae_tendsto [l.NeBot] {v : ι → ℝ} {V : ℝ}
    (hX : ∀ᶠ i in l, MemLp (X i) 2 μ ∧ Var[X i; μ] ≤ v i) (hv : Tendsto v l (𝓝 V))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) l (𝓝 (Z ω))) :
    MemLp Z 2 μ ∧ Var[Z; μ] ≤ V := by
  obtain ⟨x, hx, hXx⟩ := exists_seq_forall_of_frequently hX.frequently
  have hlim' : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (x n) ω) atTop (𝓝 (Z ω)) :=
    hlim.mono fun ω hω ↦ hω.comp hx
  have hV : 0 ≤ V := ge_of_tendsto' (hv.comp hx) fun n ↦ (variance_nonneg _ _).trans (hXx n).2
  have hle : evariance Z μ ≤ ENNReal.ofReal V :=
    (evariance_le_liminf_of_ae_tendsto (fun n ↦ (hXx n).1.aemeasurable) hlim').trans <|
      (liminf_le_liminf (.of_forall fun n ↦ (hXx n).1.ofReal_variance_eq.symm.trans_le
        (ENNReal.ofReal_le_ofReal (hXx n).2))).trans_eq
      (ENNReal.tendsto_ofReal (hv.comp hx)).liminf_eq
  exact ⟨(evariance_lt_top_iff_memLp (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (hXx n).1.aestronglyMeasurable) hlim')).1 (hle.trans_lt ENNReal.ofReal_lt_top),
    ENNReal.toReal_le_of_le_ofReal hV hle⟩

end ProbabilityTheory
