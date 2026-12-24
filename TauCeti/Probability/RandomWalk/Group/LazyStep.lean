/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Binomial
public import TauCeti.Probability.RandomWalk.Group.AvezEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.InformationTheory.PartitionEntropy.CompProd
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.InformationTheory.PartitionEntropy.Mixture
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# The lazy version of a step law

For a measure `μ` on a monoid, the lazy step law `μ' = (δ₁ + μ) / 2` stays put with probability
`1/2` and otherwise takes a step of law `μ`. The random walk with steps of law `μ'` is the lazy
version of the walk with steps of law `μ`, in the sense of `ProbabilityTheory.Kernel.lazyKernel`.
Lazy walks are aperiodic, which is why statements about the tail of a random walk are often proved
for its lazy version first.

By the binomial theorem for convolution powers, `μ'^{*n} = Bin(n, 1/2).bind (μ^{*·})`: the lazy
walk at time `n` is the original walk at an independent binomial time. Since entropy is concave
and a mixture adds at most the entropy `H(Bin(n, 1/2)) ≤ log (n + 1)` of the mixing law,
`H(μ'^{*n})` lies between `∫ H(μ^{*k}) dBin(n, 1/2)(k)` and that average plus `log (n + 1)`.
The binomial time has mean `n / 2`, so the lazy walk spreads out at half the rate: its Avez
entropy is half that of the original walk.

## Main definitions and results

* `MeasureTheory.Measure.lazyStep`: the lazy step law `μ' = (δ₁ + μ) / 2`.
* `MeasureTheory.Measure.mconvolutionPower_lazyStep`: `μ'^{*n} = Bin(n, 1/2).bind (μ^{*·})`.
* `MeasureTheory.Measure.avezEntropy_div_two_le_avezEntropy_lazyStep`: `h(μ) / 2 ≤ h(μ')` on any
  countable discrete monoid.
* `MeasureTheory.Measure.avezEntropy_lazyStep`: `h(μ') = h(μ) / 2` on a countable discrete
  left-cancellative monoid, such as a countable group, whether or not `h(μ)` is finite.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Lemma 14.19 and its proof, p. 481.
-/

public section

open TauCeti ProbabilityTheory Filter Topology
open scoped ENNReal

namespace MeasureTheory.Measure

section Lazy

variable {M : Type*} [Monoid M] [MeasurableSpace M]

/-- The **lazy step law** `(δ₁ + μ) / 2` of a measure `μ` on a monoid: the step law of the walk
that stays put with probability `1/2` and otherwise takes a step of law `μ`. -/
noncomputable def lazyStep (μ : Measure M) : Measure M :=
  (2 : ℝ≥0∞)⁻¹ • (dirac 1 + μ)

theorem lazyStep_def (μ : Measure M) : μ.lazyStep = (2 : ℝ≥0∞)⁻¹ • (dirac 1 + μ) :=
  (rfl)

/-- The lazy step law gives a set half the mass of the point mass at `1` plus half its mass. -/
@[simp]
theorem lazyStep_apply (μ : Measure M) (s : Set M) :
    μ.lazyStep s = (2 : ℝ≥0∞)⁻¹ * (dirac 1 s + μ s) := by
  rw [lazyStep_def, smul_apply, add_apply, smul_eq_mul]

instance isProbabilityMeasure_lazyStep (μ : Measure M) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.lazyStep :=
  ⟨by simp [← two_mul, ENNReal.inv_mul_cancel]⟩

/-- **Binomial mixture.** The `n`-th convolution power of the lazy step law is the mixture of
the convolution powers of `μ` over a binomial time `K ∼ Bin(n, 1/2)`. -/
theorem mconvolutionPower_lazyStep [MeasurableMul₂ M] (μ : Measure M) [SFinite μ] (n : ℕ) :
    μ.lazyStep.mconvolutionPower n = (binomial n unitInterval.half).bind μ.mconvolutionPower := by
  have h : ENNReal.ofReal (1 - 1 / 2) = 2⁻¹ := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  have h' : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [← mconvolutionPower_smul_dirac_one_add_smul_eq_bind_binomial, unitInterval.coe_half, h, h',
    lazyStep_def, smul_add]

end Lazy

section Entropy

variable {M : Type*} [Monoid M] [MeasurableSpace M] [MeasurableMul₂ M] [Countable M]
  [MeasurableSingletonClass M]

/-- The kernel `k ↦ μ^{*k}` on the times, whose mixtures over binomial times are the convolution
powers of the lazy step law. -/
private noncomputable def mconvolutionPowerKernel (μ : Measure M) : Kernel ℕ M :=
  Kernel.ofFunOfCountable μ.mconvolutionPower

private instance (μ : Measure M) [IsProbabilityMeasure μ] :
    IsMarkovKernel (mconvolutionPowerKernel μ) :=
  ⟨fun k ↦ inferInstanceAs (IsProbabilityMeasure (μ.mconvolutionPower k))⟩

/-- The mean `n / 2` of the binomial time. -/
private theorem lintegral_natCast_binomial_half (n : ℕ) :
    ∫⁻ k, (k : ℝ≥0∞) ∂binomial n unitInterval.half = n / 2 := by
  rw [Probability.lintegral_natCast_binomial, unitInterval.coe_half, one_div,
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]

/-- Concavity: the lazy walk at time `n` has at least the average entropy of the original walk at
a binomial time. -/
private theorem lintegral_le_countablePartitionEntropy_lazyStep (μ : Measure M)
    [IsProbabilityMeasure μ] (n : ℕ) :
    ∫⁻ k, countablePartitionEntropy (μ.mconvolutionPower k) id ∂binomial n unitInterval.half ≤
      countablePartitionEntropy (μ.lazyStep.mconvolutionPower n) id := by
  rw [mconvolutionPower_lazyStep]
  exact lintegral_countablePartitionEntropy_le_countablePartitionEntropy_comp _
    (mconvolutionPowerKernel μ) measurable_id

/-- The lazy walk at time `n` has at most the average entropy of the original walk at a binomial
time plus the entropy `log (n + 1)` of a law on `{0, …, n}`. -/
private theorem countablePartitionEntropy_lazyStep_le (μ : Measure M) [IsProbabilityMeasure μ]
    (n : ℕ) :
    countablePartitionEntropy (μ.lazyStep.mconvolutionPower n) id ≤
      ENNReal.ofReal (Real.log (n + 1)) + ∫⁻ k, countablePartitionEntropy (μ.mconvolutionPower k) id
        ∂binomial n unitInterval.half := by
  rw [mconvolutionPower_lazyStep]
  refine (countablePartitionEntropy_comp_le_add_lintegral _ (mconvolutionPowerKernel μ)).trans
    (add_le_add ?_ le_rfl)
  have h := countablePartitionEntropy_le_ofReal_log_card_of_ae
    (μ := binomial n unitInterval.half) measurable_id (Finset.range (n + 1))
    (by filter_upwards [ae_le_of_hasLaw_binomial HasLaw.id] with k hk
        simpa [Nat.lt_succ_iff] using hk)
  simpa using h

/-- Half the Avez entropy of `μ` is at most that of the lazy step law, on any countable discrete
monoid. -/
theorem avezEntropy_div_two_le_avezEntropy_lazyStep (μ : Measure M) [IsProbabilityMeasure μ] :
    μ.avezEntropy / 2 ≤ μ.lazyStep.avezEntropy := by
  refine le_avezEntropy_iff.2 fun n hn ↦ ?_
  rw [ENNReal.le_div_iff_mul_le (by simp [hn.ne']) (by simp)]
  refine le_trans ?_ (lintegral_le_countablePartitionEntropy_lazyStep μ n)
  -- `k h(μ) ≤ H(μ^{*k})` for every `k`, and the binomial time has mean `n / 2`.
  calc μ.avezEntropy / 2 * n
      = ∫⁻ k, (k : ℝ≥0∞) * μ.avezEntropy ∂binomial n unitInterval.half := by
        rw [lintegral_mul_const _ .of_discrete, lintegral_natCast_binomial_half]
        simp only [div_eq_mul_inv]
        ring
    _ ≤ _ := by
      refine lintegral_mono fun k ↦ ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [mul_comm, ← ENNReal.le_div_iff_mul_le (by simp [hk.ne']) (by simp)]
        exact avezEntropy_le_div μ hk

/-- `log (n + 1) / n → 0` in `ℝ≥0∞`. -/
private theorem tendsto_ofReal_log_add_one_div_natCast :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.log (n + 1)) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n + 1) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1
      one_ne_zero).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  rw [← ENNReal.ofReal_zero]
  refine (ENNReal.tendsto_ofReal hlog).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]

/-- **The Avez entropy of a lazy walk.** On a countable discrete left-cancellative monoid, such as
a countable group, the lazy step law `(δ₁ + μ) / 2` of a probability measure `μ` has half its
Avez entropy, `h(μ') = h(μ) / 2`, including when `h(μ) = ∞`. -/
theorem avezEntropy_lazyStep [IsLeftCancelMul M] (μ : Measure M) [IsProbabilityMeasure μ] :
    μ.lazyStep.avezEntropy = μ.avezEntropy / 2 := by
  refine le_antisymm ?_ (avezEntropy_div_two_le_avezEntropy_lazyStep μ)
  -- It remains to show `2 h(μ') ≤ H(μ^{*m}) / m` for every `m ≥ 1`.
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  refine le_avezEntropy_iff.2 fun m hm ↦ ?_
  set H := countablePartitionEntropy (μ.mconvolutionPower m) id
  rcases eq_or_ne H ∞ with hH | hH
  · simp [hH, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top m)]
  rw [← ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  -- Bounding `H(μ^{*k}) ≤ (k / m + 1) H` under the binomial time gives
  -- `H(μ'^{*n}) / n ≤ log (n + 1) / n + H / m / 2 + H / n`, whose limit is `H / m / 2`.
  have hg : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.log (n + 1)) / n + H / m / 2 + H / n)
      atTop (𝓝 (H / m / 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦ H / n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hH)
    simpa using (tendsto_ofReal_log_add_one_div_natCast.add tendsto_const_nhds).add h1
  refine le_of_tendsto_of_tendsto (tendsto_avezEntropy μ.lazyStep) hg ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by simp [hn.ne']
  rw [ENNReal.div_le_iff hn0 (by simp)]
  calc countablePartitionEntropy (μ.lazyStep.mconvolutionPower n) id
      ≤ ENNReal.ofReal (Real.log (n + 1)) +
        ∫⁻ k, ((k : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ + 1) * H ∂binomial n unitInterval.half := by
        refine (countablePartitionEntropy_lazyStep_le μ n).trans
          (add_le_add le_rfl (lintegral_mono fun k ↦ ?_))
        simpa [div_eq_mul_inv] using
          countablePartitionEntropy_mconvolutionPower_le_div_add_one_mul μ hm k
    _ = ENNReal.ofReal (Real.log (n + 1)) + (n / 2 * (m : ℝ≥0∞)⁻¹ + 1) * H := by
        rw [lintegral_mul_const _ .of_discrete, lintegral_add_right _ measurable_const,
          lintegral_mul_const _ .of_discrete, lintegral_natCast_binomial_half]
        simp
    _ = (ENNReal.ofReal (Real.log (n + 1)) / n + H / m / 2 + H / n) * n := by
        symm
        rw [add_mul, add_mul, ENNReal.div_mul_cancel hn0 (by simp),
          ENNReal.div_mul_cancel hn0 (by simp)]
        simp only [div_eq_mul_inv]
        ring

end Entropy

end MeasureTheory.Measure
