/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Kernel.Lazy
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.RandomWalk.Group.AvezEntropy
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.InformationTheory.PartitionEntropy.CompProd
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.InformationTheory.PartitionEntropy.Mixture
import TauCeti.Probability.Distributions.Binomial.LIntegral
import TauCeti.Topology.Instances.ENNReal

/-!
# Lazy random walks

The lazy version of a step law `μ` on a monoid is `ν = (δ₁ + μ) / 2`: at each time the lazy walk
stays put with probability `1/2` and otherwise takes a step of law `μ`. Its step kernel is the
lazy version `(I + κ) / 2` of the step kernel of `μ`. For a lazy Markov chain every tail event
agrees up to a null set with a shift-invariant event (Lyons–Peres, Theorem 14.18), so passing to
the lazy walk is how the tail and the invariant σ-algebra of a random walk are compared, and the
entropy criterion for the tail is transferred back to the walk through the halving below.

Up to time `n` the lazy walk takes a binomial number of genuine steps:
`ν^{*n} = 2⁻ⁿ ∑ₖ C(n, k) μ^{*k}`, that is, `ν^{*n}` is the law of the walk of `μ` observed at an
independent time of law `Bin(n, 1/2)`. Comparing entropies through this mixture shows that, on a
countable discrete monoid, the lazy walk has at least half the Avez entropy of the walk, with
equality when the monoid is left-cancellative, for instance a group. Without cancellation the
equality can fail: in the monoid `{1, 0} ∪ A` in which every product of two elements of `A ∪ {0}`
is `0`, a step law `μ` on `A` of infinite entropy has `h(μ) = 0`, while its lazy version has
infinite Avez entropy.

## Main definitions and results

* `MeasureTheory.Measure.lazyStep`: the lazy step law `(δ₁ + μ) / 2`.
* `MeasureTheory.Measure.multiplicativeWalk_lazyStep`: the step kernel of `lazyStep μ` is the lazy
  version of the step kernel of `μ`.
* `MeasureTheory.Measure.lazyStep_mconv`: `ν ∗ ρ = (ρ + μ ∗ ρ) / 2`.
* `MeasureTheory.Measure.mconvolutionPower_lazyStep`: `ν^{*n} = 2⁻ⁿ ∑ₖ C(n, k) μ^{*k}`.
* `MeasureTheory.Measure.mconvolutionPower_lazyStep_eq_comp_binomial`: `ν^{*n}` is the mixture of
  the convolution powers `μ^{*k}` over `k ∼ Bin(n, 1/2)`.
* `MeasureTheory.Measure.lintegral_le_countablePartitionEntropy_mconvolutionPower_lazyStep` and
  `MeasureTheory.Measure.countablePartitionEntropy_mconvolutionPower_lazyStep_le`: the entropy of
  `ν^{*n}` lies between the average of the entropies `H(μ^{*k})` over `k ∼ Bin(n, 1/2)` and this
  average plus `log (n + 1)`.
* `MeasureTheory.Measure.avezEntropy_div_two_le_avezEntropy_lazyStep`: `h(μ) / 2 ≤ h(ν)` on every
  countable discrete monoid.
* `MeasureTheory.Measure.avezEntropy_lazyStep`: `h(ν) = h(μ) / 2` on a countable discrete
  left-cancellative monoid.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 14.18 and Lemma 14.19 with its proof, pp. 480–481.
-/

public section

open TauCeti TauCeti.Probability Filter Topology ProbabilityTheory Finset
open scoped ENNReal

namespace MeasureTheory.Measure

variable {M : Type*} [Monoid M] [MeasurableSpace M]

/-- The **lazy step law** `(δ₁ + μ) / 2` of a measure `μ` on a monoid: the lazy random walk stays
put with probability `1/2` and otherwise takes a step of law `μ`. -/
noncomputable def lazyStep (μ : Measure M) : Measure M :=
  (2 : ℝ≥0∞)⁻¹ • (dirac 1 + μ)

theorem lazyStep_def (μ : Measure M) : μ.lazyStep = (2 : ℝ≥0∞)⁻¹ • (dirac 1 + μ) :=
  (rfl)

@[simp]
theorem lazyStep_apply (μ : Measure M) (s : Set M) :
    μ.lazyStep s = (2 : ℝ≥0∞)⁻¹ * (dirac 1 s + μ s) := by
  simp [lazyStep_def, mul_add]

/-- The lazy step law of an s-finite measure is s-finite. -/
instance sfinite_lazyStep (μ : Measure M) [SFinite μ] : SFinite μ.lazyStep := by
  rw [lazyStep_def]
  infer_instance

/-- The lazy step law of a probability measure is a probability measure. -/
instance isProbabilityMeasure_lazyStep (μ : Measure M) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.lazyStep :=
  ⟨by simp [one_add_one_eq_two, ENNReal.inv_mul_cancel]⟩

-- `Kernel.ofFunOfCountable f` has no `apply` lemma: its value at `k` is `f k` by definition.
/-- The kernel of convolution powers evaluates at `k` to the `k`-th convolution power. -/
private theorem ofFunOfCountable_mconvolutionPower_apply (μ : Measure M) (k : ℕ) :
    Kernel.ofFunOfCountable μ.mconvolutionPower k = μ.mconvolutionPower k :=
  rfl

/-- The convolution powers of a probability measure form a Markov kernel on `ℕ`. -/
private theorem isMarkovKernel_ofFunOfCountable_mconvolutionPower (μ : Measure M)
    [IsProbabilityMeasure μ] : IsMarkovKernel (Kernel.ofFunOfCountable μ.mconvolutionPower) :=
  ⟨fun k ↦ by
    rw [ofFunOfCountable_mconvolutionPower_apply]
    exact isProbabilityMeasure_mconvolutionPower μ k⟩

section MeasurableMul

variable [MeasurableMul₂ M]

/-- The step kernel of the lazy step law is the lazy version of the step kernel of `μ`. -/
theorem multiplicativeWalk_lazyStep (μ : Measure M) [SFinite μ] :
    multiplicativeWalk μ.lazyStep = Kernel.lazyKernel (multiplicativeWalk μ) := by
  ext1 a
  rw [multiplicativeWalk_apply, Kernel.lazyKernel_apply, multiplicativeWalk_apply, lazyStep_def,
    Measure.map_smul _ (by fun_prop), Measure.map_add _ _ (by fun_prop), map_dirac' (by fun_prop),
    mul_one]

/-- Convolving on the left with the lazy step law averages a measure with its convolution by
`μ`. -/
theorem lazyStep_mconv (μ ρ : Measure M) [SFinite μ] [SFinite ρ] :
    μ.lazyStep ∗ₘ ρ = (2 : ℝ≥0∞)⁻¹ • (ρ + μ ∗ₘ ρ) := by
  rw [lazyStep_def, mconv_smul_left, add_mconv, dirac_one_mconv]

/-- The binomial expansion of the lazy convolution powers, convolved on the right with an
arbitrary s-finite measure, which is what makes the induction go through. -/
private theorem mconvolutionPower_lazyStep_mconv (μ : Measure M) [SFinite μ] (n : ℕ)
    (ρ : Measure M) [SFinite ρ] :
    μ.lazyStep.mconvolutionPower n ∗ₘ ρ =
      ((2 : ℝ≥0∞) ^ n)⁻¹ • ∑ k ∈ range (n + 1), n.choose k • (μ.mconvolutionPower k ∗ₘ ρ) := by
  induction n generalizing ρ with
  | zero => simp
  | succ n ih =>
    have hterm (k : ℕ) : μ.mconvolutionPower k ∗ₘ (μ.lazyStep ∗ₘ ρ) =
        (2 : ℝ≥0∞)⁻¹ • (μ.mconvolutionPower k ∗ₘ ρ + μ.mconvolutionPower (k + 1) ∗ₘ ρ) := by
      rw [lazyStep_mconv, mconv_smul_right, mconv_add, ← mconv_assoc, ← mconvolutionPower_succ]
    have hpascal := sum_choose_succ_nsmul (fun i _ ↦ μ.mconvolutionPower i ∗ₘ ρ) n
    rw [mconvolutionPower_succ, mconv_assoc, ih]
    simp_rw [hterm]
    rw [Finset.sum_congr rfl fun k _ ↦ smul_comm (n.choose k) (2⁻¹ : ℝ≥0∞) _, ← smul_sum,
      smul_smul, ← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← pow_succ]
    simp_rw [smul_add, sum_add_distrib, ← hpascal]

/-- **Binomial expansion of the lazy walk.** The `n`-th convolution power of the lazy step law
`ν = (δ₁ + μ) / 2` is `ν^{*n} = 2⁻ⁿ ∑ₖ C(n, k) μ^{*k}`. -/
theorem mconvolutionPower_lazyStep (μ : Measure M) [SFinite μ] (n : ℕ) :
    μ.lazyStep.mconvolutionPower n =
      ((2 : ℝ≥0∞) ^ n)⁻¹ • ∑ k ∈ range (n + 1), n.choose k • μ.mconvolutionPower k := by
  simpa [mconv_dirac_one] using mconvolutionPower_lazyStep_mconv μ n (dirac 1)

/-- **The lazy walk at a binomial time.** The `n`-th convolution power of the lazy step law is the
mixture of the convolution powers `μ^{*k}` of `μ` over `k ∼ Bin(n, 1/2)`. -/
theorem mconvolutionPower_lazyStep_eq_comp_binomial (μ : Measure M) [SFinite μ] (n : ℕ) :
    μ.lazyStep.mconvolutionPower n =
      Kernel.ofFunOfCountable μ.mconvolutionPower ∘ₘ binomial n unitInterval.half := by
  ext s hs
  rw [bind_apply hs (Kernel.aemeasurable _), lintegral_binomial_half, mconvolutionPower_lazyStep]
  simp [ofFunOfCountable_mconvolutionPower_apply]

end MeasurableMul

section Countable

variable [Countable M] [MeasurableSingletonClass M]

/-- **Entropy of the lazy walk, lower bound.** For the lazy step law `ν = (δ₁ + μ) / 2`, the
entropy of `ν^{*n}` is at least the average of the entropies `H(μ^{*k})` over `k ∼ Bin(n, 1/2)`. -/
theorem lintegral_le_countablePartitionEntropy_mconvolutionPower_lazyStep (μ : Measure M)
    [IsProbabilityMeasure μ] (n : ℕ) :
    ∫⁻ k, countablePartitionEntropy (μ.mconvolutionPower k) id ∂binomial n unitInterval.half ≤
      countablePartitionEntropy (μ.lazyStep.mconvolutionPower n) id := by
  have := isMarkovKernel_ofFunOfCountable_mconvolutionPower μ
  rw [mconvolutionPower_lazyStep_eq_comp_binomial]
  simpa only [ofFunOfCountable_mconvolutionPower_apply] using
    lintegral_countablePartitionEntropy_le_countablePartitionEntropy_comp _
      (Kernel.ofFunOfCountable μ.mconvolutionPower) measurable_id

/-- **Entropy of the lazy walk, upper bound.** For the lazy step law `ν = (δ₁ + μ) / 2`, the
entropy of `ν^{*n}` exceeds the average of the entropies `H(μ^{*k})` over `k ∼ Bin(n, 1/2)` by at
most `log (n + 1)`, the largest entropy of a law on `{0, …, n}`. -/
theorem countablePartitionEntropy_mconvolutionPower_lazyStep_le (μ : Measure M)
    [IsProbabilityMeasure μ] (n : ℕ) :
    countablePartitionEntropy (μ.lazyStep.mconvolutionPower n) id ≤
      ENNReal.ofReal (Real.log (n + 1)) + ∫⁻ k, countablePartitionEntropy (μ.mconvolutionPower k) id
        ∂binomial n unitInterval.half := by
  have := isMarkovKernel_ofFunOfCountable_mconvolutionPower μ
  rw [mconvolutionPower_lazyStep_eq_comp_binomial]
  refine (countablePartitionEntropy_comp_le_add_lintegral _ _ measurable_id).trans ?_
  simp_rw [ofFunOfCountable_mconvolutionPower_apply]
  refine add_le_add ?_ le_rfl
  have hae : ∀ᵐ k ∂binomial n unitInterval.half, k ∈ range (n + 1) := by
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial n unitInterval.half))]
      with k hk
    exact mem_range_succ_iff.2 hk
  simpa using countablePartitionEntropy_le_ofReal_log_card_of_ae measurable_id _ hae

/-- The lazy walk has at least half the Avez entropy of the walk, on every countable discrete
monoid. -/
theorem avezEntropy_div_two_le_avezEntropy_lazyStep (μ : Measure M) [IsProbabilityMeasure μ] :
    μ.avezEntropy / 2 ≤ μ.lazyStep.avezEntropy := by
  refine le_avezEntropy_iff.2 fun n hn ↦ ?_
  -- `H(μ^{*k}) ≥ k h(μ)` for every `k`, as `h(μ)` is the infimum of `H(μ^{*k}) / k`.
  have hk (k : ℕ) :
      μ.avezEntropy * k ≤ countablePartitionEntropy (μ.mconvolutionPower k) id := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hk.ne'))
        (Or.inl (ENNReal.natCast_ne_top k))).1 (μ.avezEntropy_le_div hk)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hn.ne'))
    (Or.inl (ENNReal.natCast_ne_top n))]
  calc μ.avezEntropy / 2 * n
      = ∫⁻ k, μ.avezEntropy * k ∂binomial n unitInterval.half := by
        rw [lintegral_const_mul _ (measurable_of_countable _), lintegral_natCast_binomial_half]
        simp only [div_eq_mul_inv]
        ring
    _ ≤ _ := (lintegral_mono hk).trans
        (lintegral_le_countablePartitionEntropy_mconvolutionPower_lazyStep μ n)

/-- Above any rate `η > h(μ)` the entropies of the convolution powers are eventually below `η k`,
so that `H(μ^{*k}) ≤ η J + η k` for some `J` and every `k`. -/
private theorem exists_countablePartitionEntropy_mconvolutionPower_le [IsLeftCancelMul M]
    (μ : Measure M) [IsProbabilityMeasure μ] {η : ℝ≥0∞} (hη : μ.avezEntropy < η) :
    ∃ J : ℕ, ∀ k : ℕ, countablePartitionEntropy (μ.mconvolutionPower k) id ≤ η * J + η * k := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((tendsto_avezEntropy μ).eventually (gt_mem_nhds hη))
  have hle (m : ℕ) (hm : J ≤ m) (hm0 : m ≠ 0) :
      countablePartitionEntropy (μ.mconvolutionPower m) id ≤ η * m :=
    (ENNReal.div_le_iff (by exact_mod_cast hm0) (ENNReal.natCast_ne_top m)).1 (hJ m hm).le
  refine ⟨J, fun k ↦ ?_⟩
  rcases le_or_gt J k with hJk | hkJ
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp [countablePartitionEntropy_dirac]
    · exact (hle k hJk hk0).trans le_add_self
  · calc countablePartitionEntropy (μ.mconvolutionPower k) id
        ≤ countablePartitionEntropy (μ.mconvolutionPower J) id :=
          monotone_countablePartitionEntropy_mconvolutionPower μ hkJ.le
      _ ≤ η * J := hle J le_rfl (by omega)
      _ ≤ η * J + η * k := le_self_add

/-- The error term `(log (n + 1) + c) / n` vanishes as `n → ∞`. -/
private theorem tendsto_ofReal_log_add_one_add_div {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Tendsto (fun n : ℕ ↦ (ENNReal.ofReal (Real.log (n + 1)) + c) / n) atTop (𝓝 0) := by
  simp_rw [ENNReal.add_div]
  rw [← add_zero (0 : ℝ≥0∞)]
  refine Tendsto.add ?_ ?_
  · have := ENNReal.tendsto_ofReal (Real.tendsto_log_add_one_div_atTop.comp
      tendsto_natCast_atTop_atTop)
    rw [ENNReal.ofReal_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Function.comp_apply, ENNReal.ofReal_div_of_pos (by exact_mod_cast hn),
      ENNReal.ofReal_natCast]
  · exact ENNReal.tendsto_const_div_atTop_nhds_zero_nat hc

/-- For every finite rate `η > h(μ)`, the lazy walk has Avez entropy at most `η / 2`. -/
private theorem avezEntropy_lazyStep_le_of_lt [IsLeftCancelMul M] (μ : Measure M)
    [IsProbabilityMeasure μ] {η : ℝ≥0∞} (hη : μ.avezEntropy < η) (hηfin : η ≠ ∞) :
    μ.lazyStep.avezEntropy ≤ η / 2 := by
  obtain ⟨J, hJ⟩ := exists_countablePartitionEntropy_mconvolutionPower_le μ hη
  set c : ℝ≥0∞ := η * J
  -- The lazy entropies are at most `log (n + 1) + η J + η n / 2`.
  have hstep (n : ℕ) : countablePartitionEntropy (μ.lazyStep.mconvolutionPower n) id ≤
      (ENNReal.ofReal (Real.log (n + 1)) + c) + η / 2 * n := by
    refine (countablePartitionEntropy_mconvolutionPower_lazyStep_le μ n).trans ?_
    rw [add_assoc]
    gcongr
    calc ∫⁻ k, countablePartitionEntropy (μ.mconvolutionPower k) id ∂binomial n unitInterval.half
        ≤ ∫⁻ k, (c + η * k) ∂binomial n unitInterval.half := lintegral_mono hJ
      _ = c + η / 2 * n := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (measurable_of_countable _), lintegral_natCast_binomial_half]
        simp only [div_eq_mul_inv]
        ring
  -- Dividing by `n`, the bound tends to `η / 2`.
  refine ge_of_tendsto (by simpa using (tendsto_ofReal_log_add_one_add_div
    (ENNReal.mul_ne_top hηfin (ENNReal.natCast_ne_top J))).add_const (η / 2))
    (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  calc μ.lazyStep.avezEntropy
      ≤ countablePartitionEntropy (μ.lazyStep.mconvolutionPower n) id / n :=
        avezEntropy_le_div _ (by omega)
    _ ≤ ((ENNReal.ofReal (Real.log (n + 1)) + c) + η / 2 * n) / n :=
        ENNReal.div_le_div_right (hstep n) _
    _ = (ENNReal.ofReal (Real.log (n + 1)) + c) / n + η / 2 := by
        rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hn0 (ENNReal.natCast_ne_top n)]

/-- **Lazy halving of the Avez entropy.** On a countable discrete left-cancellative monoid, the
lazy step law `(δ₁ + μ) / 2` of a probability measure `μ` has half its Avez entropy. -/
theorem avezEntropy_lazyStep [IsLeftCancelMul M] (μ : Measure M) [IsProbabilityMeasure μ] :
    μ.lazyStep.avezEntropy = μ.avezEntropy / 2 := by
  refine le_antisymm ?_ (avezEntropy_div_two_le_avezEntropy_lazyStep μ)
  rcases eq_or_ne μ.avezEntropy ∞ with hinf | hfin
  · simp [hinf, ENNReal.top_div_of_ne_top]
  -- Apply the bound at the rates `η = h(μ) + 2 ε` and let `ε → 0`.
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  refine (avezEntropy_lazyStep_le_of_lt μ
    (ENNReal.lt_add_right (b := ε * 2) hfin (by simpa using hε.ne'))
    (by simp [hfin, ENNReal.mul_eq_top])).trans_eq ?_
  rw [ENNReal.add_div, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

end Countable

end MeasureTheory.Measure
