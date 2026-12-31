/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Kernel.Lazy
public import TauCeti.Probability.Kernel.OfFunOfCountable
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.RandomWalk.Group.AvezEntropy
public import TauCeti.Probability.RandomWalk.Group.Speed
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.InformationTheory.PartitionEntropy.CompProd
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.InformationTheory.PartitionEntropy.Mixture
import TauCeti.MeasureTheory.Group.Convolution.Integrable
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.LIntegral
import TauCeti.Topology.Instances.ENNReal

/-!
# Lazy random walks

The lazy version of a step law `μ` on a monoid is `ν = (δ₁ + μ) / 2`: at each time the lazy walk
stays put with probability `1/2` and otherwise takes a step of law `μ`. Its step kernel is the
lazy version `(I + κ) / 2` of the step kernel of `μ`. For a lazy Markov chain every tail event
agrees up to a null set with a shift-invariant event (Lyons–Peres, Theorem 14.18). In their proof
that an irreducible walk of finite step entropy on a countable group has the Liouville property
exactly when its Avez entropy is zero (Theorem 14.20), Lyons and Peres therefore pass to the lazy
walk, and return to the walk through the halving of the entropy below. For a walk on a countable
group started at a point, tail events agree with invariant events without laziness
(`MeasureTheory.Measure.exists_measurableSet_invariants_ae_eq_multiplicativeWalk`).

Up to time `n` the lazy walk takes a binomial number of genuine steps:
`ν^{*n} = 2⁻ⁿ ∑ₖ C(n, k) μ^{*k}`, that is, `ν^{*n}` is the law of the walk of `μ` observed at an
independent time of law `Bin(n, 1/2)`. Comparing entropies through this mixture shows that, on a
countable discrete monoid, the lazy walk has at least half the Avez entropy of the walk, with
equality when the monoid is left-cancellative, for instance a group. Without cancellation the
equality can fail: in the monoid `{1, 0} ∪ A` in which every product of two elements of `A ∪ {0}`
is `0`, a step law `μ` on `A` of infinite entropy has `h(μ) = 0`, while its lazy version has
infinite Avez entropy.

For a nonnegative subadditive length `ℓ` with finite first moment, the same mixture gives the
expected length of the lazy walk at time `n` as the average of the expected lengths `E ℓ(X_k)` of
the walk over `k ∼ Bin(n, 1/2)`. As `E ℓ(X_k)` grows like `k l(μ, ℓ)` and the mean of `Bin(n, 1/2)`
is `n / 2`, the lazy walk has half the speed. This needs neither cancellation nor countability.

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
* `MeasureTheory.Measure.integral_mconvolutionPower_lazyStep`: integrals against `ν^{*n}` are the
  averages over `k ∼ Bin(n, 1/2)` of the integrals against `μ^{*k}`.
* `MeasureTheory.Measure.walkSpeed_lazyStep`: `l(ν, ℓ) = l(μ, ℓ) / 2` for a measurable,
  nonnegative, subadditive, `μ`-integrable length `ℓ`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 14.18, Lemma 14.19 with its proof, and Theorem 14.20, pp. 480–481.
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

theorem lazyStep_apply (μ : Measure M) (s : Set M) :
    μ.lazyStep s = (2 : ℝ≥0∞)⁻¹ * (dirac 1 s + μ s) := by
  simp [lazyStep_def, mul_add]

/-- The lazy step law of an s-finite measure is s-finite. -/
instance sfinite_lazyStep (μ : Measure M) [SFinite μ] : SFinite μ.lazyStep := by
  rw [lazyStep_def]
  infer_instance

/-- The lazy step law of a finite measure is finite. -/
instance isFiniteMeasure_lazyStep (μ : Measure M) [IsFiniteMeasure μ] :
    IsFiniteMeasure μ.lazyStep :=
  ⟨by
    rw [lazyStep_apply]
    exact ENNReal.mul_lt_top (by simp)
      (ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, measure_lt_top _ _⟩)⟩

/-- The lazy step law of a probability measure is a probability measure. -/
instance isProbabilityMeasure_lazyStep (μ : Measure M) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.lazyStep :=
  ⟨by simp [lazyStep_apply, one_add_one_eq_two, ENNReal.inv_mul_cancel]⟩

section Integral

variable {E : Type*} [NormedAddCommGroup E] {μ : Measure M} {f : M → E}

/-- A strongly measurable function is integrable for the lazy step law exactly when it is
integrable for the step law. -/
@[simp]
theorem integrable_lazyStep_iff (hf : StronglyMeasurable f) :
    Integrable f μ.lazyStep ↔ Integrable f μ := by
  rw [lazyStep_def, integrable_smul_measure (by simp) (by simp), integrable_add_measure,
    and_iff_right (integrable_dirac' hf (by simp))]

/-- The mean of a function over a lazy step is the average of its value at `1` and its mean over a
step. -/
theorem integral_lazyStep [NormedSpace ℝ E] [CompleteSpace E] (hf : StronglyMeasurable f)
    (hint : Integrable f μ) :
    ∫ x, f x ∂μ.lazyStep = (2 : ℝ)⁻¹ • (f 1 + ∫ x, f x ∂μ) := by
  rw [lazyStep_def, integral_smul_measure,
    integral_add_measure (integrable_dirac' hf (by simp)) hint, integral_dirac' _ _ hf]
  simp

end Integral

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
  simp

section Integral

variable {E : Type*} [NormedAddCommGroup E] {μ : Measure M} [SFinite μ] {f : M → E} {n : ℕ}

/-- A function is integrable for the `n`-th convolution power of the lazy step law exactly when it
is integrable for the convolution powers `μ^{*k}` with `k ≤ n`. -/
theorem integrable_mconvolutionPower_lazyStep_iff :
    Integrable f (μ.lazyStep.mconvolutionPower n) ↔
      ∀ k ≤ n, Integrable f (μ.mconvolutionPower k) := by
  rw [mconvolutionPower_lazyStep, integrable_smul_measure (by simp) (by simp),
    integrable_finsetSum_measure]
  refine forall_congr' fun k ↦ ?_
  rw [mem_range_succ_iff]
  refine imp_congr_right fun hk ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  exact integrable_smul_measure (by exact_mod_cast (Nat.choose_pos hk).ne')
    (ENNReal.natCast_ne_top _)

/-- **Integrals against the lazy walk.** The integral of a function against the `n`-th convolution
power of the lazy step law is the average over `k ∼ Bin(n, 1/2)` of its integrals against the
convolution powers `μ^{*k}`. -/
theorem integral_mconvolutionPower_lazyStep [NormedSpace ℝ E]
    (hf : ∀ k ≤ n, Integrable f (μ.mconvolutionPower k)) :
    ∫ x, f x ∂μ.lazyStep.mconvolutionPower n =
      ∫ k, ∫ x, f x ∂μ.mconvolutionPower k ∂binomial n unitInterval.half := by
  have hint := integrable_mconvolutionPower_lazyStep_iff.2 hf
  rw [mconvolutionPower_lazyStep_eq_comp_binomial] at hint ⊢
  simp_rw [integral_bind (Kernel.aemeasurable _) hint, Kernel.ofFunOfCountable_apply]

end Integral

section Speed

variable {μ : Measure M} [IsZeroOrProbabilityMeasure μ] {ℓ : M → ℝ}

/-- **Lazy halving of the speed.** For a probability measure `μ` (or the zero measure) and a
measurable, nonnegative, subadditive, `μ`-integrable length `ℓ`, the lazy step law `(δ₁ + μ) / 2`
has half the speed of `μ`. -/
theorem walkSpeed_lazyStep (hℓm : Measurable ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (hℓ : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) (hint : Integrable ℓ μ) :
    μ.lazyStep.walkSpeed ℓ = μ.walkSpeed ℓ / 2 := by
  have hmix (n : ℕ) := integral_mconvolutionPower_lazyStep (n := n)
    fun k _ ↦ integrable_mconvolutionPower_of_le_add hℓm hℓ0 hℓ hint k
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_)
    ((le_walkSpeed_iff hℓ0).2 fun n hn ↦ ?_)
  · -- For `l(μ, ℓ) < η = 2 c`, the lazy expected length at time `n` is at most `c n + C`.
    obtain ⟨C, hC⟩ := exists_integral_mconvolutionPower_le_mul_add hℓm hℓ0 hℓ hint
      (η := 2 * c) (by linarith)
    have hlim : Tendsto (fun n : ℕ ↦ c + C / n) atTop (𝓝 c) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat C).const_add c
    refine ge_of_tendsto hlim ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine (walkSpeed_le_div hℓ0 hn).trans ?_
    rw [hmix, div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']
    refine (integral_mono (integrable_binomial _) (integrable_binomial _) hC).trans_eq ?_
    rw [integral_mul_natCast_add_const_binomial, unitInterval.coe_half]
    ring
  · -- `E ℓ(X_k) ≥ k l(μ, ℓ)` for every `k`, and the mean of `k` is `n / 2`.
    rw [hmix, le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)]
    refine le_trans (le_of_eq ?_) (integral_mono (integrable_binomial _) (integrable_binomial _)
      (walkSpeed_mul_le_integral hℓ0))
    rw [integral_const_mul, integral_natCast_binomial, unitInterval.coe_half]
    ring

end Speed

end MeasurableMul

section Countable

variable [Countable M] [MeasurableSingletonClass M]

/-- **Entropy of the lazy walk, lower bound.** For the lazy step law `ν = (δ₁ + μ) / 2`, the
entropy of `ν^{*n}` is at least the average of the entropies `H(μ^{*k})` over `k ∼ Bin(n, 1/2)`. -/
theorem lintegral_le_countablePartitionEntropy_mconvolutionPower_lazyStep (μ : Measure M)
    [IsProbabilityMeasure μ] (n : ℕ) :
    ∫⁻ k, countablePartitionEntropy (μ.mconvolutionPower k) id ∂binomial n unitInterval.half ≤
      countablePartitionEntropy (μ.lazyStep.mconvolutionPower n) id := by
  have := Kernel.isMarkovKernel_ofFunOfCountable (isProbabilityMeasure_mconvolutionPower μ)
  rw [mconvolutionPower_lazyStep_eq_comp_binomial]
  simpa only [Kernel.ofFunOfCountable_apply] using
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
  have := Kernel.isMarkovKernel_ofFunOfCountable (isProbabilityMeasure_mconvolutionPower μ)
  rw [mconvolutionPower_lazyStep_eq_comp_binomial]
  refine (countablePartitionEntropy_comp_le_add_lintegral _ _ measurable_id).trans ?_
  simp_rw [Kernel.ofFunOfCountable_apply]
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
  have herr : Tendsto (fun n : ℕ ↦ (ENNReal.ofReal (Real.log (n + 1)) + c) / n) atTop (𝓝 0) := by
    simpa [ENNReal.add_div] using ENNReal.tendsto_ofReal_log_add_one_div_natCast_atTop.add
      (ENNReal.tendsto_const_div_atTop_nhds_zero_nat
        (ENNReal.mul_ne_top hηfin (ENNReal.natCast_ne_top J)))
  refine ge_of_tendsto (by simpa using herr.add_const (η / 2))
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
@[simp]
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
