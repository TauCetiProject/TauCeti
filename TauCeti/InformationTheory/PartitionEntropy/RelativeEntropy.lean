/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.InformationTheory.ConditionalLabelEntropy
public import TauCeti.InformationTheory.PartitionEntropy
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.InformationTheory.ConditionalLabelEntropy.Countable
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.KLFun
import TauCeti.InformationTheory.PartitionEntropy.Kernel
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.Probability.MarkovChain.RandomWalk

/-!
# Entropy of a mixture and relative entropy

Let `X` be a countable space with measurable singletons, and write
`H(p) = TauCeti.countablePartitionEntropy p id` for the Shannon entropy of a law `p` on `X`, in
natural units and with values in `[0, ∞]`.

The cost of describing a point of law `p` with a code adapted to another law `q` is the
cross-entropy `∑ₓ p{x} (-log q{x})`, the mean of `TauCeti.atomInformation (q {x})` under `p`. It
exceeds the entropy of `p` by the relative entropy `klDiv p q`
(`TauCeti.countablePartitionEntropy_add_klDiv`). Averaging over the components of a mixture
`m = ∫ κₛ dρ(s)`, with `q = m`, decomposes the entropy of the mixture:

`H(m) = ∫ H(κₛ) dρ(s) + ∫ klDiv κₛ m dρ(s)`

(`TauCeti.countablePartitionEntropy_comp_eq_add_lintegral_klDiv`), which is the exact form of the
concavity of entropy. Every term is in `[0, ∞]` and no finiteness is assumed.

On a left-cancellative monoid the convolution `μ ∗ₘ ν` is the mixture over `g ∼ μ` of the left
translates of `ν`, which all have the entropy of `ν`, so the entropy gained by convolving with `μ`
is the mean relative entropy of a translate of `ν` with respect to `μ ∗ₘ ν`:

`H(μ ∗ₘ ν) = H(ν) + ∫ klDiv (g ν) (μ ∗ₘ ν) dμ(g)`

(`MeasureTheory.Measure.countablePartitionEntropy_mconv_eq_add_lintegral_klDiv`).

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, second edition, Wiley, 2006,
  Theorem 5.4.3 (the cost of the wrong code), §2.3 (mutual information as a relative entropy) and
  Theorem 2.7.3 (concavity of entropy).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

/-- The contribution of one point to `TauCeti.countablePartitionEntropy_add_klDiv`: for masses
`p ≤ 1` and `0 < q ≤ 1`, `-p log p + q klFun (p / q) + p = p (-log q) + q`. -/
private theorem ofReal_negMulLog_add_klFun_div_mul_add {p q : ℝ≥0∞} (hp : p ≤ 1) (hq : q ≤ 1)
    (hq0 : q ≠ 0) :
    ENNReal.ofReal (negMulLog p.toReal) + ENNReal.ofReal (klFun (p / q).toReal) * q + p =
      atomInformation q * p + q := by
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  have hq' : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  have hpr : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp
  have hqr : q.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hq
  have hlog : 0 ≤ -log q.toReal := neg_nonneg.2 (log_nonpos ENNReal.toReal_nonneg hqr)
  have hk : 0 ≤ klFun (p / q).toReal := klFun_nonneg ENNReal.toReal_nonneg
  have hn : 0 ≤ negMulLog p.toReal := negMulLog_nonneg ENNReal.toReal_nonneg hpr
  have hreal : negMulLog p.toReal + klFun (p / q).toReal * q.toReal + p.toReal =
      -log q.toReal * p.toReal + q.toReal := by
    have := mul_klFun_div (p := p.toReal) (ENNReal.toReal_ne_zero.2 ⟨hq0, hq'⟩)
    rw [ENNReal.toReal_div, mul_comm (klFun _), this, negMulLog]
    ring
  calc ENNReal.ofReal (negMulLog p.toReal) + ENNReal.ofReal (klFun (p / q).toReal) * q + p
      = ENNReal.ofReal (negMulLog p.toReal + klFun (p / q).toReal * q.toReal + p.toReal) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add hn (by positivity), ENNReal.ofReal_mul hk, ENNReal.ofReal_toReal hp',
          ENNReal.ofReal_toReal hq']
    _ = atomInformation q * p + q := by
        rw [hreal, atomInformation_of_ne_zero hq0, ENNReal.ofReal_add (by positivity)
          (by positivity), ENNReal.ofReal_mul hlog, ENNReal.ofReal_toReal hp',
          ENNReal.ofReal_toReal hq']

/-- **Cross-entropy is entropy plus relative entropy.** For probability measures `p` and `q` on a
countable space, `H(p) + klDiv p q = ∑ₓ p{x} (-log q{x})`, with values in `[0, ∞]`. Both sides are
infinite when `q` does not charge a point charged by `p`. -/
theorem countablePartitionEntropy_add_klDiv (p q : Measure X) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] :
    countablePartitionEntropy p id + klDiv p q = ∫⁻ x, atomInformation (q {x}) ∂p := by
  by_cases hac : p ≪ q
  · have hsum (r : Measure X) [IsProbabilityMeasure r] : ∑' x, r {x} = 1 := by
      simpa using (lintegral_countable' (μ := r) fun _ ↦ 1).symm
    -- Add `1 = ∑ p{x} = ∑ q{x}` to both sides and compare the terms at each point.
    refine (ENNReal.add_left_inj ENNReal.one_ne_top).1 ?_
    nth_rw 1 [← hsum p]
    rw [← hsum q, klDiv_eq_lintegral_klFun_of_ac hac, lintegral_countable', lintegral_countable',
      countablePartitionEntropy_def, ← tsum_add, ← tsum_add, ← tsum_add]
    refine tsum_congr fun x ↦ ?_
    rw [Set.preimage_id, measureReal_def]
    by_cases hx : q {x} = 0
    · simp [hx, hac hx]
    · rw [Measure.rnDeriv_eq_measure_singleton_div hx (measure_ne_top q _)]
      exact ofReal_negMulLog_add_klFun_div_mul_add prob_le_one prob_le_one hx
  · -- Some point is charged by `p` but not by `q`, and has infinite information for `q`.
    obtain ⟨x, hqx, hpx⟩ : ∃ x, q {x} = 0 ∧ p {x} ≠ 0 := by
      by_contra! h
      exact hac (absolutelyContinuous_of_forall_singleton_eq_zero h)
    rw [klDiv_of_not_ac hac, add_top, eq_comm, lintegral_countable']
    exact tsum_eq_top_of_eq_top ⟨x, by simp [hqx, ENNReal.top_mul hpx]⟩

/-- **The entropy of a mixture.** For a probability measure `ρ` (or the zero measure) and a Markov
kernel `κ` into a countable space, the entropy of the mixture `m = κ ∘ₘ ρ` is the mean entropy of
its components plus the mean relative entropy of the components with respect to `m`, with values in
`[0, ∞]`. For a probability measure `ρ` the last term is the mutual information of the parameter
and the point. -/
theorem countablePartitionEntropy_comp_eq_add_lintegral_klDiv {S : Type*} [MeasurableSpace S]
    (ρ : Measure S) [IsZeroOrProbabilityMeasure ρ] (κ : Kernel S X) [IsMarkovKernel κ] :
    countablePartitionEntropy (κ ∘ₘ ρ) id =
      ∫⁻ s, countablePartitionEntropy (κ s) id ∂ρ + ∫⁻ s, klDiv (κ s) (κ ∘ₘ ρ) ∂ρ := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure ρ
  · simp
  have hm : Measurable fun x ↦ atomInformation ((κ ∘ₘ ρ) {x}) := measurable_of_countable _
  rw [← lintegral_add_left (κ.measurable_countablePartitionEntropy measurable_id),
    ← lintegral_atomInformation_eq_countablePartitionEntropy measurable_id]
  simp only [Set.preimage_id, id_eq, countablePartitionEntropy_add_klDiv]
  exact Measure.lintegral_bind κ.aemeasurable hm.aemeasurable

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {M : Type*} [Monoid M] [MeasurableSpace M] [Countable M] [MeasurableSingletonClass M]
  [IsLeftCancelMul M]

/-- **Entropy gained by convolution.** On a countable discrete left-cancellative monoid, the
entropy of `μ ∗ₘ ν` exceeds that of `ν` by the mean relative entropy, over `g ∼ μ`, of the left
translate of `ν` by `g` with respect to `μ ∗ₘ ν`. Here `μ` is a probability measure and `ν` a
probability measure or zero. -/
@[to_additive
  /-- **Entropy gained by convolution.** On a countable discrete left-cancellative additive monoid,
  the entropy of `μ ∗ ν` exceeds that of `ν` by the mean relative entropy, over `g ∼ μ`, of the
  left translate of `ν` by `g` with respect to `μ ∗ ν`. Here `μ` is a probability measure and
  `ν` a probability measure or zero. -/]
theorem countablePartitionEntropy_mconv_eq_add_lintegral_klDiv (μ ν : Measure M)
    [IsProbabilityMeasure μ] [IsZeroOrProbabilityMeasure ν] :
    countablePartitionEntropy (μ ∗ₘ ν) id =
      countablePartitionEntropy ν id + ∫⁻ g, klDiv (ν.map (g * ·)) (μ ∗ₘ ν) ∂μ := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure ν
  · simp
  -- Every left translate of `ν` has the entropy of `ν`, since left multiplication is injective.
  have htr (g : M) :
      countablePartitionEntropy (ν.map (g * ·)) id = countablePartitionEntropy ν id := by
    rw [← countablePartitionEntropy_comp_of_measurePreserving
      ((measurable_const_mul g).measurePreserving ν) measurable_id]
    exact countablePartitionEntropy_comp_of_injective id (mul_right_injective g)
  have h := countablePartitionEntropy_comp_eq_add_lintegral_klDiv μ (multiplicativeWalk ν)
  simpa only [bind_multiplicativeWalk, multiplicativeWalk_apply, htr, lintegral_const,
    measure_univ, mul_one] using h

end MeasureTheory.Measure
