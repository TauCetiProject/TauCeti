/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.InformationTheory.PartitionEntropy
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Partition entropy of a mixture of probability measures

For probability measures `μ`, `ν` and `a ∈ [0, 1]` (in `ℝ≥0∞`), write `m = a • μ + (1 - a) • ν`
for their mixture. For a countable label `ξ`, concavity of `negMulLog` gives
`a H_μ(ξ) + (1 - a) H_ν(ξ) ≤ H_m(ξ)`. For a measurable `ξ`, subadditivity of `negMulLog`
(`Real.negMulLog_add_le`) with `negMulLog (x * y) = y negMulLog x + x negMulLog y` gives the
reverse inequality up to the bounded error `binEntropy a = negMulLog a + negMulLog (1 - a)`.
More generally, for a Markov kernel `κ` and a probability measure `ρ` on its parameter space,
Jensen's inequality for `negMulLog` shows that a measurable countable label has at least the
average entropy `∫⁻ s, H_{κ s}(ξ) ∂ρ` under the mixture `κ ∘ₘ ρ`. In particular a mixture of
injective images of one measure on a countable discrete space has at least its entropy.

## Main results

* `TauCeti.mul_add_mul_le_countablePartitionEntropy_smul_add_smul`:
  `a H_μ(ξ) + (1 - a) H_ν(ξ) ≤ H_m(ξ)`.
* `TauCeti.countablePartitionEntropy_smul_add_smul_le`:
  `H_m(ξ) ≤ a H_μ(ξ) + (1 - a) H_ν(ξ) + binEntropy a`.
* `TauCeti.lintegral_countablePartitionEntropy_le_countablePartitionEntropy_comp`:
  `∫⁻ s, H_{κ s}(ξ) ∂ρ ≤ H_{κ ∘ₘ ρ}(ξ)`.
* `TauCeti.countablePartitionEntropy_le_countablePartitionEntropy_comp_of_injective`:
  `H(τ) ≤ H(κ ∘ₘ ρ)` when every `κ s` is the image of `τ` under an injection.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, Problem 4.6, p. 130.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} {mX : MeasurableSpace X} {μ ν : Measure X} {a : ℝ≥0∞}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The weighted per-cell entropy sum of `a • μ + (1 - a) • ν` moves across `ENNReal.ofReal`. -/
private theorem ofReal_mul_negMulLog_add_mul_negMulLog (ha : a ≤ 1) (s : Set X) :
    ENNReal.ofReal (a.toReal * negMulLog (μ.real s) + (1 - a).toReal * negMulLog (ν.real s)) =
      a * ENNReal.ofReal (negMulLog (μ.real s)) +
        (1 - a) * ENNReal.ofReal (negMulLog (ν.real s)) := by
  have hp := negMulLog_nonneg measureReal_nonneg (measureReal_le_one (μ := μ) (s := s))
  have hq := negMulLog_nonneg measureReal_nonneg (measureReal_le_one (μ := ν) (s := s))
  simp [ENNReal.ofReal_add, ENNReal.ofReal_mul, mul_nonneg, hp, hq,
    ha.trans_lt ENNReal.one_lt_top |>.ne]

/-- **Concavity.** The entropy of a label under a mixture is at least the mixture of its
entropies: `a H_μ(ξ) + (1 - a) H_ν(ξ) ≤ H_{a μ + (1 - a) ν}(ξ)`. -/
theorem mul_add_mul_le_countablePartitionEntropy_smul_add_smul (ha : a ≤ 1) (ξ : X → ι) :
    a * countablePartitionEntropy μ ξ + (1 - a) * countablePartitionEntropy ν ξ ≤
      countablePartitionEntropy (a • μ + (1 - a) • ν) ξ := by
  have ha' : a ≠ ∞ := ha.trans_lt ENNReal.one_lt_top |>.ne
  have hsum : a.toReal + (1 - a).toReal = 1 := by
    rw [← ENNReal.toReal_add ha' (by simp), add_tsub_cancel_of_le ha, ENNReal.toReal_one]
  simp only [countablePartitionEntropy_def, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun i ↦ ?_
  rw [← ofReal_mul_negMulLog_add_mul_negMulLog ha,
    TauCeti.MeasureTheory.measureReal_smul_add_smul_apply ha' (by simp)]
  exact ENNReal.ofReal_le_ofReal (concaveOn_negMulLog.2 measureReal_nonneg measureReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hsum)

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

/-- **Bounded defect.** The entropy of a measurable label under a mixture exceeds the mixture of
its entropies by at most the binary entropy `binEntropy a = negMulLog a + negMulLog (1 - a)`. -/
theorem countablePartitionEntropy_smul_add_smul_le (ha : a ≤ 1) {ξ : X → ι} (hξ : Measurable ξ) :
    countablePartitionEntropy (a • μ + (1 - a) • ν) ξ ≤
      a * countablePartitionEntropy μ ξ + (1 - a) * countablePartitionEntropy ν ξ +
        ENNReal.ofReal (binEntropy a.toReal) := by
  have ha' : a ≠ ∞ := ha.trans_lt ENNReal.one_lt_top |>.ne
  have hα0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hβ0 : 0 ≤ (1 - a).toReal := ENNReal.toReal_nonneg
  have hα := negMulLog_nonneg hα0 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa))
  have hβ := negMulLog_nonneg hβ0 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp))
  have hcell : ∀ i, ENNReal.ofReal (negMulLog ((a • μ + (1 - a) • ν).real (ξ ⁻¹' {i}))) ≤
      a * ENNReal.ofReal (negMulLog (μ.real (ξ ⁻¹' {i}))) +
        (1 - a) * ENNReal.ofReal (negMulLog (ν.real (ξ ⁻¹' {i}))) +
          (ENNReal.ofReal (negMulLog a.toReal) * μ (ξ ⁻¹' {i}) +
            ENNReal.ofReal (negMulLog (1 - a).toReal) * ν (ξ ⁻¹' {i})) := fun i ↦ by
    have hp0 := measureReal_nonneg (μ := μ) (s := ξ ⁻¹' {i})
    have hq0 := measureReal_nonneg (μ := ν) (s := ξ ⁻¹' {i})
    have hreal : negMulLog ((a • μ + (1 - a) • ν).real (ξ ⁻¹' {i})) ≤
        a.toReal * negMulLog (μ.real (ξ ⁻¹' {i})) +
          (1 - a).toReal * negMulLog (ν.real (ξ ⁻¹' {i})) +
          (negMulLog a.toReal * μ.real (ξ ⁻¹' {i}) +
            negMulLog (1 - a).toReal * ν.real (ξ ⁻¹' {i})) := by
      rw [TauCeti.MeasureTheory.measureReal_smul_add_smul_apply ha' (by simp)]
      refine (negMulLog_add_le (mul_nonneg hα0 hp0) (mul_nonneg hβ0 hq0)).trans_eq ?_
      rw [negMulLog_mul, negMulLog_mul]
      ring
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    have hc := negMulLog_nonneg hp0 (measureReal_le_one (μ := μ))
    have hd := negMulLog_nonneg hq0 (measureReal_le_one (μ := ν))
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ofReal_mul_negMulLog_add_mul_negMulLog ha]
    simp [ENNReal.ofReal_add, ENNReal.ofReal_mul, mul_nonneg, hα, hβ, ofReal_measureReal]
  have hsub : (1 - a).toReal = 1 - a.toReal := by simp [ENNReal.toReal_sub_of_le ha]
  simp only [countablePartitionEntropy_def]
  refine (tsum_le_tsum hcell).trans_eq ?_
  simp [tsum_add, ENNReal.tsum_mul_left, tsum_measure_preimage_singleton_eq_measure_univ hξ,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← hsub, ENNReal.ofReal_add hα hβ]

/-- **Concavity for kernel mixtures.** The entropy of a measurable countable label under the
mixture `κ ∘ₘ ρ` of the probability measures `κ s` is at least its average entropy under them,
`∫⁻ s, H_{κ s}(ξ) ∂ρ ≤ H_{κ ∘ₘ ρ}(ξ)`, whether or not these entropies are finite. -/
theorem lintegral_countablePartitionEntropy_le_countablePartitionEntropy_comp {S : Type*}
    [MeasurableSpace S] (ρ : Measure S) [IsZeroOrProbabilityMeasure ρ] (κ : Kernel S X)
    [IsMarkovKernel κ] {ξ : X → ι} (hξ : Measurable ξ) :
    ∫⁻ s, countablePartitionEntropy (κ s) ξ ∂ρ ≤ countablePartitionEntropy (κ ∘ₘ ρ) ξ := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure ρ
  · simp
  have hA (i : ι) : MeasurableSet (ξ ⁻¹' {i}) := hξ (measurableSet_singleton i)
  have hf (i : ι) : Measurable fun s ↦ (κ s).real (ξ ⁻¹' {i}) :=
    (κ.measurable_coe (hA i)).ennreal_toReal
  have hm (i : ι) :
      AEMeasurable (fun s ↦ ENNReal.ofReal (negMulLog ((κ s).real (ξ ⁻¹' {i})))) ρ :=
    (continuous_negMulLog.measurable.comp (hf i)).ennreal_ofReal.aemeasurable
  simp only [countablePartitionEntropy_def]
  rw [lintegral_tsum hm]
  refine tsum_le_tsum fun i ↦ ?_
  -- Jensen's inequality for the concave `negMulLog`, atom by atom.
  have hmem (s : S) : (κ s).real (ξ ⁻¹' {i}) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hg (s : S) : negMulLog ((κ s).real (ξ ⁻¹' {i})) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨negMulLog_nonneg (hmem s).1 (hmem s).2,
      (negMulLog_le_one_sub_self (hmem s).1).trans (by linarith [(hmem s).1])⟩
  have hfi : Integrable (fun s ↦ (κ s).real (ξ ⁻¹' {i})) ρ :=
    .of_mem_Icc 0 1 (hf i).aemeasurable (.of_forall hmem)
  have hgi : Integrable (fun s ↦ negMulLog ((κ s).real (ξ ⁻¹' {i}))) ρ :=
    .of_mem_Icc 0 1 (continuous_negMulLog.measurable.comp (hf i)).aemeasurable (.of_forall hg)
  have hmix : (κ ∘ₘ ρ).real (ξ ⁻¹' {i}) = ∫ s, (κ s).real (ξ ⁻¹' {i}) ∂ρ := by
    simp only [measureReal_def]
    rw [Measure.bind_apply (hA i) κ.aemeasurable, integral_toReal
      (κ.measurable_coe (hA i)).aemeasurable (.of_forall fun s ↦ measure_lt_top _ _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (.of_forall fun s ↦ (hg s).1), hmix]
  exact ENNReal.ofReal_le_ofReal (concaveOn_negMulLog.le_map_integral
    continuous_negMulLog.continuousOn isClosed_Ici (.of_forall fun s ↦ (hmem s).1) hfi hgi)

/-- **Mixtures of injective images.** A mixture `κ ∘ₘ ρ` of injective images `κ s = τ.map (e s)`
of a measure `τ` on a countable discrete space has at least the entropy of `τ`, since each `κ s`
has the entropy of `τ`. -/
theorem countablePartitionEntropy_le_countablePartitionEntropy_comp_of_injective {S N N' : Type*}
    [MeasurableSpace S] [MeasurableSpace N] [Countable N] [MeasurableSingletonClass N]
    [MeasurableSpace N'] [Countable N'] [MeasurableSingletonClass N'] (τ : Measure N)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (κ : Kernel S N') [IsMarkovKernel κ]
    {e : S → N → N'} (he : ∀ s, Function.Injective (e s)) (hκ : ∀ s, κ s = τ.map (e s)) :
    countablePartitionEntropy τ id ≤ countablePartitionEntropy (κ ∘ₘ ρ) id := by
  have htr (s : S) : countablePartitionEntropy (κ s) id = countablePartitionEntropy τ id := by
    rw [hκ, ← countablePartitionEntropy_comp_of_measurePreserving
      ((measurable_of_countable (e s)).measurePreserving τ) measurable_id]
    exact countablePartitionEntropy_comp_of_injective id (he s)
  calc
    _ = ∫⁻ s, countablePartitionEntropy (κ s) id ∂ρ := by
      simp only [htr, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_countablePartitionEntropy_le_countablePartitionEntropy_comp ρ κ measurable_id

end TauCeti
