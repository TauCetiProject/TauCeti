/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.ShannonMcMillanBreiman
import TauCeti.MeasureTheory.Measure.Real

/-!
# The Shannon–McMillan–Breiman theorem in `ℝ≥0∞`

The Shannon–McMillan–Breiman theorem for a countable partition of finite entropy
(`TauCeti.ae_tendsto_neg_log_measureReal_div_informationRate`) is stated with the real
information `-log μ(Pⁿ(x))`, where `Pⁿ(x)` is the atom of the length-`n` itinerary containing `x`
and `log 0 = 0`. This file states it with the extended information
`TauCeti.atomInformation (μ (Pⁿ(x))) / n` in `ℝ≥0∞`, which is `∞` on atoms of measure zero, and
proves that the two forms agree: almost every point lies only in atoms of positive measure, where
`atomInformation (μ s) = ENNReal.ofReal (-log μ(s))`
(`TauCeti.atomInformation_div_eq_ofReal_neg_log_measureReal_div`). The limit is
`ENNReal.ofReal g_P` (`TauCeti.ae_tendsto_atomInformation_div_informationRate`), and for ergodic
`T` the entropy rate `h_μ(T, P)` itself
(`TauCeti.ae_tendsto_atomInformation_div_partitionEntropyRate`).

## Main results

* `TauCeti.atomInformation_div_eq_ofReal_neg_log_measureReal_div`: agreement of the extended and
  the real information quotients on sets of positive measure.
* `TauCeti.ae_tendsto_atomInformation_div_informationRate`,
  `TauCeti.ae_tendsto_atomInformation_div_partitionEntropyRate`: the theorem in `ℝ≥0∞`.

## Provenance

The statements for countable labels of finite entropy follow LMLExplore
(https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore contributors:
file `LMLExplore/InformationTheory/ShannonEntropy/ShannonMcMillanBreiman.lean`, declarations
`InformationTheory.exists_ae_tendsto_log_inv_wordProb_div` and
`InformationTheory.ae_tendsto_log_inv_wordProb_div_entropyRate`, which are in `ℝ≥0∞` and concern
the shift on the sequences of letters of a countable alphabet. The proof here is different: see
`TauCeti.Dynamics.Ergodic.MeasureEntropy.ShannonMcMillanBreiman`.
-/

public section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} {mX : MeasurableSpace X} {μ : Measure X}

/-- For a set `s` of positive measure and `n ≠ 0`, the extended information quotient
`atomInformation (μ s) / n` is `ENNReal.ofReal (-log μ(s) / n)`. For `n = 0` the left side is `∞`
unless `1 ≤ μ s`, while the right side is `0`. -/
theorem atomInformation_div_eq_ofReal_neg_log_measureReal_div {s : Set X} (hs : μ s ≠ 0) {n : ℕ}
    (hn : n ≠ 0) :
    atomInformation (μ s) / n = ENNReal.ofReal (-log (μ.real s) / n) := by
  rw [atomInformation_of_ne_zero hs, measureReal_def,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)), ENNReal.ofReal_natCast]

section SMB

variable [MeasurableSpace ι] {T : X → X} {a : X → ι}

/-- **The Shannon–McMillan–Breiman theorem in `ℝ≥0∞`.** For a measure-preserving map `T` of a
probability space and a measurable label `a` with countably many values and finite entropy,
`atomInformation (μ (Pⁿ(x))) / n` converges almost everywhere to
`ENNReal.ofReal (TauCeti.informationRate μ T a x)`. -/
theorem ae_tendsto_atomInformation_div_informationRate [Countable ι] [MeasurableSingletonClass ι]
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (ha : Measurable a)
    (hfin : countablePartitionEntropy μ a ≠ ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦
        atomInformation (μ (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x})) /
          n) atTop (𝓝 (ENNReal.ofReal (informationRate μ T a x))) := by
  have hpos : ∀ᵐ x ∂μ, ∀ n,
      μ.real (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x}) ≠ 0 :=
    ae_all_iff.2 fun n ↦ ae_measureReal_preimage_ne_zero
  filter_upwards [ae_tendsto_neg_log_measureReal_div_informationRate hT ha hfin, hpos]
    with x hx hpos
  refine ((ENNReal.continuous_ofReal.tendsto _).comp hx).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hμ : μ (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x}) ≠ 0 :=
    fun h ↦ hpos n (by simp [Measure.real, h])
  rw [Function.comp_apply, atomInformation_div_eq_ofReal_neg_log_measureReal_div hμ hn]

/-- **The Shannon–McMillan–Breiman theorem in `ℝ≥0∞`, ergodic form.** For an ergodic
measure-preserving map `T` of a probability space and a measurable label `a` with countably many
values and finite entropy, `atomInformation (μ (Pⁿ(x))) / n` converges almost everywhere to the
entropy rate `h_μ(T, P)`. -/
theorem ae_tendsto_atomInformation_div_partitionEntropyRate [Countable ι]
    [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] (hT : Ergodic T μ) (ha : Measurable a)
    (hfin : countablePartitionEntropy μ a ≠ ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦
        atomInformation (μ (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x})) /
          n) atTop (𝓝 (partitionEntropyRate μ T a)) := by
  filter_upwards [ae_tendsto_atomInformation_div_informationRate hT.toMeasurePreserving ha hfin,
    informationRate_ae_eq_partitionEntropyRate hT ha hfin] with x hx hc
  rwa [hc, ENNReal.ofReal_toReal (ne_top_of_le_ne_top hfin (partitionEntropyRate_le μ T a))] at hx

end SMB

end TauCeti
