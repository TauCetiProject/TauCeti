/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Future
public import TauCeti.InformationTheory.CondExpPartitionEntropy.SupInformation.Basic

/-!
# Information telescoping along itineraries

Let `T` be a measure-preserving map of a probability space and `a : X → ι` a measurable countable
label. The information of the atom of the length-`n` itinerary containing `x`,
`atomInformation (μ (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x}))`, that is
`-log μ(Pⁿ(x))`, telescopes almost everywhere into conditional informations given the future:

`-log μ(Pⁿ(x)) = ∑_{k < n} condInformation μ (futureMeasurableSpace T a (n - 1 - k)) a (T^[k] x)`

(`TauCeti.ae_atomInformation_iteratedPartitionLabel_eq_sum`). This is the pointwise form of the
entropy identity `TauCeti.countablePartitionEntropy_iteratedPartitionLabel_eq_sum` and the
starting point of the martingale proof of the Shannon–McMillan–Breiman theorem: the summands are
the conditional informations `g_j = condInformation μ (futureMeasurableSpace T a j) a` evaluated
along the orbit with `j = n - 1 - k`.

The step is the pointwise chain rule for information
`TauCeti.ae_atomInformation_inter_eq_add_condInformation`, applied to the atom of `a` and the atom
of the length-`n` itinerary of `T x` (`TauCeti.iteratedPartitionLabel_succ_preimage_singleton`).

## Main results

* `TauCeti.ae_atomInformation_iteratedPartitionLabel_succ`: one step of the telescoping.
* `TauCeti.ae_atomInformation_iteratedPartitionLabel_eq_sum`: the telescoped sum.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), proof of
  Theorem 4.3.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} {mX : MeasurableSpace X} {μ : Measure X}

section Itinerary

variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {T : X → X} {a : X → ι}

/-- **One step of the information telescoping.** For a measure-preserving map of a probability
space and a measurable countable label, almost everywhere
`-log μ(Pⁿ⁺¹(x)) = -log μ(Pⁿ(T x)) + condInformation μ (futureMeasurableSpace T a n) a x`. -/
theorem ae_atomInformation_iteratedPartitionLabel_succ [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (ha : Measurable a) (n : ℕ) :
    ∀ᵐ x ∂μ, atomInformation (μ (iteratedPartitionLabel T a (n + 1) ⁻¹'
        {iteratedPartitionLabel T a (n + 1) x})) =
      atomInformation (μ (iteratedPartitionLabel T a n ⁻¹'
        {iteratedPartitionLabel T a n (T x)})) +
        condInformation μ (futureMeasurableSpace T a n) a x := by
  have hn := measurable_iteratedPartitionLabel hT.measurable ha n
  filter_upwards [ae_atomInformation_inter_eq_add_condInformation (μ := μ)
    (b := fun y ↦ iteratedPartitionLabel T a n (T y)) (hn.comp hT.measurable)
    fun i ↦ ha (measurableSet_singleton i)] with x hx
  rw [iteratedPartitionLabel_succ_preimage_singleton, hx, futureMeasurableSpace_def]
  congr 2
  exact hT.measure_preimage (hn (measurableSet_singleton _)).nullMeasurableSet

/-- **Information telescoping.** For a measure-preserving map of a probability space and a
measurable countable label, almost everywhere the information `-log μ(Pⁿ(x))` of the atom of the
length-`n` itinerary containing `x` is
`∑_{k < n} condInformation μ (futureMeasurableSpace T a (n - 1 - k)) a (T^[k] x)`. -/
theorem ae_atomInformation_iteratedPartitionLabel_eq_sum [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (ha : Measurable a) (n : ℕ) :
    ∀ᵐ x ∂μ, atomInformation (μ (iteratedPartitionLabel T a n ⁻¹'
        {iteratedPartitionLabel T a n x})) =
      ∑ k ∈ Finset.range n,
        condInformation μ (futureMeasurableSpace T a (n - 1 - k)) a (T^[k] x) := by
  induction n with
  | zero =>
    exact Eventually.of_forall fun x ↦ by simp
  | succ n ih =>
    filter_upwards [ae_atomInformation_iteratedPartitionLabel_succ hT ha n,
      hT.quasiMeasurePreserving.ae ih] with x h₁ h₂
    rw [h₁, h₂, Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Nat.add_sub_cancel,
      Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    congr 2
    omega

end Itinerary

end TauCeti
