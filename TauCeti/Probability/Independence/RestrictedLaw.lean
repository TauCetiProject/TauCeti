/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw

/-!
# Product laws from restricted laws

Let `m` be a sub-σ-algebra of known events, let `F` be a set, and let `Y` be a random variable
with the following property: for every `B` in `m`, it has the law `P (B ∩ F) • ν` under the
restriction of the measure `P` to `B ∩ F`. If `F` holds almost surely and `P` is a
probability measure, then `Y` is independent of `m`
(`ProbabilityTheory.indep_comap_of_forall_hasLaw_restrict_inter`). In general `Y` may be meaningful
only on `F`; for example, `F` is the event that a stopping time is finite and `Y` is the path after
this time. Then on `A ∩ F`, for an event `A` of `m`, the joint law of `Y` and of a variable known
to `m` is still a product measure, if `A ∩ F` has finite measure.

## Main results

* `ProbabilityTheory.map_restrict_prodMk_eq_prod_of_forall_hasLaw_restrict_inter`: if `A` is in
  `m` and `A ∩ F` has finite measure, then under `P` restricted to `A ∩ F` the joint law of an
  `m`-measurable `Z` and of `Y` is the product of the law of `Z` and `ν`.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {Ω α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Suppose that for every event `B` of a sub-σ-algebra `m` the variable `Y` has the law
`P (B ∩ F) • ν` under `P` restricted to `B ∩ F`. Let `Z` be `m`-measurable and `A` an event of `m`
for which `A ∩ F` has finite measure. Then the joint law of `Z` and `Y` under `P` restricted to
`A ∩ F` is the product of the law of `Z` and `ν`. The set `F` does not have to be measurable, and
the measure `P` does not have to be finite. -/
theorem map_restrict_prodMk_eq_prod_of_forall_hasLaw_restrict_inter {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ν : Measure β} {Y : Ω → β} {Z : Ω → α} {A F : Set Ω}
    [IsFiniteMeasure (P.restrict (A ∩ F))] (hm : m ≤ mΩ)
    (h : ∀ B, MeasurableSet[m] B → HasLaw Y (P (B ∩ F) • ν) (P.restrict (B ∩ F)))
    (hZ : Measurable[m] Z) (hA : MeasurableSet[m] A) :
    (P.restrict (A ∩ F)).map (fun ω ↦ (Z ω, Y ω)) = ((P.restrict (A ∩ F)).map Z).prod ν := by
  rcases eq_or_ne (P (A ∩ F)) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  -- comparing total masses, `ν` is a probability measure
  have hν : P (A ∩ F) = P (A ∩ F) * ν univ := by
    simpa using (h A hA).measure_eq (p := fun _ ↦ True) .univ
  have : IsProbabilityMeasure ν :=
    ⟨(ENNReal.mul_eq_left h0 (isFiniteMeasure_restrict.1 ‹_›)).1 hν.symm⟩
  have hZ' : Measurable Z := hZ.mono hm le_rfl
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  -- `Y` has the law `ν` on the event `{Z ∈ s} ∩ A` of `m`
  have hB := h _ ((hZ hs).inter hA)
  have hBt : _ = (P (Z ⁻¹' s ∩ A ∩ F) • ν) t := hB.measure_eq (p := (· ∈ t)) ht
  rw [inter_assoc, ← Measure.restrict_restrict (hZ' hs), Measure.restrict_apply' (hZ' hs),
    inter_comm {ω | Y ω ∈ t}, smul_apply, smul_eq_mul] at hBt
  rw [Measure.map_apply_of_aemeasurable (hZ'.aemeasurable.prodMk (h A hA).aemeasurable)
      (hs.prod ht), Measure.map_apply hZ' hs, Measure.restrict_apply (hZ' hs), mk_preimage_prod]
  exact hBt

end ProbabilityTheory
