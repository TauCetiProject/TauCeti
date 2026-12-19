/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.BorelCantelli
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Independence.Basic

/-!
# Borel–Cantelli for independent observations

For independent observations, visits to prescribed measurable sets almost surely stop exactly
when the visit probabilities are summable. The sets can vary with the index, as happens when
truncating a series at a growing threshold. Almost everywhere measurable observations suffice
even on a probability space that is not complete.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

/-- **Borel–Cantelli for independent observations.** The probabilities of the events
`X i ∈ s i` are summable if and only if almost surely only finitely many of them occur. -/
theorem iIndepFun.summable_measureReal_preimage_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {β : ℕ → Type*} [∀ i, MeasurableSpace (β i)] {X : ∀ i, Ω → β i}
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    {s : ∀ i, Set (β i)} (hs : ∀ i, MeasurableSet (s i)) :
    (Summable fun i ↦ μ.real (X i ⁻¹' s i)) ↔ ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, X i ω ∉ s i := by
  have := hind.isProbabilityMeasure
  constructor
  · intro h
    exact TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le
      (s := fun i ↦ X i ⁻¹' s i) h (Eventually.of_forall fun _ ↦ le_rfl)
  intro h
  -- Apply the second lemma to genuine measurable events on the original space.
  let Y (i : ℕ) := (hX i).mk (X i)
  have heq (i : ℕ) : X i =ᵐ[μ] Y i := (hX i).ae_eq_mk
  let A (i : ℕ) := Y i ⁻¹' s i
  have hA (i : ℕ) : MeasurableSet (A i) := (hX i).measurable_mk (hs i)
  have hnull : μ (limsup A atTop) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h, ae_all_iff.2 heq] with ω hω hxy
    rw [mem_limsup_iff_frequently_mem, not_frequently]
    simpa only [A, Set.mem_preimage, hxy] using hω
  have hfin : ∑' i, μ (A i) ≠ ∞ := by
    intro htop
    exact zero_ne_one (hnull.symm.trans
      (measure_limsup_eq_one hA ((hind.congr heq).iIndepSet_preimage hs) htop))
  refine (ENNReal.summable_toReal hfin).congr fun i ↦ ?_
  exact measureReal_congr ((heq i).symm.preimage (s i))

end ProbabilityTheory
