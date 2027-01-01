/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.Kernel.Invariance

/-!
# Detailed balance for weighted counting measures and Green functions

On a discrete measurable space, possibly uncountable, let a Markov kernel be given by the transition
probabilities `p x y`, and let `w` be a weight on the states with values in `[0, ∞]`. The kernel is
reversible with respect to the measure with mass `w x` at every state `x` exactly when
`w x * p x y = w y * p y x` for every two states. On a countable space this is the singleton
criterion `ProbabilityTheory.Kernel.isReversible_iff_singleton`, which does not extend to all
measures and kernels on an uncountable space. The case where `w` is a probability mass function on a
countable space is `ProbabilityTheory.Kernel.isReversible_ofPMF_toMeasure_iff`.

Detailed balance passes to the powers of a kernel
(`ProbabilityTheory.Kernel.IsReversible.pow`), hence to its Green function `∑' n, (κ ^ n) x {y}`,
the expected number of visits to `y` of the chain started at `x`.

## Main results

* `ProbabilityTheory.Kernel.isReversible_ofPMF_withDensity_count_iff`: detailed balance for a
  weighted counting measure, state by state.
* `ProbabilityTheory.Kernel.IsReversible.mul_tsum_pow_apply_singleton`: detailed balance for the
  Green function.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- On a discrete measurable space, possibly uncountable, the kernel with transition probabilities
`p x y` is reversible with respect to counting measure weighted by `w` exactly when
`w x * p x y = w y * p y x` for every two states `x` and `y`. -/
theorem isReversible_ofPMF_withDensity_count_iff [DiscreteMeasurableSpace α] (p : α → PMF α)
    (w : α → ℝ≥0∞) :
    (ofPMF p).IsReversible (Measure.count.withDensity w) ↔ ∀ x y, w x * p x y = w y * p y x := by
  -- The flux from `A` to `B` is the double sum of the fluxes between their states.
  have hflux (A B : Set α) : ∫⁻ x in A, ofPMF p x B ∂(Measure.count.withDensity w) =
      ∑' x : A, ∑' y : B, w x * p x y := by
    rw [← lintegral_indicator .of_discrete, lintegral_withDensity_eq_lintegral_mul _ .of_discrete
      .of_discrete, lintegral_count, tsum_subtype A fun x => ∑' y : B, w x * p x y]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [Pi.mul_apply, Set.indicator_of_mem hx, Set.indicator_of_mem hx, ofPMF_apply,
        PMF.toMeasure_apply _ .of_discrete, ← tsum_subtype, ENNReal.tsum_mul_left]
    · simp [hx]
  refine ⟨fun h x y => ?_, fun h A B _ _ => ?_⟩
  · have hxy := h (measurableSet_singleton x) (measurableSet_singleton y)
    rw [hflux, hflux] at hxy
    simpa using hxy
  · rw [hflux, hflux, tsum_comm]
    exact tsum_congr fun y => tsum_congr fun x => h x y

/-- **Detailed balance for the Green function.** On a countable space, let a kernel `κ` be
reversible with respect to a measure `π`. Then `π {x}` times the expected number of visits to `y`
from `x` equals `π {y}` times the expected number of visits to `x` from `y`, counting time zero.
Both sides may be infinite. -/
theorem IsReversible.mul_tsum_pow_apply_singleton [Countable α] [MeasurableSingletonClass α]
    {κ : Kernel α α} {π : Measure α} (h : κ.IsReversible π) (x y : α) :
    π {x} * ∑' n, (κ ^ n) x {y} = π {y} * ∑' n, (κ ^ n) y {x} := by
  simp_rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => isReversible_iff_singleton.1 (h.pow n) x y

end ProbabilityTheory.Kernel
