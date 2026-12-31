/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.Posterior

/-!
# Reversibility and posterior kernels

On a nonempty standard Borel space, a Markov kernel is reversible for a finite measure `π`
exactly when it preserves `π` and its posterior under `π` agrees with it almost everywhere.
The almost-everywhere qualification allows arbitrary posterior values at states of zero mass.
At a state of positive mass a reversible Markov kernel is therefore its own posterior
(`ProbabilityTheory.Kernel.IsReversible.posterior_apply_of_ne_zero`). When the measure charges
every state the two kernels are equal (`ProbabilityTheory.Kernel.IsReversible.posterior_eq`), so
reversing the stationary chain in time gives back the same kernel, as for Metropolis chains and
their target laws.

This posterior characterization builds on the two-time law symmetry criterion
`ProbabilityTheory.Kernel.isReversible_iff_map_swap_compProd_eq` in
`TauCeti.Probability.Kernel.Invariance`. It uses
`ProbabilityTheory.Kernel.Invariant.compProd_posterior_eq_map_swap` and Mathlib's
`ae_eq_posterior_of_compProd_eq` to connect setwise detailed balance to time reversal without
a countability assumption on the state space.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {E : Type*} [MeasurableSpace E] {κ : Kernel E E} {π : Measure E}
  [IsFiniteMeasure π]

/-- A Markov kernel is reversible for a finite measure exactly when the measure is invariant
and the posterior kernel agrees with the original kernel almost everywhere for that measure. -/
theorem isReversible_iff_invariant_and_ae_eq_posterior [StandardBorelSpace E] [Nonempty E]
    [IsMarkovKernel κ] :
    κ.IsReversible π ↔ κ.Invariant π ∧ κ†π =ᵐ[π] κ := by
  constructor
  · intro h
    have hi := h.invariant
    refine ⟨hi, ?_⟩
    have hp : κ =ᵐ[κ ∘ₘ π] κ†π := ae_eq_posterior_of_compProd_eq (by
      rw [hi.def, (isReversible_iff_map_swap_compProd_eq.mp h)])
    rw [hi.def] at hp
    exact hp.symm
  · rintro ⟨hi, hp⟩
    apply isReversible_iff_map_swap_compProd_eq.mpr
    calc
      (π ⊗ₘ κ).map Prod.swap = π ⊗ₘ κ†π :=
        hi.compProd_posterior_eq_map_swap.symm
      _ = π ⊗ₘ κ := Measure.compProd_congr hp

/-- A Markov kernel reversible for a finite measure `π` agrees with its posterior under `π` at
every state of positive mass. -/
theorem IsReversible.posterior_apply_of_ne_zero [StandardBorelSpace E] [IsMarkovKernel κ]
    (h : κ.IsReversible π) {x : E} (hx : π {x} ≠ 0) :
    letI : Nonempty E := ⟨x⟩
    (κ†π) x = κ x := by
  let : Nonempty E := ⟨x⟩
  have hae : κ†π =ᵐ[π] κ := (isReversible_iff_invariant_and_ae_eq_posterior.mp h).2
  by_contra hne
  exact hx (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hae))

/-- A Markov kernel reversible for a finite measure `π` that charges every state is its own
posterior under `π`. -/
theorem IsReversible.posterior_eq [StandardBorelSpace E] [Nonempty E] [IsMarkovKernel κ]
    (h : κ.IsReversible π) (hπ : ∀ x, π {x} ≠ 0) : κ†π = κ :=
  Kernel.ext fun x ↦ h.posterior_apply_of_ne_zero (hπ x)

end ProbabilityTheory.Kernel
