/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Stationary Markov path laws

A homogeneous chain started from a finite invariant measure has a shift-invariant path law.
Conversely, shift invariance of its path law forces invariance of the initial measure, by
comparing the time-zero and time-one marginals. Thus kernel invariance characterizes
stationarity of the entire process, not just equality of its one-time marginals.

The result transfers to any realization of the chain: shifting its random path by any
number of steps preserves its law. Together with invariance of product measures for parallel
kernels, this gives stationary independent product chains. Stationarity here does not assert
convergence to equilibrium. No countability, irreducibility, aperiodicity, or probability
normalization is required.

Since every coordinate of the stationary chain has the law of the initial measure, a function of
the state at a fixed time has the same integral as the function itself, and is in `Lᵖ` whenever
the function is in `Lᵖ` of the initial measure
(`Invariant.integral_comp_eval_markovChainLaw`, `Invariant.memLp_comp_eval_markovChainLaw`).

For a reversible measure, `IsReversible.markovChainLaw_restrict_map_eval_one` gives the
time-one marginal after restricting the initial state to a measurable set. Its density
is the transition probability into that set.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §1.7.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] {κ : Kernel α α} [IsMarkovKernel κ]
  {ν : Measure α} [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
/-- Every coordinate of a homogeneous chain started from an invariant measure has that law. -/
theorem Invariant.markovChainLaw_map_eval_of_stationary (hν : κ.Invariant ν) (n : ℕ) :
    (markovChainLaw ν κ).map (fun x ↦ x n) = ν := by
  induction n with
  | zero => exact markovChainLaw_map_eval_zero _ _
  | succ n ih => rw [markovChainLaw_map_eval_succ, ih, hν.def]

omit [IsFiniteMeasure ν] in
/-- Started from an invariant measure `ν`, a function of the state at time `n` has the integral of
the function against `ν`. -/
theorem Invariant.integral_comp_eval_markovChainLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hν : κ.Invariant ν) {h : α → E} (hh : AEStronglyMeasurable h ν) (n : ℕ) :
    ∫ ω, h (ω n) ∂markovChainLaw ν κ = ∫ y, h y ∂ν := by
  rw [← hν.markovChainLaw_map_eval_of_stationary n] at hh
  conv_rhs => rw [← hν.markovChainLaw_map_eval_of_stationary n]
  exact (integral_map (measurable_pi_apply n).aemeasurable hh).symm

omit [IsFiniteMeasure ν] in
/-- Started from an invariant measure `ν`, a function of the state at time `n` is in `Lᵖ` when the
function is in `Lᵖ(ν)`. -/
theorem Invariant.memLp_comp_eval_markovChainLaw {E : Type*} [NormedAddCommGroup E]
    (hν : κ.Invariant ν) {h : α → E} {p : ENNReal} (hh : MemLp h p ν) (n : ℕ) :
    MemLp (fun ω : ℕ → α ↦ h (ω n)) p (markovChainLaw ν κ) := by
  rw [← hν.markovChainLaw_map_eval_of_stationary n] at hh
  exact hh.comp_of_map (measurable_pi_apply n).aemeasurable

omit [IsFiniteMeasure ν] in
/-- For a reversible chain, restricting the initial state to `A` gives a time-one law
with density `x ↦ κ x A` with respect to the initial measure. -/
theorem IsReversible.markovChainLaw_restrict_map_eval_one (hrev : κ.IsReversible ν)
    {A : Set α} (hA : MeasurableSet A) :
    ((markovChainLaw ν κ).restrict ((fun ω ↦ ω 0) ⁻¹' A)).map (fun ω ↦ ω 1) =
      ν.withDensity (fun x ↦ κ x A) := by
  ext B hB
  have h₀ : MeasurableSet[Filtration.piLE 0] ((fun ω : ℕ → α ↦ ω 0) ⁻¹' A) :=
    hA.preimage (Filtration.adapted_piLE 0)
  rw [Measure.map_apply (measurable_pi_apply 1) hB,
    Measure.restrict_apply (hB.preimage (measurable_pi_apply 1)), Set.inter_comm]
  rw [Measure.markovChainLaw_inter_preimage_eval_add ν κ 0 1 h₀ hB, pow_one]
  rw [← setLIntegral_map hA (κ.measurable_coe hB) (measurable_pi_apply 0),
    markovChainLaw_map_eval_zero, withDensity_apply _ hB, hrev hA hB]

/-- Starting a homogeneous chain from an invariant finite measure makes the one-sided
path shift measure preserving. -/
theorem Invariant.measurePreserving_shift_markovChainLaw (hν : κ.Invariant ν) :
    MeasurePreserving (shift α) (markovChainLaw ν κ) (markovChainLaw ν κ) := by
  refine ⟨measurable_shift, ?_⟩
  simpa only [Function.iterate_one, pow_one, hν.def] using
    ν.markovChainLaw_map_shift_iterate κ 1

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- The path law of a homogeneous chain with a finite initial measure is stationary exactly
when that initial measure is invariant for the transition kernel. -/
theorem measurePreserving_shift_markovChainLaw_iff (ν : Measure α) [IsFiniteMeasure ν]
    (κ : Kernel α α) [IsMarkovKernel κ] :
    MeasurePreserving (shift α) (markovChainLaw ν κ) (markovChainLaw ν κ) ↔ κ.Invariant ν := by
  refine ⟨fun h => ?_, Kernel.Invariant.measurePreserving_shift_markovChainLaw⟩
  have hzero := congrArg (fun ρ : Measure (ℕ → α) => ρ.map (fun x => x 0)) h.map_eq
  rw [Measure.map_map (measurable_pi_apply 0) measurable_shift] at hzero
  rw [Kernel.Invariant]
  simpa only [Function.comp_def, shift_apply, zero_add,
    markovChainLaw_map_eval_succ, pow_one, markovChainLaw_map_eval_zero] using hzero

end MeasureTheory.Measure

namespace ProbabilityTheory.HasLaw

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
  {κ : Kernel α α} [IsMarkovKernel κ] {ν : Measure α} [IsFiniteMeasure ν]
  {P : Measure Ω} {X : ℕ → Ω → α}

/-- Every time shift of an arbitrary realization of a chain started from an invariant finite
measure has the original full path law. -/
theorem processShift_markovChainLaw
    (hX : HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) P)
    (hν : κ.Invariant ν) (n : ℕ) :
    HasLaw (processShift X n) (markovChainLaw ν κ) P := by
  rw [processShift_eq_shift_iterate]
  exact ((hν.measurePreserving_shift_markovChainLaw.iterate n).hasLaw).fun_comp hX

end ProbabilityTheory.HasLaw
