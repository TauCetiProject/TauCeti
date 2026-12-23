/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# The strong Markov property for nonnegative functionals of the future path

Let `τ` be a stopping time of the natural filtration on path space, `A` an event of the σ-algebra
of `τ`, and `g ≥ 0` a measurable function of paths. Write `θ_τ` for the path seen from time `τ`
and `X τ` for the state at time `τ`. The strong Markov property gives
`∫_{A ∩ {τ < ∞}} g ∘ θ_τ dℙ_ν = ∫_{A ∩ {τ < ∞}} E_{X τ} g dℙ_ν`: the mean of a functional of the
future path is the mean of its value for the chain started at `X τ`.

## Main statements

* `MeasureTheory.Measure.setLIntegral_stoppedValue_shift_iterate_markovChainLaw`: the identity
  above, for every initial measure `ν`.
-/

public section

open ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) (κ : Kernel α α) [IsMarkovKernel κ]
  {τ : (ℕ → α) → WithTop ℕ}

/-- The strong Markov property for nonnegative functionals, for a finite initial measure. -/
private theorem setLIntegral_stoppedValue_shift_iterate_markovChainLaw_of_isFiniteMeasure
    [IsFiniteMeasure ν] (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α)) τ)
    {A : Set (ℕ → α)} (hA : MeasurableSet[hτ.measurableSpace] A) {g : (ℕ → α) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x in A ∩ {x | τ x ≠ ⊤}, g (stoppedValue (fun n => (shift α)^[n]) τ x)
        ∂markovChainLaw ν κ =
      ∫⁻ x in A ∩ {x | τ x ≠ ⊤},
        ∫⁻ w, g w ∂markovChainLaw (Measure.dirac (stoppedValue (fun n x => x n) τ x)) κ
        ∂markovChainLaw ν κ := by
  have hθ : Measurable (stoppedValue (fun n => (shift α)^[n]) τ) :=
    measurable_stoppedValue_of_countable (fun n => measurable_shift_iterate n) hτ.measurable'
  have hX : Measurable (stoppedValue (fun n (x : ℕ → α) => x n) τ) :=
    (Filtration.adapted_piLE.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
  rw [← lintegral_map hg hθ, markovChainLaw_restrict_map_stoppedValue_shift_iterate ν κ hτ hA,
    markovChainLaw_eq_comp, lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable,
    lintegral_map hg.lintegral_kernel hX]
  simp only [Kernel.markovChainKernel_apply]

/-- **The strong Markov property, for nonnegative functionals.** For a stopping time `τ` of the
natural filtration, an event `A` of the σ-algebra of `τ` and a measurable `g ≥ 0` on paths, the
integral of `g` of the future path `θ_τ X` over `A ∩ {τ < ∞}` is the integral over the same event
of the mean of `g` for the chain started at `X τ`. This holds for every initial measure. -/
theorem setLIntegral_stoppedValue_shift_iterate_markovChainLaw
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => α)) τ)
    {A : Set (ℕ → α)} (hA : MeasurableSet[hτ.measurableSpace] A) {g : (ℕ → α) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x in A ∩ {x | τ x ≠ ⊤}, g (stoppedValue (fun n => (shift α)^[n]) τ x)
        ∂markovChainLaw ν κ =
      ∫⁻ x in A ∩ {x | τ x ≠ ⊤},
        ∫⁻ w, g w ∂markovChainLaw (Measure.dirac (stoppedValue (fun n x => x n) τ x)) κ
        ∂markovChainLaw ν κ := by
  have hS : MeasurableSet (A ∩ {x | τ x ≠ ⊤}) :=
    hτ.measurableSpace_le _ hA |>.inter ((measurableSet_singleton ⊤).preimage hτ.measurable').compl
  have hθ : Measurable (stoppedValue (fun n => (shift α)^[n]) τ) :=
    measurable_stoppedValue_of_countable (fun n => measurable_shift_iterate n) hτ.measurable'
  have hX : Measurable (stoppedValue (fun n (x : ℕ → α) => x n) τ) :=
    (Filtration.adapted_piLE.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
  have hint : Measurable fun x =>
      ∫⁻ w, g w ∂markovChainLaw (Measure.dirac (stoppedValue (fun n x => x n) τ x)) κ := by
    simpa only [Kernel.markovChainKernel_apply, Function.comp_def] using
      (hg.lintegral_kernel (κ := κ.markovChainKernel)).comp hX
  have hgθ : Measurable fun x => g (stoppedValue (fun n => (shift α)^[n]) τ x) := hg.comp hθ
  -- Both sides are linear in the initial measure, and the identity holds from each state.
  rw [← lintegral_indicator hS, ← lintegral_indicator hS, markovChainLaw_eq_comp,
    lintegral_bind (Kernel.aemeasurable _) (hgθ.indicator hS).aemeasurable,
    lintegral_bind (Kernel.aemeasurable _) (hint.indicator hS).aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [Kernel.markovChainKernel_apply, lintegral_indicator hS, lintegral_indicator hS]
  exact setLIntegral_stoppedValue_shift_iterate_markovChainLaw_of_isFiniteMeasure _ κ hτ hA hg

end MeasureTheory.Measure
