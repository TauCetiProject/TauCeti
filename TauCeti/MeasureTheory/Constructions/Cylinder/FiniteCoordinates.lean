/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Data.Finset.Pi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LocalConvergence.Basic

/-!
# Functions of finitely many coordinates of a configuration

Let `S` be an alphabet and `X ⊆ I → S` a set of configurations. A function `f` on `X` whose
values depend only on the coordinates in a finite set `Λ ⊆ I` factors through the restriction to
`Λ` (`TauCeti.exists_eq_comp_restrict_of_forall_eq`), so it is a function on `Λ → S`. For a finite
alphabet with measurable singletons it is therefore integrable against every finite measure, and
its integrals converge along measures that converge on cylinder events to a finite measure.

## Main results

* `TauCeti.integrable_of_forall_eq`: such a function is integrable against every finite measure.
* `TauCeti.tendsto_integral_of_forall_eq`: its integrals converge along measures that converge on
  cylinder events to a finite measure.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {I S E : Type*} {X : Set (I → S)} {Λ : Finset I} [MeasurableSpace S]
  [MeasurableSingletonClass S] [NormedAddCommGroup E]

/-- A function of finitely many coordinates over a finite alphabet is integrable against every
finite measure. -/
theorem integrable_of_forall_eq [Finite S] {f : X → E}
    (hf : ∀ ω ω' : X, (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω') (ρ : Measure X)
    [IsFiniteMeasure ρ] : Integrable f ρ := by
  obtain ⟨g, rfl⟩ := exists_eq_comp_restrict_of_forall_eq hf
  exact Integrable.of_finite.comp_measurable
    ((Finset.measurable_restrict Λ).comp measurable_subtypeVal)

/-- Integrals of a function of finitely many coordinates over a finite alphabet converge along
measures whose cylinder masses converge to those of a finite measure. -/
theorem tendsto_integral_of_forall_eq [Finite S] {f : X → ℝ}
    (hf : ∀ ω ω' : X, (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω') {ι : Type*} {l : Filter ι}
    {ρ : ι → Measure X} {μ : Measure X} [IsFiniteMeasure μ]
    (h : ∀ A ∈ measurableCylinders (fun _ : I ↦ S),
      Tendsto (fun i ↦ ρ i (Subtype.val ⁻¹' A)) l (𝓝 (μ (Subtype.val ⁻¹' A)))) :
    Tendsto (fun i ↦ ∫ ω, f ω ∂ρ i) l (𝓝 (∫ ω, f ω ∂μ)) := by
  obtain ⟨g, rfl⟩ := exists_eq_comp_restrict_of_forall_eq hf
  obtain ⟨C, hC⟩ := (finite_range fun η ↦ |g η|).bddAbove
  exact tendsto_integral_of_forall_tendsto_cylinder h (Measurable.of_discrete (f := g))
    fun η ↦ hC (mem_range_self η)

end TauCeti
