/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Dynamics.SymbolicDynamics.Subshift
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LocalConvergence.Basic

/-!
# Functions of finitely many coordinates of a configuration

Let `S` be a finite alphabet and `X ⊆ I → S` a set of configurations. A function `f` on `X` whose
values depend only on the coordinates in a finite set `Λ ⊆ I` factors through the restriction to
`Λ`, so it is a function on the finite set `Λ → S`. Hence it is bounded, and when singletons of `S`
are measurable it is measurable and integrable against every finite measure. Its integral over the
full shift is a finite sum over the patterns on `Λ`, and converges along measures that converge on
the cylinder events.

## Main results

* `TauCeti.exists_eq_comp_restrict_of_forall_eq`: the factorization through the restriction.
* `TauCeti.exists_norm_le_of_forall_eq`, `TauCeti.stronglyMeasurable_of_forall_eq`,
  `TauCeti.integrable_of_forall_eq`: such a function is bounded, strongly measurable and
  integrable.
* `TauCeti.tendsto_integral_of_forall_eq`: its integrals converge along measures that converge on
  the cylinder events.
* `TauCeti.Subshift.integral_eq_sum_of_forall_eq`: on the full shift its integral is the sum of its
  values weighted by the masses of the cylinder events of a single pattern.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {I S E : Type*} {X : Set (I → S)} {Λ : Finset I}

/-- A function of the coordinates in `Λ` factors through the restriction to `Λ`. -/
theorem exists_eq_comp_restrict_of_forall_eq [Nonempty E] {f : X → E}
    (hf : ∀ ω ω' : X, (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω') :
    ∃ g : (Λ → S) → E, f = g ∘ Λ.restrict ∘ Subtype.val :=
  (Function.factorsThrough_iff f).1 fun ω ω' h ↦ hf ω ω' fun i hi ↦ congrFun h ⟨i, hi⟩

variable [Finite S] [NormedAddCommGroup E]

/-- A function of finitely many coordinates over a finite alphabet is bounded. -/
theorem exists_norm_le_of_forall_eq {f : X → E}
    (hf : ∀ ω ω' : X, (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω') : ∃ C, ∀ ω, ‖f ω‖ ≤ C := by
  obtain ⟨g, rfl⟩ := exists_eq_comp_restrict_of_forall_eq hf
  obtain ⟨C, hC⟩ := (finite_range fun η ↦ ‖g η‖).bddAbove
  exact ⟨C, fun ω ↦ hC (mem_range_self _)⟩

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- A function of finitely many coordinates over a finite alphabet is strongly measurable. -/
theorem stronglyMeasurable_of_forall_eq {f : X → E}
    (hf : ∀ ω ω' : X, (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω') : StronglyMeasurable f := by
  obtain ⟨g, rfl⟩ := exists_eq_comp_restrict_of_forall_eq hf
  exact (StronglyMeasurable.of_discrete (f := g)).comp_measurable
    ((Finset.measurable_restrict Λ).comp measurable_subtypeVal)

/-- A function of finitely many coordinates over a finite alphabet is integrable against every
finite measure. -/
theorem integrable_of_forall_eq {f : X → E}
    (hf : ∀ ω ω' : X, (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω') (ρ : Measure X)
    [IsFiniteMeasure ρ] : Integrable f ρ := by
  obtain ⟨g, rfl⟩ := exists_eq_comp_restrict_of_forall_eq hf
  exact Integrable.of_finite.comp_measurable
    ((Finset.measurable_restrict Λ).comp measurable_subtypeVal)

/-- Integrals of a function of finitely many coordinates over a finite alphabet converge along
measures whose masses of cylinder events converge. -/
theorem tendsto_integral_of_forall_eq {f : X → ℝ}
    (hf : ∀ ω ω' : X, (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω') {ι : Type*} {l : Filter ι}
    {ρ : ι → Measure X} {μ : Measure X} [IsFiniteMeasure μ]
    (h : ∀ A ∈ measurableCylinders (fun _ : I ↦ S),
      Tendsto (fun i ↦ ρ i (Subtype.val ⁻¹' A)) l (𝓝 (μ (Subtype.val ⁻¹' A)))) :
    Tendsto (fun i ↦ ∫ ω, f ω ∂ρ i) l (𝓝 (∫ ω, f ω ∂μ)) := by
  obtain ⟨g, rfl⟩ := exists_eq_comp_restrict_of_forall_eq hf
  obtain ⟨C, hC⟩ := (finite_range fun η ↦ |g η|).bddAbove
  exact tendsto_integral_of_forall_tendsto_cylinder h (Measurable.of_discrete (f := g))
    fun η ↦ hC (mem_range_self η)

/-- **Integration of a function of finitely many coordinates.** On the full shift over a finite
alphabet, the integral of a function of the coordinates in `Λ` against a finite measure is the sum
over the patterns `η` on `Λ` of the mass of the cylinder event `{ω | ω = η on Λ}` times the value at
the configuration that is `η` on `Λ` and agrees with a fixed configuration `ω₀` elsewhere. -/
theorem Subshift.integral_eq_sum_of_forall_eq {Γ : Type*} [Group Γ] [MulAction Γ I]
    [TopologicalSpace S] [NormedSpace ℝ E] [CompleteSpace E] [DecidableEq I] [Fintype (Λ → S)]
    {f : (⊤ : Subshift Γ I S) → E}
    (hf : ∀ ω ω' : (⊤ : Subshift Γ I S), (∀ i ∈ Λ, ω.val i = ω'.val i) → f ω = f ω')
    (ω₀ : I → S) (ρ : Measure (⊤ : Subshift Γ I S)) [IsFiniteMeasure ρ] :
    ∫ ω, f ω ∂ρ = ∑ η : Λ → S,
      ρ.real (Subtype.val ⁻¹' cylinder (α := fun _ : I ↦ S) Λ {η}) •
        f ⟨Function.updateFinset ω₀ Λ η, Subshift.mem_top _⟩ := by
  let g (η : Λ → S) : E := f ⟨Function.updateFinset ω₀ Λ η, Subshift.mem_top _⟩
  have hr : Measurable fun ω : (⊤ : Subshift Γ I S) ↦ Λ.restrict ω.val :=
    (Finset.measurable_restrict Λ).comp measurable_subtypeVal
  have hfg (ω : (⊤ : Subshift Γ I S)) : f ω = g (Λ.restrict ω.val) :=
    hf _ _ fun i hi ↦ by simp [Function.updateFinset, hi]
  have hS (η : Λ → S) : (fun ω : (⊤ : Subshift Γ I S) ↦ Λ.restrict ω.val) ⁻¹' {η} =
      Subtype.val ⁻¹' cylinder (α := fun _ : I ↦ S) Λ {η} := by
    ext ω
    simp [mem_cylinder]
  rw [integral_congr_ae (ae_of_all ρ hfg),
    ← integral_map_of_stronglyMeasurable hr (StronglyMeasurable.of_discrete (f := g)),
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [map_measureReal_apply hr (measurableSet_singleton η), hS]

end TauCeti
