/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Filtration.Optional
public import TauCeti.Probability.Process.Projection.Basic
import TauCeti.Probability.Process.Projection.Uniqueness
import TauCeti.Probability.Process.SectionTheorem.Optional
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.Stopping

/-!
# The optional projection

A strongly optional process `Y`, that is, one strongly measurable for the optional σ-algebra, is an
*optional projection* of a process `X` if for every stopping time `τ`, `Y_τ 1_{τ < ∞}` is a version
of the conditional expectation of `X_τ 1_{τ < ∞}` given `𝓕_τ`. This is the projection of
`MeasureTheory.IsProjection` for the stopping times, the optional σ-algebra and the σ-algebras
`𝓕_τ`. If time is a linear order with a second-countable order topology, this projection setting is
compatible for every filtration, so that the general results on projections apply: the pull-out
property, the characterization by expectations at stopping times, and the reduction of existence to
the rectangles `[a, b] × G`.

An optional projection `Y` of `X` satisfies `Y_t = E[X_t | 𝓕_t]` almost surely for every `t`. When
time is countable and partially ordered, the values of `X` at the stopping times are integrable and
the measure is finite, or only σ-finite on the σ-algebras `𝓕_t`, every strongly optional process
with this property is an optional projection of `X`. In continuous time this description at fixed
times does not determine the values at stopping times.

## Main definitions

* `MeasureTheory.ProjectionSetting.optional 𝓕`: the projection setting of the stopping times.
* `MeasureTheory.IsOptionalProjection 𝓕 P X Y`: `Y` is an optional projection of `X`.

## Main results

* `MeasureTheory.ProjectionSetting.isCompatible_optional`: this setting is compatible if time is a
  linear order with a second-countable order topology.
* `MeasureTheory.IsOptionalProjection.ae_eq_condExp`: the optional projection at a deterministic
  time.
* `MeasureTheory.isOptionalProjection_iff_forall_ae_eq_condExp`: the optional projection when time
  is countable.
* `MeasureTheory.IsOptionalProjection.indist`, `MeasureTheory.IsOptionalProjection.ae_le`:
  uniqueness and monotonicity of the optional projection up to indistinguishability, for an s-finite
  measure, on a conditionally complete time set with a least element and a second-countable order
  topology. Monotonicity requires the stopped values of both processes, set to zero where the time
  is infinite, to be integrable at every stopping time.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 14.4.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Theorem 5.1.

## Provenance

The definitions `ProjectionSetting.optional` and `IsOptionalProjection` are adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/OptionalProjection.lean` by Rémy Degenne.
-/

public section

open Function Set

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}

/-- The projection setting of the optional projection: the stopping times, the optional σ-algebra
and the σ-algebras `𝓕_τ` of the events known at the stopping times. -/
abbrev ProjectionSetting.optional [Preorder ι] [TopologicalSpace ι] (𝓕 : Filtration ι mΩ) :
    ProjectionSetting ι Ω where
  times := {τ | IsStoppingTime 𝓕 τ}
  measurableSpace := 𝓕.optional
  past _ hτ := IsStoppingTime.measurableSpace hτ

section Optional

variable [Preorder ι] [TopologicalSpace ι] {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι}

/-- The times of the optional projection setting are the stopping times. -/
@[simp]
theorem ProjectionSetting.mem_optional_times :
    τ ∈ (ProjectionSetting.optional 𝓕).times ↔ IsStoppingTime 𝓕 τ := Iff.rfl

/-- The σ-algebra on `ι × Ω` of the optional projection setting is the optional σ-algebra. -/
@[simp]
theorem ProjectionSetting.optional_measurableSpace :
    (ProjectionSetting.optional 𝓕).measurableSpace = 𝓕.optional := rfl

/-- The σ-algebra of the events known at a stopping time `τ` is `𝓕_τ`. -/
@[simp]
theorem ProjectionSetting.optional_past (hτ : IsStoppingTime 𝓕 τ) :
    (ProjectionSetting.optional 𝓕).past τ hτ = hτ.measurableSpace := rfl

end Optional

/-- A process `Y` is an *optional projection* of a process `X`, for the filtration `𝓕` and the
measure `P`, if `Y` is strongly optional (strongly measurable for the optional σ-algebra) and for
every stopping time `τ`, `Y_τ 1_{τ < ∞}` is a version of the conditional expectation of
`X_τ 1_{τ < ∞}` given the σ-algebra `𝓕_τ`. -/
abbrev IsOptionalProjection [Preorder ι] [Nonempty ι] [TopologicalSpace ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (𝓕 : Filtration ι mΩ) (P : Measure Ω) (X Y : ι → Ω → E) : Prop :=
  IsProjection (ProjectionSetting.optional 𝓕) P X Y

/-- If time is a linear order with a second-countable order topology, then for every filtration the
projection setting of the stopping times, the optional σ-algebra and the σ-algebras `𝓕_τ` is
compatible. -/
theorem ProjectionSetting.isCompatible_optional [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] (𝓕 : Filtration ι mΩ) :
    (ProjectionSetting.optional 𝓕).IsCompatible where
  past_le _ hτ := IsStoppingTime.measurableSpace_le hτ
  piecewise_top_mem _ hτ _ hA := by
    classical exact IsStoppingTime.piecewise_top hτ hA
  measurableSet_snd_stochGraph_inter _ hτ _ hB :=
    IsStoppingTime.measurableSet_snd_image_stochGraph_inter hτ hB

/-- An optional projection `Y` of `X` satisfies `Y_t = E[X_t | 𝓕_t]` almost surely at every
deterministic time `t`. -/
theorem IsOptionalProjection.ae_eq_condExp [Preorder ι] [Nonempty ι] [TopologicalSpace ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {𝓕 : Filtration ι mΩ} {P : Measure Ω}
    {X Y : ι → Ω → E} (h : IsOptionalProjection 𝓕 P X Y) (t : ι) : Y t =ᵐ[P] P[X t | 𝓕 t] := by
  simpa using h.indicator_stoppedValue_ae_eq _ (isStoppingTime_const 𝓕 t)

/-- *The optional projection in countable time.* If time is countable and partially ordered, the
values of `X` at the stopping times are integrable and the measure is σ-finite on the σ-algebras
`𝓕_t`, for instance finite, then `Y` is an optional projection of `X` if and only if `Y` is strongly
optional and `Y_t` is a version of `E[X_t | 𝓕_t]` for every time `t`. -/
theorem isOptionalProjection_iff_forall_ae_eq_condExp [PartialOrder ι] [Nonempty ι] [Countable ι]
    [TopologicalSpace ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝓕 : Filtration ι mΩ} {P : Measure Ω} [SigmaFiniteFiltration P 𝓕] {X Y : ι → Ω → E}
    (hX : ∀ τ, IsStoppingTime 𝓕 τ → Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    IsOptionalProjection 𝓕 P X Y ↔
      StronglyMeasurable[𝓕.optional] (uncurry Y) ∧ ∀ t, Y t =ᵐ[P] P[X t | 𝓕 t] := by
  refine ⟨fun h ↦ ⟨h.stronglyMeasurable, h.ae_eq_condExp⟩, fun ⟨hYm, hY⟩ ↦ ⟨hYm, fun τ hτ ↦ ?_⟩⟩
  have hτ' : IsStoppingTime 𝓕 τ := hτ
  exact hτ'.indicator_stoppedValue_ae_eq_condExp_of_countable_range (to_countable _) (hX τ hτ')
    (fun t _ ↦ by simpa using hX _ (isStoppingTime_const 𝓕 t)) fun t _ ↦ hY t

/-! ### Uniqueness and monotonicity -/

section Uniqueness

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {𝓕 : Filtration ι mΩ}
  {P : Measure Ω} [SFinite P] {X X' Y Y' : ι → Ω → E}

/-- *Uniqueness of the optional projection*: for an s-finite measure, two optional projections of
the same process are indistinguishable. -/
theorem IsOptionalProjection.indist (hY : IsOptionalProjection 𝓕 P X Y)
    (hY' : IsOptionalProjection 𝓕 P X Y') : Y ≡ᵐ[P] Y' :=
  IsProjection.indist hY hY' 𝓕.isSectionClass_isStoppingTime
    𝓕.optional_eq_generateFrom_stochIco.le

/-- *Monotonicity of the optional projection*: for an s-finite measure, if `X ≤ X'` up to an
evanescent set, and if the values of `X` and `X'` at the stopping times are integrable, then their
optional projections satisfy `Y ≤ Y'` up to an evanescent set. -/
theorem IsOptionalProjection.ae_le [CompleteSpace E] [PartialOrder E] [ClosedIciTopology E]
    [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] (hY : IsOptionalProjection 𝓕 P X Y)
    (hY' : IsOptionalProjection 𝓕 P X' Y')
    (hX : ∀ τ, IsStoppingTime 𝓕 τ → Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hX' : ∀ τ, IsStoppingTime 𝓕 τ → Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X' τ)) P)
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω ≤ X' t ω) : ∀ᵐ ω ∂P, ∀ t, Y t ω ≤ Y' t ω :=
  IsProjection.ae_le hY hY' 𝓕.isSectionClass_isStoppingTime
    𝓕.optional_eq_generateFrom_stochIco.le hX hX' h

end Uniqueness

end MeasureTheory
