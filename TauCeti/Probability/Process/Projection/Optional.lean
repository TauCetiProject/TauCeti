/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Filtration.Optional
public import TauCeti.Probability.Process.Projection.Basic
import TauCeti.Probability.Process.Stopping

/-!
# The optional projection

An optional process `Y` is an *optional projection* of a process `X` if for every stopping time `τ`,
`Y_τ 1_{τ < ∞}` is a version of the conditional expectation of `X_τ 1_{τ < ∞}` given `𝓕_τ`. This is
the projection of `MeasureTheory.IsProjection` for the stopping times, the optional σ-algebra and
the σ-algebras `𝓕_τ`. We show that this projection setting is compatible, so that the general
results on projections apply: the pull-out property, the characterization by expectations at
stopping times, and the reduction of existence to the rectangles `[a, b] × G`.

When time is countable, an optional projection of `X` is an optional process `Y` with
`Y_t = E[X_t | 𝓕_t]` almost surely for every `t`. In continuous time this description at fixed times
does not determine the values at stopping times.

## Main definitions

* `MeasureTheory.ProjectionSetting.optional 𝓕`: the projection setting of the stopping times.
* `MeasureTheory.IsOptionalProjection 𝓕 P X Y`: `Y` is an optional projection of `X`.

## Main results

* `MeasureTheory.ProjectionSetting.isCompatible_optional`: this setting is compatible.
* `MeasureTheory.isOptionalProjection_iff_forall_ae_eq_condExp`: the optional projection when time
  is countable.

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

/-- A process `Y` is an *optional projection* of a process `X`, for the filtration `𝓕` and the
measure `P`, if `Y` is optional and for every stopping time `τ`, `Y_τ 1_{τ < ∞}` is a version of the
conditional expectation of `X_τ 1_{τ < ∞}` given the σ-algebra `𝓕_τ`. -/
abbrev IsOptionalProjection [Preorder ι] [Nonempty ι] [TopologicalSpace ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (𝓕 : Filtration ι mΩ) (P : Measure Ω) (X Y : ι → Ω → E) : Prop :=
  IsProjection (ProjectionSetting.optional 𝓕) P X Y

/-- The projection setting of the stopping times, the optional σ-algebra and the σ-algebras `𝓕_τ`
is compatible, for every filtration. -/
theorem ProjectionSetting.isCompatible_optional [ConditionallyCompleteLinearOrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] (𝓕 : Filtration ι mΩ) :
    (ProjectionSetting.optional 𝓕).IsCompatible where
  past_le _ hτ := IsStoppingTime.measurableSpace_le hτ
  piecewise_top_mem _ hτ _ hA := by
    classical exact IsStoppingTime.piecewise_top hτ hA
  measurableSet_snd_stochGraph_inter τ hτ B hB := by
    have hτ' : IsStoppingTime 𝓕 τ := hτ
    let _ : MeasurableSpace Ω := hτ'.measurableSpace
    have hfin : MeasurableSet {ω | τ ω ≠ ⊤} := hτ'.measurable (measurableSet_singleton ⊤).compl
    simp only [snd_image_stochGraph_inter]
    replace hB : MeasurableSet[𝓕.optional] B := hB
    rw [𝓕.optional_eq_generateFrom_stochIco] at hB
    induction B, hB using MeasurableSpace.generateFrom_induction with
    | hC B hB =>
      obtain ⟨σ, ρ, hσ, hρ, rfl⟩ := hB
      have h : {ω | ∃ t : ι, (t : WithTop ι) = τ ω ∧ (t, ω) ∈ stochIco σ ρ} =
          {ω | τ ω ≠ ⊤} ∩ ({ω | σ ω ≤ τ ω} \ {ω | ρ ω ≤ τ ω}) := by
        ext ω
        cases h : τ ω <;> simp [h, eq_comm]
      rw [h]
      exact hfin.inter ((hσ.measurableSet_stopping_time_le hτ').diff
        (hρ.measurableSet_stopping_time_le hτ'))
    | empty => simp
    | compl B _ ih =>
      have h : {ω | ∃ t : ι, (t : WithTop ι) = τ ω ∧ (t, ω) ∈ Bᶜ} =
          {ω | τ ω ≠ ⊤} \ {ω | ∃ t : ι, (t : WithTop ι) = τ ω ∧ (t, ω) ∈ B} := by
        ext ω
        cases h : τ ω <;> simp [h]
      rw [h]
      exact hfin.diff ih
    | iUnion f _ ih =>
      have h : {ω | ∃ t : ι, (t : WithTop ι) = τ ω ∧ (t, ω) ∈ ⋃ i, f i} =
          ⋃ i, {ω | ∃ t : ι, (t : WithTop ι) = τ ω ∧ (t, ω) ∈ f i} := by
        ext ω
        simp only [mem_iUnion, mem_ofPred_eq]
        grind
      rw [h]
      exact .iUnion ih

/-- *The optional projection in countable time.* If time is countable and the values of `X` at the
stopping times are integrable, then `Y` is an optional projection of `X` if and only if `Y` is
optional and `Y_t` is a version of `E[X_t | 𝓕_t]` for every time `t`. -/
theorem isOptionalProjection_iff_forall_ae_eq_condExp [LinearOrder ι] [Nonempty ι] [Countable ι]
    [TopologicalSpace ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝓕 : Filtration ι mΩ} {P : Measure Ω} [IsFiniteMeasure P] {X Y : ι → Ω → E}
    (hX : ∀ τ, IsStoppingTime 𝓕 τ → Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    IsOptionalProjection 𝓕 P X Y ↔
      StronglyMeasurable[𝓕.optional] (uncurry Y) ∧ ∀ t, Y t =ᵐ[P] P[X t | 𝓕 t] := by
  have hconst (Z : ι → Ω → E) (t : ι) : {_ω : Ω | (t : WithTop ι) ≠ ⊤}.indicator
      (stoppedValue Z fun _ ↦ (t : WithTop ι)) = Z t := by
    ext ω
    simp
  refine ⟨fun h ↦ ⟨h.stronglyMeasurable, fun t ↦ ?_⟩, fun ⟨hYm, hY⟩ ↦ ⟨hYm, fun τ hτ ↦ ?_⟩⟩
  · simpa only [hconst, IsStoppingTime.measurableSpace_const] using
      h.indicator_stoppedValue_ae_eq _ (isStoppingTime_const 𝓕 t)
  have hτ' : IsStoppingTime 𝓕 τ := hτ
  have hXt (t : ι) : Integrable (X t) P := hconst X t ▸ hX _ (isStoppingTime_const 𝓕 t)
  have htop : MeasurableSet[hτ'.measurableSpace] {ω | τ ω = ⊤} := by
    convert (MeasurableSet.iUnion fun t ↦ hτ'.measurableSet_eq_of_countable' t).compl using 1
    ext ω
    cases h : τ ω <;> simp [h]
  -- off `{τ < ∞}` both sides vanish
  have h_top : ∀ᵐ ω ∂P, τ ω = ⊤ →
      P[{ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) | hτ'.measurableSpace] ω = 0 :=
    (ae_restrict_iff' (hτ'.measurableSpace_le _ htop)).1 <| condExp_ae_eq_restrict_zero htop <|
      (ae_restrict_iff' (hτ'.measurableSpace_le _ htop)).2 <| ae_of_all _ fun ω hω ↦ by
        simp [show τ ω = ⊤ from hω]
  -- on `{τ = t}` both sides are the conditional expectation of `X t` given `𝓕 t`
  have h_coe (t : ι) : ∀ᵐ ω ∂P, τ ω = t →
      P[{ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) | hτ'.measurableSpace] ω = P[X t | 𝓕 t] ω := by
    have hs := hτ'.measurableSet_eq_of_countable t
    have hzero := condExp_ae_eq_restrict_zero (m := 𝓕 t) (μ := P) hs.compl.compl
      (f := {ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) - X t) <| by
        rw [compl_compl]
        exact (ae_restrict_iff' (𝓕.le t _ hs)).2 <| ae_of_all _ fun ω hω ↦ by
          simp [stoppedValue, show τ ω = t from hω]
    rw [compl_compl] at hzero
    filter_upwards [(ae_restrict_iff' (𝓕.le t _ hs)).1 hzero, condExp_sub (hX τ hτ) (hXt t) (𝓕 t),
      (ae_restrict_iff' (𝓕.le t _ hs)).1
        (condExp_stopping_time_ae_eq_restrict_eq_of_countable (f := {ω | τ ω ≠ ⊤}.indicator
          (stoppedValue X τ)) hτ' t)] with ω h0 hsub heq hω
    rw [heq hω, ← sub_eq_zero, ← Pi.sub_apply, ← hsub, h0 hω, Pi.zero_apply]
  filter_upwards [h_top, ae_all_iff.2 h_coe, ae_all_iff.2 hY] with ω h0 h1 hYω
  by_cases hω : τ ω = ⊤
  · simp [hω, h0 hω]
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω
    rw [h1 t ht.symm, ← hYω t]
    simp [stoppedValue, ← ht]

end MeasureTheory
