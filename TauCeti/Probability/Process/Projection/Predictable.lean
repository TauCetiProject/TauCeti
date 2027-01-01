/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Predictable.Time
public import TauCeti.Probability.Process.Projection.Optional
import TauCeti.Probability.Process.Projection.Uniqueness
import TauCeti.Probability.Process.SectionTheorem.Predictable
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# The predictable projection

A strongly predictable process `Y` is a *predictable projection* of a process `X` if for every
predictable time `τ`, `Y_τ 1_{τ < ∞}` is a version of the conditional expectation of
`X_τ 1_{τ < ∞}` given the strict past `𝓕_{τ−}`. This is the projection of
`MeasureTheory.IsProjection` for the predictable times, the predictable σ-algebra and the σ-algebras
`𝓕_{τ−}`. If time is a linear order with a least element and a countable cofinal subset, this
projection setting is compatible for every filtration, so that the general results on projections
apply: the pull-out property, the characterization by expectations at predictable times, and, if
moreover the order topology is second countable, the reduction of existence to the rectangles
`[a, b] × G`.

By the predictable section theorem, for an s-finite measure the predictable projection is unique up
to indistinguishability, on a conditionally complete time set with a second-countable order
topology. It is also monotone, for processes with values in an ordered Banach space whose stopped
values, set to zero where the time is infinite, are integrable at every predictable time.

A predictable projection `Y` of `X` satisfies `Y_⊥ = E[X_⊥ | 𝓕_⊥]` almost surely. If time is a
linear order, it satisfies `Y_t = E[X_t | 𝓕_s]` almost surely whenever `t` covers `s`. If moreover
the order topology is first countable, it satisfies `Y_t = E[X_t | 𝓕_{t−}]` almost surely for every
`t`. When time is countable and linearly ordered, the values of `X` at the predictable times are
integrable and the measure is finite, or only σ-finite on `𝓕_⊥`, every strongly predictable process
with this last property is a predictable projection of `X`. On `ℕ` the predictable projection is
thus the process `E[X_0 | 𝓕_0]`, `E[X_{n+1} | 𝓕_n]`.

The predictable times are stopping times and `𝓕_{τ−}` is contained in `𝓕_τ`, so a predictable
projection of an optional projection of `X` is a predictable projection of `X`, by the tower
property of conditional expectations.

## Main definitions

* `MeasureTheory.ProjectionSetting.predictable 𝓕`: the projection setting of the predictable times.
* `MeasureTheory.IsPredictableProjection 𝓕 P X Y`: `Y` is a predictable projection of `X`.

## Main results

* `MeasureTheory.ProjectionSetting.isCompatible_predictable`: this setting is compatible if time is
  a linear order with a least element and a countable cofinal subset.
* `MeasureTheory.IsPredictableProjection.indist`, `MeasureTheory.IsPredictableProjection.ae_le`:
  uniqueness and monotonicity of the predictable projection up to indistinguishability, for an
  s-finite measure. Monotonicity requires the stopped values of both processes, set to zero where
  the time is infinite, to be integrable at every predictable time.
* `MeasureTheory.IsPredictableProjection.of_isOptionalProjection`: the predictable projection of the
  optional projection.
* `MeasureTheory.IsPredictableProjection.ae_eq_condExp`,
  `MeasureTheory.IsPredictableProjection.ae_eq_condExp_of_covBy`: the predictable projection at a
  deterministic time, and at a time which covers another one.
* `MeasureTheory.isPredictableProjection_iff_forall_ae_eq_condExp`,
  `MeasureTheory.isPredictableProjection_nat_iff`: the predictable projection when time is
  countable, and on `ℕ`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 14.2.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Theorem 5.2.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/PredictableProjection.lean` by Rémy Degenne, declarations
`ProjectionSetting.predictable`, `IsPredictableProjection`,
`ProjectionSetting.isAdmissible_predictable`, `IsPredictableProjection.isStronglyPredictable`,
`IsPredictableProjection.indistinguishable` and `IsPredictableProjection.ae_le`.
-/

public section

open Filter Function ProbabilityTheory Set

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}

/-- The projection setting of the predictable projection: the predictable times, the predictable
σ-algebra and the σ-algebras `𝓕_{τ−}` of the events strictly before the predictable times. -/
abbrev ProjectionSetting.predictable [Preorder ι] [OrderBot ι] (𝓕 : Filtration ι mΩ) :
    ProjectionSetting ι Ω where
  times := {τ | IsPredictableTime 𝓕 τ}
  measurableSpace := 𝓕.predictable
  past τ _ := 𝓕.leftMeasurableSpace τ

section Predictable

variable [Preorder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι}

/-- The times of the predictable projection setting are the predictable times. -/
@[simp]
theorem ProjectionSetting.mem_predictable_times :
    τ ∈ (ProjectionSetting.predictable 𝓕).times ↔ IsPredictableTime 𝓕 τ := Iff.rfl

/-- The σ-algebra on `ι × Ω` of the predictable projection setting is the predictable σ-algebra. -/
@[simp]
theorem ProjectionSetting.predictable_measurableSpace :
    (ProjectionSetting.predictable 𝓕).measurableSpace = 𝓕.predictable := rfl

/-- At a predictable time `τ`, the predictable projection setting conditions on the strict past
`𝓕_{τ−}`. -/
@[simp]
theorem ProjectionSetting.predictable_past (hτ : IsPredictableTime 𝓕 τ) :
    (ProjectionSetting.predictable 𝓕).past τ hτ = 𝓕.leftMeasurableSpace τ := rfl

end Predictable

/-- A process `Y` is a *predictable projection* of a process `X`, for the filtration `𝓕` and the
measure `P`, if `Y` is strongly predictable and for every predictable time `τ`, `Y_τ 1_{τ < ∞}` is
a version of the conditional expectation of `X_τ 1_{τ < ∞}` given the strict past `𝓕_{τ−}`. -/
abbrev IsPredictableProjection [Preorder ι] [OrderBot ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) (X Y : ι → Ω → E) : Prop :=
  IsProjection (ProjectionSetting.predictable 𝓕) P X Y

/-- If time is a linear order with a least element and a countable cofinal subset, then for every
filtration the projection setting of the predictable times, the predictable σ-algebra and the
σ-algebras `𝓕_{τ−}` is compatible. -/
theorem ProjectionSetting.isCompatible_predictable [LinearOrder ι] [OrderBot ι]
    [(atTop : Filter ι).IsCountablyGenerated] (𝓕 : Filtration ι mΩ) :
    (ProjectionSetting.predictable 𝓕).IsCompatible where
  past_le _ hτ :=
    IsStoppingTime.leftMeasurableSpace_le_ambient (IsPredictableTime.isStoppingTime hτ)
  piecewise_top_mem _ hτ _ hA := by
    classical exact IsPredictableTime.piecewise_top hτ hA
  measurableSet_snd_stochGraph_inter _ _ _ hB :=
    𝓕.measurableSet_leftMeasurableSpace_snd_image_stochGraph_inter hB

namespace IsPredictableProjection

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {X X' Y Y' : ι → Ω → E}

/-- A predictable projection is a strongly predictable process. -/
theorem isStronglyPredictable [Preorder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}
    (h : IsPredictableProjection 𝓕 P X Y) : IsStronglyPredictable 𝓕 Y :=
  h.stronglyMeasurable

/-! ### Deterministic times -/

/-- A predictable projection `Y` of `X` satisfies `Y_⊥ = E[X_⊥ | 𝓕_⊥]` almost surely at the initial
time. -/
theorem ae_eq_condExp_bot [Preorder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}
    (h : IsPredictableProjection 𝓕 P X Y) : Y ⊥ =ᵐ[P] P[X ⊥ | 𝓕 ⊥] := by
  have hbot : (⊥ : WithTop ι) ≠ ⊤ := WithTop.coe_ne_top
  simpa [hbot] using h.indicator_stoppedValue_ae_eq _ (IsPredictableTime.bot 𝓕)

/-- If time is linearly ordered and `t` covers `s`, then a predictable projection `Y` of `X`
satisfies `Y_t = E[X_t | 𝓕_s]` almost surely. -/
theorem ae_eq_condExp_of_covBy [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}
    (h : IsPredictableProjection 𝓕 P X Y) {s t : ι} (hst : s ⋖ t) : Y t =ᵐ[P] P[X t | 𝓕 s] := by
  simpa [Filtration.leftMeasurableSpace_const_of_covBy hst] using
    h.indicator_stoppedValue_ae_eq _ (IsPredictableTime.const_of_covBy 𝓕 hst)

/-- If the order topology is first countable, a predictable projection `Y` of `X` satisfies
`Y_t = E[X_t | 𝓕_{t−}]` almost surely at every deterministic time `t`. -/
theorem ae_eq_condExp [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [FirstCountableTopology ι] {𝓕 : Filtration ι mΩ} (h : IsPredictableProjection 𝓕 P X Y) (t : ι) :
    Y t =ᵐ[P] P[X t | 𝓕.leftMeasurableSpace fun _ ↦ t] := by
  simpa using h.indicator_stoppedValue_ae_eq _ (IsPredictableTime.const 𝓕 t)

/-! ### Uniqueness and monotonicity -/

section Uniqueness

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} [SFinite P]

/-- *Uniqueness of the predictable projection*: for an s-finite measure, two predictable projections
of the same process are indistinguishable. -/
theorem indist (hY : IsPredictableProjection 𝓕 P X Y) (hY' : IsPredictableProjection 𝓕 P X Y') :
    Y ≡ᵐ[P] Y' :=
  IsProjection.indist hY hY' 𝓕.isSectionClass_isPredictableTime
    𝓕.predictable_eq_generateFrom_stochIco.le

/-- *Monotonicity of the predictable projection*: for an s-finite measure, if `X ≤ X'` up to an
evanescent set, and if the values of `X` and `X'` at the predictable times are integrable, then
their predictable projections satisfy `Y ≤ Y'` up to an evanescent set. -/
theorem ae_le [CompleteSpace E] [PartialOrder E] [ClosedIciTopology E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] (hY : IsPredictableProjection 𝓕 P X Y)
    (hY' : IsPredictableProjection 𝓕 P X' Y')
    (hX : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hX' : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X' τ)) P)
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω ≤ X' t ω) : ∀ᵐ ω ∂P, ∀ t, Y t ω ≤ Y' t ω :=
  IsProjection.ae_le hY hY' 𝓕.isSectionClass_isPredictableTime
    𝓕.predictable_eq_generateFrom_stochIco.le hX hX' h

end Uniqueness

end IsPredictableProjection

/-! ### Relation with the optional projection -/

/-- **The predictable projection of the optional projection.** If `Y` is an optional projection of
`X`, then every predictable projection of `Y` is a predictable projection of `X`. -/
theorem IsPredictableProjection.of_isOptionalProjection [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] {𝓕 : Filtration ι mΩ}
    {P : Measure Ω} {X Y Z : ι → Ω → E}
    (hZ : IsPredictableProjection 𝓕 P Y Z)
    (hY : IsOptionalProjection 𝓕 P X Y) : IsPredictableProjection 𝓕 P X Z := by
  refine ⟨hZ.stronglyMeasurable, fun τ (hτ : IsPredictableTime 𝓕 τ) ↦ ?_⟩
  have hσ := hτ.isStoppingTime
  by_cases h : SigmaFinite (P.trim hσ.leftMeasurableSpace_le_ambient)
  swap
  -- otherwise the conditional expectations given `𝓕_{τ−}` vanish
  · have h0 (f : Ω → E) : P[f | 𝓕.leftMeasurableSpace τ] = 0 :=
      condExp_of_not_sigmaFinite hσ.leftMeasurableSpace_le_ambient h
    simpa only [ProjectionSetting.predictable_past hτ, h0] using
      hZ.indicator_stoppedValue_ae_eq τ hτ
  have : SigmaFinite (P.trim hσ.measurableSpace_le) :=
    sigmaFiniteTrim_mono hσ.measurableSpace_le hσ.leftMeasurableSpace_le
  exact (hZ.indicator_stoppedValue_ae_eq τ hτ).trans <|
    (condExp_congr_ae (hY.indicator_stoppedValue_ae_eq τ hσ)).trans
      (condExp_condExp_of_le hσ.leftMeasurableSpace_le hσ.measurableSpace_le)

/-! ### Countable time -/

section Countable

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P : Measure Ω}
  {X Y : ι → Ω → E}

/-- *The predictable projection in countable time.* If time is countable and linearly ordered with a
least element, the values of `X` at the predictable times are integrable and the measure is σ-finite
on `𝓕_⊥`, for instance finite, then `Y` is a predictable projection of `X` if and only if `Y` is
strongly predictable and `Y_t` is a version of `E[X_t | 𝓕_{t−}]` for every time `t`. -/
theorem isPredictableProjection_iff_forall_ae_eq_condExp [LinearOrder ι] [OrderBot ι] [Countable ι]
    {𝓕 : Filtration ι mΩ} [SigmaFinite (P.trim (𝓕.le ⊥))]
    (hX : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    IsPredictableProjection 𝓕 P X Y ↔ IsStronglyPredictable 𝓕 Y ∧
      ∀ t, Y t =ᵐ[P] P[X t | 𝓕.leftMeasurableSpace fun _ ↦ t] := by
  -- the order topology of a countable linear order is second countable
  let _ : TopologicalSpace ι := Preorder.topology ι
  have : OrderTopology ι := ⟨rfl⟩
  have : SecondCountableTopology ι := inferInstance
  refine ⟨fun h ↦ ⟨h.isStronglyPredictable, h.ae_eq_condExp⟩, fun ⟨hYm, hY⟩ ↦ ⟨hYm, fun τ hτ ↦ ?_⟩⟩
  have hτ' : IsPredictableTime 𝓕 τ := hτ
  have hc (t : ι) : IsPredictableTime 𝓕 fun _ ↦ t := .const 𝓕 t
  have hle {σ : Ω → WithTop ι} (hσ : IsPredictableTime 𝓕 σ) : 𝓕.leftMeasurableSpace σ ≤ mΩ :=
    hσ.isStoppingTime.leftMeasurableSpace_le_ambient
  have hσ {σ : Ω → WithTop ι} (hσ : IsPredictableTime 𝓕 σ) : SigmaFinite (P.trim (hle hσ)) :=
    sigmaFiniteTrim_mono (hle hσ) (𝓕.bot_le_leftMeasurableSpace σ)
  have := hσ hτ'
  have := fun t ↦ hσ (hc t)
  exact indicator_stoppedValue_ae_eq_condExp_of_countable_range (hle hτ') (fun t ↦ hle (hc t))
    (to_countable _)
    (fun t ↦ by simpa only [eq_comm] using (hc t).measurableSet_leftMeasurableSpace_eq τ)
    (fun t A ↦ hτ'.measurableSet_leftMeasurableSpace_inter_eq_iff (hc t) A) (hX τ hτ')
    (fun t _ ↦ by simpa using hX _ (hc t)) fun t _ ↦ hY t

/-- *The predictable projection on `ℕ`.* If the values of `X` at the predictable times are
integrable and the measure is σ-finite on `𝓕_0`, for instance finite, then `Y` is a predictable
projection of `X` if and only if `Y` is strongly predictable, `Y_0` is a version of `E[X_0 | 𝓕_0]`
and `Y_{n+1}` is a version of `E[X_{n+1} | 𝓕_n]` for every `n`. -/
theorem isPredictableProjection_nat_iff {𝓕 : Filtration ℕ mΩ} [SigmaFinite (P.trim (𝓕.le 0))]
    {X Y : ℕ → Ω → E} (hX : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    IsPredictableProjection 𝓕 P X Y ↔ IsStronglyPredictable 𝓕 Y ∧
      Y 0 =ᵐ[P] P[X 0 | 𝓕 0] ∧ ∀ n, Y (n + 1) =ᵐ[P] P[X (n + 1) | 𝓕 n] := by
  have : SigmaFinite (P.trim (𝓕.le ⊥)) := by
    simpa only [Nat.bot_eq_zero] using ‹SigmaFinite (P.trim (𝓕.le 0))›
  have h0 : 𝓕.leftMeasurableSpace (fun _ ↦ WithTop.some 0) = 𝓕 0 := by
    simpa only [← WithTop.coe_bot, Nat.bot_eq_zero] using 𝓕.leftMeasurableSpace_const_bot
  have hsucc (n : ℕ) : 𝓕.leftMeasurableSpace (fun _ ↦ WithTop.some (n + 1)) = 𝓕 n :=
    Filtration.leftMeasurableSpace_const_of_covBy (Order.covBy_add_one n)
  rw [isPredictableProjection_iff_forall_ae_eq_condExp hX]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨?_, fun n ↦ ?_⟩, fun ⟨h₀, h₁⟩ t ↦ ?_⟩
  · simpa only [h0] using h 0
  · simpa only [hsucc] using h (n + 1)
  · cases t with
    | zero => simpa only [h0] using h₀
    | succ n => simpa only [hsucc] using h₁ n

end Countable

end MeasureTheory
