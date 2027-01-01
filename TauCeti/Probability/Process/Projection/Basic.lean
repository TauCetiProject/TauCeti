/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Indistinguishable
public import TauCeti.Probability.Process.StochasticInterval
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Projections of processes

The optional and the predictable projections of a process are two cases of one construction. A
*projection setting* `S` consists of a class `S.times` of random times, a σ-algebra
`S.measurableSpace` on `ι × Ω` and, for every `τ ∈ S.times`, a σ-algebra `S.past τ` on `Ω` of the
events known at `τ`. A process `Y` is a *projection* of a process `X` if it is strongly measurable
for `S.measurableSpace` and if, for every `τ ∈ S.times`, the variable `Y_τ 1_{τ < ∞}` is a version
of the conditional expectation of `X_τ 1_{τ < ∞}` given `S.past τ`. The optional projection is the
case of the stopping times, the optional σ-algebra and the σ-algebras `𝓕_τ`; the predictable
projection is the case of the predictable times, the predictable σ-algebra and the σ-algebras
`𝓕_{τ−}` of the strict past.

Projections replace a process that is only measurable by one that is known in the course of time.
For a compatible setting and a finite measure, they do not change the expectations at the times of
the class. They are the main tool for constructing compensators.

## Main definitions

* `MeasureTheory.ProjectionSetting ι Ω`: a class of random times with its σ-algebras.
* `MeasureTheory.IsProjection S P X Y`: `Y` is a projection of `X`.
* `MeasureTheory.ProjectionSetting.IsCompatible S`: the class of times and the σ-algebras of `S`
  fit together. The value at `τ ∈ S.times` of a process strongly measurable for `S.measurableSpace`
  is known at `τ`, and restricting `τ` to an event known at `τ` gives a time of the class.

## Main results

* `MeasureTheory.IsProjection.add`, `MeasureTheory.IsProjection.const_smul`,
  `MeasureTheory.IsProjection.clm_comp`: linearity, for every projection setting. Sums and
  continuous linear maps require the values of the projected processes at the times of `S` to be
  integrable.
* `MeasureTheory.IsProjection.isProjection_iff_of_past_le`: if `Z` is a projection of `X` for a
  setting with more times and more information, then `Z` and `X` have the same projections.
* `MeasureTheory.IsProjection.exists_norm_le`: for every projection setting, a process bounded by
  `C` which has a projection has a projection bounded by `C`.
* `MeasureTheory.IsProjection.limUnder`, `MeasureTheory.IsProjection.limUnder_of_norm_le`:
  projections pass to limits, for every projection setting, if at every `τ ∈ S.times` the values of
  the processes converge almost surely and are almost everywhere strongly measurable and dominated
  by an integrable variable. This holds for uniformly bounded, pointwise convergent, strongly
  measurable processes if the measure is finite and the times of `S` are measurable.
* `MeasureTheory.IsProjection.smul_left`: for a compatible setting `S` and a real process `Z`
  strongly measurable for `S.measurableSpace`, the process `Z Y` is a projection of `Z X` when `Y`
  is a projection of `X`, provided that the values of `X` and of `Z X` at the times of `S` are
  integrable. For bounded `Z`, integrability of the values of `X` suffices
  (`MeasureTheory.IsProjection.smul_left_of_norm_le`). In particular one can multiply by the
  indicator of a set of `S.measurableSpace` (`MeasureTheory.IsProjection.indicator`), in particular
  of a set of times (`MeasureTheory.IsProjection.indicator_times`).
* `MeasureTheory.ProjectionSetting.IsCompatible.isProjection_iff_integral_eq`: for a compatible
  setting, a measure which is σ-finite on the σ-algebras `S.past τ` and processes with integrable
  values at the times of `S`, characterization by the expectations
  `E[Y_τ 1_{τ < ∞}] = E[X_τ 1_{τ < ∞}]` for `τ ∈ S.times`.
* `MeasureTheory.ProjectionSetting.IsCompatible.exists_isProjection`: let `ι` be a linear order with
  a second-countable order topology and its Borel σ-algebra. For a finite measure and a compatible
  setting with measurable times, if the indicators of the rectangles `[a, b] × G` have projections,
  then every bounded strongly measurable process with values in a Banach space has a projection. By
  `MeasureTheory.ProjectionSetting.IsCompatible.exists_isProjection_of_integrable`, it is enough
  that the values of the process at the times of `S` are integrable.

## Implementation notes

The σ-algebra `S.past τ` depends on the proof of `τ ∈ S.times`, since the σ-algebra `𝓕_τ` of a
stopping time (`MeasureTheory.IsStoppingTime.measurableSpace`) does.

The conditions of `IsCompatible` do not include any section theorem. Those are only needed for the
uniqueness and the monotonicity of the projection up to evanescence
(`MeasureTheory.IsProjection.indist`, `MeasureTheory.IsProjection.ae_le`), not for its existence.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 14.2 and 14.4.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Theorems 5.1 and 5.2.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/Projection.lean` by Rémy Degenne, declarations `ProjectionSetting`,
`IsProjection`, `ProjectionSetting.IsAdmissible` and the lemmas on linearity, pull-out,
characterization by expectations, monotone limits and existence. The limit theorem is proved here
by dominated convergence, without monotonicity, and existence for values in a Banach space.
-/

public section

open Filter Function ProbabilityTheory Set
open scoped Topology

namespace MeasureTheory

variable {ι Ω E F : Type*}

/-- A *projection setting* on `ι × Ω`: a class of random times, a σ-algebra on `ι × Ω` and, for
every time `τ` of the class, a σ-algebra on `Ω` of the events known at `τ`. The projections for
such a setting are defined by `MeasureTheory.IsProjection`. -/
structure ProjectionSetting (ι Ω : Type*) where
  /-- The class of random times. -/
  times : Set (Ω → WithTop ι)
  /-- The σ-algebra on `ι × Ω` for which the projections are measurable. -/
  measurableSpace : MeasurableSpace (ι × Ω)
  /-- For `τ ∈ times`, the σ-algebra of the events known at `τ`. -/
  past : ∀ τ ∈ times, MeasurableSpace Ω

/-- A process `Y` is a *projection* of a process `X`, for the projection setting `S` and the measure
`P`, if `Y` is strongly measurable for the σ-algebra `S.measurableSpace` on `ι × Ω` and for every
`τ ∈ S.times`, `Y_τ 1_{τ < ∞}` is a version of the conditional expectation of `X_τ 1_{τ < ∞}` given
the σ-algebra `S.past τ` of the events known at `τ`. -/
structure IsProjection {mΩ : MeasurableSpace Ω} [Nonempty ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : ProjectionSetting ι Ω) (P : Measure Ω) (X Y : ι → Ω → E) : Prop where
  /-- The projection is strongly measurable for `S.measurableSpace`. -/
  stronglyMeasurable : StronglyMeasurable[S.measurableSpace] (uncurry Y)
  /-- The value of the projection at `τ ∈ S.times` is the conditional expectation given `S.past τ`
  of the value of the process. -/
  indicator_stoppedValue_ae_eq : ∀ τ (hτ : τ ∈ S.times),
    {ω | τ ω ≠ ⊤}.indicator (stoppedValue Y τ)
      =ᵐ[P] P[{ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) | S.past τ hτ]

variable {mΩ : MeasurableSpace Ω} [Nonempty ι] {S : ProjectionSetting ι Ω} {P : Measure Ω}

/-! ### Linearity -/

section Linear

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {X X' Y Y' : ι → Ω → E}

omit [CompleteSpace E] in
/-- The zero process is a projection of the zero process. -/
theorem isProjection_zero : IsProjection S P (0 : ι → Ω → E) 0 := by
  refine ⟨stronglyMeasurable_const, fun τ hτ ↦ ?_⟩
  have h : {ω | τ ω ≠ ⊤}.indicator (stoppedValue (0 : ι → Ω → E) τ) = 0 := by
    ext ω
    simp [stoppedValue]
  rw [h, condExp_zero]

namespace IsProjection

/-- A projection of `X` is a projection of every process indistinguishable from `X`. -/
theorem congr_left (hY : IsProjection S P X Y) (h : X ≡ᵐ[P] X') : IsProjection S P X' Y := by
  refine ⟨hY.stronglyMeasurable, fun τ hτ ↦ (hY.indicator_stoppedValue_ae_eq τ hτ).trans
    (condExp_congr_ae ?_)⟩
  filter_upwards [h] with ω hω
  simp only [indicator, stoppedValue, hω]

omit [CompleteSpace E] in
/-- A process which is strongly measurable for `S.measurableSpace` and indistinguishable from a
projection of `X` is a projection of `X`. -/
theorem congr_right (hY : IsProjection S P X Y)
    (hY' : StronglyMeasurable[S.measurableSpace] (uncurry Y')) (h : Y ≡ᵐ[P] Y') :
    IsProjection S P X Y' := by
  refine ⟨hY', fun τ hτ ↦ EventuallyEq.trans ?_ (hY.indicator_stoppedValue_ae_eq τ hτ)⟩
  filter_upwards [h] with ω hω
  simp only [indicator, stoppedValue, hω]

/-- The projection is additive, on processes whose values at the times of `S` are integrable. -/
theorem add (hY : IsProjection S P X Y) (hY' : IsProjection S P X' Y')
    (hX : ∀ τ ∈ S.times, Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hX' : ∀ τ ∈ S.times, Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X' τ)) P) :
    IsProjection S P (X + X') (Y + Y') := by
  refine ⟨hY.stronglyMeasurable.add hY'.stronglyMeasurable, fun τ hτ ↦ ?_⟩
  have h (Z Z' : ι → Ω → E) : {ω | τ ω ≠ ⊤}.indicator (stoppedValue (Z + Z') τ) =
      {ω | τ ω ≠ ⊤}.indicator (stoppedValue Z τ) + {ω | τ ω ≠ ⊤}.indicator (stoppedValue Z' τ) := by
    rw [stoppedValue_add, indicator_add']
  rw [h, h]
  exact ((hY.indicator_stoppedValue_ae_eq τ hτ).add (hY'.indicator_stoppedValue_ae_eq τ hτ)).trans
    (condExp_add (hX τ hτ) (hX' τ hτ) _).symm

/-- The projection commutes with multiplication by a scalar. -/
theorem const_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (hY : IsProjection S P X Y) (c : 𝕜) : IsProjection S P (c • X) (c • Y) := by
  refine ⟨hY.stronglyMeasurable.const_smul c, fun τ hτ ↦ ?_⟩
  have h (Z : ι → Ω → E) : {ω | τ ω ≠ ⊤}.indicator (stoppedValue (c • Z) τ) =
      c • {ω | τ ω ≠ ⊤}.indicator (stoppedValue Z τ) := by
    rw [stoppedValue_const_smul]
    exact indicator_const_smul _ _ _
  rw [h, h]
  exact ((hY.indicator_stoppedValue_ae_eq τ hτ).const_smul c).trans (condExp_smul c _ _).symm

/-- The projection commutes with negation. -/
theorem neg (hY : IsProjection S P X Y) :
    IsProjection S P (-X) (-Y) := by
  simpa using hY.const_smul (-1 : ℝ)

/-- The projection commutes with subtraction, on processes whose values at the times of `S` are
integrable. -/
theorem sub (hY : IsProjection S P X Y) (hY' : IsProjection S P X' Y')
    (hX : ∀ τ ∈ S.times, Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hX' : ∀ τ ∈ S.times, Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X' τ)) P) :
    IsProjection S P (X - X') (Y - Y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine hY.add hY'.neg hX fun τ hτ ↦ ?_
  have h : {ω | τ ω ≠ ⊤}.indicator (stoppedValue (-X') τ) =
      -{ω | τ ω ≠ ⊤}.indicator (stoppedValue X' τ) := by
    rw [stoppedValue_neg, indicator_neg']
  exact h ▸ (hX' τ hτ).neg

/-- The projection commutes with continuous linear maps, on processes whose values at the times of
`S` are integrable. -/
theorem clm_comp [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hY : IsProjection S P X Y)
    (hX : ∀ τ ∈ S.times, Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (L : E →L[ℝ] F) : IsProjection S P (fun t ω ↦ L (X t ω)) (fun t ω ↦ L (Y t ω)) := by
  refine ⟨L.continuous.comp_stronglyMeasurable hY.stronglyMeasurable, fun τ hτ ↦ ?_⟩
  have h (Z : ι → Ω → E) : {ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun t ω ↦ L (Z t ω)) τ) =
      L ∘ {ω | τ ω ≠ ⊤}.indicator (stoppedValue Z τ) := by
    rw [stoppedValue_comp]
    exact indicator_comp_of_zero (map_zero L)
  rw [h, h]
  exact ((hY.indicator_stoppedValue_ae_eq τ hτ).fun_comp L).trans
    (L.comp_condExp_comm (hX τ hτ))

end IsProjection

end Linear

/-! ### Tower property -/

/-- *Tower property of projections*: let `Z` be a projection of `X` for a setting `T` which has all
the times of `S` and knows at least as much as `S` at them. Then `Z` and `X` have the same
projections for `S`. -/
theorem IsProjection.isProjection_iff_of_past_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ProjectionSetting ι Ω} {X Y Z : ι → Ω → E} (hZ : IsProjection T P X Z)
    (hsub : S.times ⊆ T.times) (hle : ∀ τ (hτ : τ ∈ S.times), S.past τ hτ ≤ T.past τ (hsub hτ))
    (hT : ∀ τ (hτ : τ ∈ S.times), T.past τ (hsub hτ) ≤ mΩ) :
    IsProjection S P Z Y ↔ IsProjection S P X Y := by
  have key (τ) (hτ : τ ∈ S.times) :
      P[{ω | τ ω ≠ ⊤}.indicator (stoppedValue Z τ) | S.past τ hτ] =ᵐ[P]
        P[{ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) | S.past τ hτ] := by
    have hS := (hle τ hτ).trans (hT τ hτ)
    by_cases hσ : SigmaFinite (P.trim hS)
    · have : SigmaFinite (P.trim (hT τ hτ)) := sigmaFiniteTrim_mono (hT τ hτ) (hle τ hτ)
      exact (condExp_congr_ae (hZ.indicator_stoppedValue_ae_eq τ (hsub hτ))).trans
        (condExp_condExp_of_le (hle τ hτ) (hT τ hτ))
    -- otherwise both conditional expectations vanish by convention
    · rw [condExp_of_not_sigmaFinite hS hσ, condExp_of_not_sigmaFinite hS hσ]
  exact ⟨fun h ↦ ⟨h.stronglyMeasurable, fun τ hτ ↦
      (h.indicator_stoppedValue_ae_eq τ hτ).trans (key τ hτ)⟩,
    fun h ↦ ⟨h.stronglyMeasurable, fun τ hτ ↦
      (h.indicator_stoppedValue_ae_eq τ hτ).trans (key τ hτ).symm⟩⟩

/-! ### Bounded projections -/

/-- If a process bounded by a constant has a projection, then it has a projection which is bounded
by the same constant. -/
theorem IsProjection.exists_norm_le [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X Y : ι → Ω → E} (hY : IsProjection S P X Y) {C : ℝ} (hC : ∀ t ω, ‖X t ω‖ ≤ C) :
    ∃ Z, IsProjection S P X Z ∧ ∀ t ω, ‖Z t ω‖ ≤ C := by
  -- set `Y` to zero where it exceeds the bound: almost surely this does not change its value at a
  -- given time of `S`, which is a conditional expectation of a variable bounded by `C`
  let T : E → E := fun y ↦ if ‖y‖ ≤ C then y else 0
  refine ⟨fun t ω ↦ T (Y t ω), ⟨hY.stronglyMeasurable.ite_norm_le C, fun τ hτ ↦ ?_⟩, fun t ω ↦ ?_⟩
  · have hbdd : ∀ᵐ ω ∂P, ‖{ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) ω‖ ≤ C :=
      ae_of_all _ fun ω ↦ (norm_indicator_le_norm_self _ ω).trans (hC _ ω)
    filter_upwards [hY.indicator_stoppedValue_ae_eq τ hτ,
      ae_bdd_norm_condExp_of_ae_bdd_norm hbdd] with ω h₁ h₂
    rw [← h₁] at h₂ ⊢
    rw [stoppedValue_comp]
    exact (congrFun (indicator_comp_of_zero (g := T) (by simp [T])) ω).trans (ite_eq_left h₂)
  · simpa only [indicator_apply, mem_ofPred_eq] using
      TauCeti.norm_indicator_setOf_norm_le_le (Y t) ((norm_nonneg _).trans (hC t ω)) ω

/-! ### Dominated limits -/

section Limit

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- *Dominated limits of projections.* Let `Y n` be projections of `X n`. Suppose that, at every
time `τ` of `S`, the variables `(X n)_τ 1_{τ < ∞}` are almost everywhere strongly measurable,
dominated by one integrable variable, and converge almost surely to `Z_τ 1_{τ < ∞}`. Then the
pointwise limit of the `Y n` (with an arbitrary fixed value where it does not exist) is a projection
of `Z`. -/
theorem IsProjection.limUnder {X Y : ℕ → ι → Ω → E} {Z : ι → Ω → E}
    (hY : ∀ n, IsProjection S P (X n) (Y n))
    (hX : ∀ n, ∀ τ ∈ S.times,
      AEStronglyMeasurable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue (X n) τ)) P)
    (hdom : ∀ τ ∈ S.times, ∃ bound : Ω → ℝ, Integrable bound P ∧
      ∀ n, ∀ᵐ ω ∂P, ‖{ω | τ ω ≠ ⊤}.indicator (stoppedValue (X n) τ) ω‖ ≤ bound ω)
    (hlim : ∀ τ ∈ S.times, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ {ω | τ ω ≠ ⊤}.indicator (stoppedValue (X n) τ) ω) atTop
        (𝓝 ({ω | τ ω ≠ ⊤}.indicator (stoppedValue Z τ) ω))) :
    IsProjection S P Z (fun t ω ↦ atTop.limUnder (Y · t ω)) := by
  refine ⟨@StronglyMeasurable.limUnder _ _ _ S.measurableSpace _ _ _ _ _ _ _
    fun n ↦ (hY n).stronglyMeasurable, fun τ hτ ↦ ?_⟩
  obtain ⟨bound, hbound, hle⟩ := hdom τ hτ
  -- the values at `τ` of the `Y n` are conditional expectations of a dominated sequence
  have h : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ P[{ω | τ ω ≠ ⊤}.indicator (stoppedValue (X n) τ) | S.past τ hτ] ω) atTop
      (𝓝 (P[{ω | τ ω ≠ ⊤}.indicator (stoppedValue Z τ) | S.past τ hτ] ω)) := by
    by_cases hm : S.past τ hτ ≤ mΩ
    swap; · simp [condExp_of_not_le hm]
    by_cases hP : SigmaFinite (P.trim hm)
    swap; · simp [condExp_of_not_sigmaFinite hm hP]
    have hZ : Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue Z τ)) P :=
      ⟨aestronglyMeasurable_of_tendsto_ae _ (hX · τ hτ) (hlim τ hτ),
        hasFiniteIntegral_of_dominated_convergence hbound.hasFiniteIntegral hle (hlim τ hτ)⟩
    exact (hZ.isRelativeCondExp_condExp (hm := hm)).ae_tendsto_of_dominated_convergence
      (fun n ↦ (hbound.mono' (hX n τ hτ) (hle n)).isRelativeCondExp_condExp) (hX · τ hτ)
      hbound.sigmaIntegrable hle (hlim τ hτ)
  filter_upwards [h, ae_all_iff.2 fun n ↦ (hY n).indicator_stoppedValue_ae_eq τ hτ]
    with ω hω hYω
  simp only [← hYω] at hω
  by_cases hτω : τ ω = ⊤
  · simpa [hτω, eq_comm] using hω
  · simp only [ne_eq, hτω, not_false_eq_true, indicator_of_mem, mem_ofPred_eq, stoppedValue] at hω ⊢
    exact hω.limUnder_eq

/-- *Bounded limits of projections.* Let `Y n` be projections of `X n`, where the processes `X n`
are strongly measurable, bounded by one constant and converge pointwise to `Z`. If the times of `S`
are measurable and the measure is finite, then the pointwise limit of the `Y n` (with an arbitrary
fixed value where it does not exist) is a projection of `Z`. -/
theorem IsProjection.limUnder_of_norm_le [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] [IsFiniteMeasure P] {X Y : ℕ → ι → Ω → E} {Z : ι → Ω → E}
    (hY : ∀ n, IsProjection S P (X n) (Y n)) (hS : ∀ τ ∈ S.times, Measurable τ)
    (hX : ∀ n, StronglyMeasurable (uncurry (X n))) {C : ℝ} (hC : ∀ n t ω, ‖X n t ω‖ ≤ C)
    (hlim : ∀ t ω, Tendsto (X · t ω) atTop (𝓝 (Z t ω))) :
    IsProjection S P Z (fun t ω ↦ atTop.limUnder (Y · t ω)) :=
  .limUnder hY (fun n τ hτ ↦ (integrable_indicator_stoppedValue_of_norm_le (hX n) (hC n)
    (hS τ hτ)).aestronglyMeasurable)
    (fun _ _ ↦ ⟨fun _ ↦ C, integrable_const C, fun n ↦ ae_of_all _ fun ω ↦
      (norm_indicator_le_norm_self _ ω).trans (hC n _ ω)⟩)
    fun τ _ ↦ ae_of_all _ fun ω ↦ by
      by_cases hω : τ ω = ⊤
      · simp [hω]
      · simpa [hω, stoppedValue] using hlim _ ω

end Limit

/-! ### Compatible projection settings -/

open scoped Classical in
/-- A projection setting `S` is *compatible* if, for every `τ ∈ S.times`, the events known at `τ`
are measurable, the event that the graph of `τ` meets a set of `S.measurableSpace` is known at `τ`,
and the restriction of `τ` to an event known at `τ` is again a time of `S`.

An example is given by the stopping times of a filtration `𝓕`, with the optional σ-algebra and the
σ-algebras `𝓕_τ` (`MeasureTheory.ProjectionSetting.isCompatible_optional`). -/
structure ProjectionSetting.IsCompatible [mΩ : MeasurableSpace Ω] (S : ProjectionSetting ι Ω) :
    Prop where
  /-- The σ-algebras `S.past τ` are sub-σ-algebras of the ambient σ-algebra. -/
  past_le : ∀ τ (hτ : τ ∈ S.times), S.past τ hτ ≤ mΩ
  /-- For `τ ∈ S.times` and a set `B` of `S.measurableSpace`, the projection of `[[τ]] ∩ B` on `Ω`
  is `S.past τ`-measurable. -/
  measurableSet_snd_stochGraph_inter : ∀ τ (hτ : τ ∈ S.times) {B : Set (ι × Ω)},
    MeasurableSet[S.measurableSpace] B → MeasurableSet[S.past τ hτ] (Prod.snd '' (stochGraph τ ∩ B))
  /-- The restriction of `τ ∈ S.times` to a set of `S.past τ` (equal to `τ` on the set and to `⊤`
  elsewhere) is in `S.times`. -/
  piecewise_top_mem : ∀ τ (hτ : τ ∈ S.times) {A : Set Ω}, MeasurableSet[S.past τ hτ] A →
    A.piecewise τ (fun _ ↦ ⊤) ∈ S.times

/-- For a compatible projection setting `S` and `τ ∈ S.times`, the value at `τ` of a process
strongly measurable for `S.measurableSpace`, set to `0` where `τ` is infinite, is strongly
measurable for `S.past τ`. -/
theorem ProjectionSetting.IsCompatible.stronglyMeasurable_indicator_stoppedValue
    [TopologicalSpace E] [Zero E] (hS : S.IsCompatible) {X : ι → Ω → E}
    (hX : StronglyMeasurable[S.measurableSpace] (uncurry X)) {τ : Ω → WithTop ι}
    (hτ : τ ∈ S.times) :
    StronglyMeasurable[S.past τ hτ] ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) := by
  have hS' {B : Set (ι × Ω)} (hB : MeasurableSet[S.measurableSpace] B) :
      MeasurableSet[S.past τ hτ] (Prod.snd '' (stochGraph τ ∩ B)) :=
    hS.measurableSet_snd_stochGraph_inter τ hτ hB
  let _ : MeasurableSpace Ω := S.past τ hτ
  let _ : MeasurableSpace (ι × Ω) := S.measurableSpace
  have hfin : MeasurableSet {ω | τ ω ≠ ⊤} := by simpa using hS' .univ
  -- on `{τ < ∞}`, the map `ω ↦ (τ ω, ω)` is measurable
  have hgraph : Measurable fun ω : {ω | τ ω ≠ ⊤} ↦ ((τ ω).untopA, (ω : Ω)) := fun B hB ↦ by
    refine ⟨_, hS' hB, ?_⟩
    ext ⟨ω, hω⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω
    simp [snd_image_stochGraph_inter, ← ht]
  refine stronglyMeasurable_of_restrict_of_restrict_compl hfin ?_ ?_
  · convert hX.comp_measurable hgraph using 1
    ext ⟨ω, hω⟩
    simp only [domRestrict_apply, indicator_of_mem hω]
    rfl
  · convert stronglyMeasurable_const (b := (0 : E)) using 1
    ext ⟨ω, hω⟩
    exact indicator_of_notMem hω _

section Compatible

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- *Pull-out property of the projection*: for a compatible setting `S` and a real process `Z`
strongly measurable for `S.measurableSpace`, if `Y` is a projection of `X`, then `Z Y` is a
projection of `Z X`, provided that the values of `X` and of `Z X` at the times of `S` are
integrable. -/
theorem IsProjection.smul_left [CompleteSpace E] {X Y : ι → Ω → E} (hY : IsProjection S P X Y)
    (hS : S.IsCompatible) {Z : ι → Ω → ℝ} (hZ : StronglyMeasurable[S.measurableSpace] (uncurry Z))
    (hX : ∀ τ ∈ S.times, Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hZX : ∀ τ ∈ S.times, Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue (Z • X) τ)) P) :
    IsProjection S P (Z • X) (Z • Y) := by
  refine ⟨hZ.smul hY.stronglyMeasurable, fun τ hτ ↦ ?_⟩
  rw [indicator_stoppedValue_smul, indicator_stoppedValue_smul]
  exact (EventuallyEq.rfl.smul (hY.indicator_stoppedValue_ae_eq τ hτ)).trans
    (condExp_smul_of_aestronglyMeasurable_left
      (hS.stronglyMeasurable_indicator_stoppedValue hZ hτ).aestronglyMeasurable
      (indicator_stoppedValue_smul Z X τ ▸ hZX τ hτ)
      (hX τ hτ)).symm

/-- *Pull-out property of the projection*, for a compatible setting `S` and a bounded real process
`Z` strongly measurable for `S.measurableSpace`: if `Y` is a projection of `X`, then `Z Y` is a
projection of `Z X`, provided that the values of `X` at the times of `S` are integrable. -/
theorem IsProjection.smul_left_of_norm_le [CompleteSpace E] {X Y : ι → Ω → E}
    (hY : IsProjection S P X Y) (hS : S.IsCompatible) {Z : ι → Ω → ℝ}
    (hZ : StronglyMeasurable[S.measurableSpace] (uncurry Z)) {C : ℝ} (hC : ∀ t ω, ‖Z t ω‖ ≤ C)
    (hX : ∀ τ ∈ S.times, Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    IsProjection S P (Z • X) (Z • Y) := by
  refine hY.smul_left hS hZ hX fun τ hτ ↦ ?_
  rw [indicator_stoppedValue_smul]
  exact (hX τ hτ).bdd_smul C ((hS.stronglyMeasurable_indicator_stoppedValue hZ hτ).mono
    (hS.past_le τ hτ)).aestronglyMeasurable (ae_of_all _ fun ω ↦
      (norm_indicator_le_norm_self _ ω).trans (hC _ ω))

/-- For a compatible setting `S` and a set `B` of `S.measurableSpace`, if `Y` is a projection of
`X`, then `1_B Y` is a projection of `1_B X`, provided that the values of `X` at the times of `S`
are integrable. -/
theorem IsProjection.indicator [CompleteSpace E] {X Y : ι → Ω → E} (hY : IsProjection S P X Y)
    (hS : S.IsCompatible) {B : Set (ι × Ω)} (hB : MeasurableSet[S.measurableSpace] B)
    (hX : ∀ τ ∈ S.times, Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    IsProjection S P (Function.curry (B.indicator (uncurry X)))
      (Function.curry (B.indicator (uncurry Y))) := by
  have hZ : StronglyMeasurable[S.measurableSpace]
      (uncurry (Function.curry (B.indicator (1 : ι × Ω → ℝ)))) := by
    rw [uncurry_curry]
    exact stronglyMeasurable_one.indicator hB
  have hmul (N : ι → Ω → E) :
      Function.curry (B.indicator (1 : ι × Ω → ℝ)) • N =
        Function.curry (B.indicator (uncurry N)) := by
    ext t ω
    by_cases h : (t, ω) ∈ B <;> simp [h]
  simpa only [hmul] using hY.smul_left_of_norm_le hS hZ (C := 1)
    (fun t ω ↦ by by_cases h : (t, ω) ∈ B <;> simp [h]) hX

/-- For a compatible setting `S` and a set `T` of times such that `T × Ω` belongs to
`S.measurableSpace`, if `Y` is a projection of `X`, then `1_T Y` is a projection of `1_T X`,
provided that the values of `X` at the times of `S` are integrable. -/
theorem IsProjection.indicator_times [CompleteSpace E] {X Y : ι → Ω → E}
    (hY : IsProjection S P X Y) (hS : S.IsCompatible) {T : Set ι}
    (hT : MeasurableSet[S.measurableSpace] (Prod.fst ⁻¹' T : Set (ι × Ω)))
    (hX : ∀ τ ∈ S.times, Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    IsProjection S P (T.indicator X) (T.indicator Y) := by
  have h (N : ι → Ω → E) :
      Function.curry ((Prod.fst ⁻¹' T).indicator (uncurry N)) = T.indicator N := by
    ext t ω
    by_cases ht : t ∈ T <;> simp [ht]
  simpa only [h] using hY.indicator hS hT hX

namespace ProjectionSetting.IsCompatible

variable {X Y : ι → Ω → E}

/-- A process strongly measurable for `S.measurableSpace` is its own projection, as soon as its
values at the times of `S` are integrable and the measure is σ-finite on the σ-algebras `S.past τ`,
for instance finite. -/
theorem isProjection_self (hS : S.IsCompatible)
    (hσ : ∀ τ (hτ : τ ∈ S.times), SigmaFinite (P.trim (hS.past_le τ hτ)))
    (hX : StronglyMeasurable[S.measurableSpace] (uncurry X))
    (hXi : ∀ τ ∈ S.times, Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    IsProjection S P X X :=
  ⟨hX, fun τ hτ ↦ by
    have := hσ τ hτ
    exact (condExp_of_stronglyMeasurable (hS.past_le τ hτ)
      (hS.stronglyMeasurable_indicator_stoppedValue hX hτ) (hXi τ hτ)).symm.eventuallyEq⟩

/-- *Characterization of the projection by expectations*: if the values of `X` and `Y` at the times
of `S` are integrable and the measure is σ-finite on the σ-algebras `S.past τ`, for instance finite,
then `Y` is a projection of `X` if and only if `Y` is strongly measurable for `S.measurableSpace`
and `E[Y_τ 1_{τ < ∞}] = E[X_τ 1_{τ < ∞}]` for every `τ ∈ S.times`. -/
theorem isProjection_iff_integral_eq [CompleteSpace E] (hS : S.IsCompatible)
    (hσ : ∀ τ (hτ : τ ∈ S.times), SigmaFinite (P.trim (hS.past_le τ hτ)))
    (hX : ∀ τ ∈ S.times, Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hY : ∀ τ ∈ S.times, Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue Y τ)) P) :
    IsProjection S P X Y ↔ StronglyMeasurable[S.measurableSpace] (uncurry Y) ∧ ∀ τ ∈ S.times,
      ∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue Y τ) ω ∂P =
        ∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) ω ∂P := by
  classical
  refine ⟨fun h ↦ ⟨h.stronglyMeasurable, fun τ hτ ↦ ?_⟩, fun ⟨hYm, h⟩ ↦ ⟨hYm, fun τ hτ ↦ ?_⟩⟩
  · have := hσ τ hτ
    rw [integral_congr_ae (h.indicator_stoppedValue_ae_eq τ hτ), integral_condExp (hS.past_le τ hτ)]
  have hm := hS.past_le τ hτ
  have := hσ τ hτ
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (hX τ hτ) (fun _ _ _ ↦ (hY τ hτ).integrableOn)
    (fun A hA _ ↦ ?_) (hS.stronglyMeasurable_indicator_stoppedValue hYm hτ).aestronglyMeasurable
  -- the integral over `A` is the expectation at the restriction of `τ` to `A`
  have hA' := h _ (hS.piecewise_top_mem τ hτ hA)
  rwa [indicator_stoppedValue_piecewise_top, indicator_stoppedValue_piecewise_top,
    integral_indicator (hm _ hA), integral_indicator (hm _ hA)] at hA'

/-! ### Existence -/

variable [IsFiniteMeasure P] [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]

/-- Let `ι` be a linear order with a second-countable order topology and its Borel σ-algebra. For a
compatible setting with measurable times and a finite measure, if the indicators of the rectangles
`[a, b] × G` have projections, then the indicator of every measurable set of `ι × Ω` has a
projection. -/
theorem exists_isProjection_indicator (hS : S.IsCompatible) (hτ : ∀ τ ∈ S.times, Measurable τ)
    (h_Icc : ∀ (a b : ι) {G : Set Ω}, a ≤ b → MeasurableSet G →
      ∃ Y, IsProjection S P (curry ((Icc a b ×ˢ G).indicator fun _ ↦ (1 : ℝ))) Y)
    {B : Set (ι × Ω)} (hB : MeasurableSet B) :
    ∃ Y, IsProjection S P (curry (B.indicator fun _ ↦ (1 : ℝ))) Y := by
  have hle (B : Set (ι × Ω)) (t : ι) (ω : Ω) : ‖curry (B.indicator fun _ ↦ (1 : ℝ)) t ω‖ ≤ 1 :=
    (norm_indicator_le_norm_self _ _).trans_eq norm_one
  have hmeas {B : Set (ι × Ω)} (hB : MeasurableSet B) :
      StronglyMeasurable (uncurry (curry (B.indicator fun _ ↦ (1 : ℝ)))) := by
    simpa only [uncurry_curry] using stronglyMeasurable_const.indicator hB
  have hint {B : Set (ι × Ω)} (hB : MeasurableSet B) (τ) (h : τ ∈ S.times) :
      Integrable ({ω | τ ω ≠ ⊤}.indicator
        (stoppedValue (curry (B.indicator fun _ ↦ (1 : ℝ))) τ)) P :=
    integrable_indicator_stoppedValue_of_norm_le (hmeas hB) (hle B) (hτ τ h)
  have hgen := MeasurableSpace.prod_eq_generateFrom_Icc_prod (ι := ι) (Ω := Ω)
  induction B, hB using MeasurableSpace.induction_on_inter hgen
      ((isPiSystem_Icc id id).prod MeasurableSpace.isPiSystem_measurableSet) with
  | empty => exact ⟨0, by simpa using! isProjection_zero (S := S) (P := P) (E := ℝ)⟩
  | basic B hB =>
    obtain ⟨_, ⟨a, b, hab, rfl⟩, G, hG, rfl⟩ := hB
    exact h_Icc a b hab hG
  | compl B hB ih =>
    obtain ⟨Y, hY⟩ := ih
    have huniv : IsProjection S P (curry (univ.indicator fun _ ↦ (1 : ℝ)))
        (curry (univ.indicator fun _ ↦ (1 : ℝ))) :=
      hS.isProjection_self (fun _ _ ↦ inferInstance)
        (by simpa only [uncurry_curry, indicator_univ] using stronglyMeasurable_const) (hint .univ)
    refine ⟨_, (huniv.sub hY (hint .univ) (hint hB)).congr_left (ae_of_all _ fun ω t ↦ ?_)⟩
    by_cases h : (t, ω) ∈ B <;> simp [Function.curry, h]
  | iUnion f hdisj hf ih =>
    choose Y hY using ih
    -- the finite unions have projections, and their indicators converge boundedly
    have hfin (N : ℕ) : ∃ Z, IsProjection S P
        (curry ((⋃ i ∈ Finset.range N, f i).indicator fun _ ↦ (1 : ℝ))) Z := by
      induction N with
      | zero => exact ⟨0, by simpa using! isProjection_zero (S := S) (P := P) (E := ℝ)⟩
      | succ N ih =>
        obtain ⟨Z, hZ⟩ := ih
        have hd : Disjoint (f N) (⋃ i ∈ Finset.range N, f i) :=
          disjoint_iUnion₂_right.2 fun i hi ↦ hdisj (Finset.mem_range.1 hi).ne'
        refine ⟨_, ((hY N).add hZ (hint (hf N)) (hint (Finset.measurableSet_biUnion _
          fun i _ ↦ hf i))).congr_left (ae_of_all _ fun ω t ↦ ?_)⟩
        rw [Finset.range_add_one, Finset.set_biUnion_insert, indicator_union_of_disjoint hd]
        rfl
    choose Z hZ using hfin
    exact ⟨_, .limUnder_of_norm_le hZ hτ
      (fun N ↦ hmeas (Finset.measurableSet_biUnion _ fun i _ ↦ hf i)) (fun N ↦ hle _)
      fun t ω ↦ ((tendsto_indicator_biUnion_finset f _ (t, ω)).comp tendsto_finset_range).mono_right
        (pure_le_nhds _)⟩

/-- *Existence of the projection.* Let `ι` be a linear order with a second-countable order topology
and its Borel σ-algebra. For a compatible setting with measurable times and a finite measure, if the
indicators of the rectangles `[a, b] × G` have projections, then every bounded strongly measurable
process with values in a Banach space has a projection. -/
theorem exists_isProjection [CompleteSpace E] (hS : S.IsCompatible)
    (hτ : ∀ τ ∈ S.times, Measurable τ)
    (h_Icc : ∀ (a b : ι) {G : Set Ω}, a ≤ b → MeasurableSet G →
      ∃ Y, IsProjection S P (curry ((Icc a b ×ˢ G).indicator fun _ ↦ (1 : ℝ))) Y)
    (hX : StronglyMeasurable (uncurry X)) {C : ℝ} (hC : ∀ t ω, ‖X t ω‖ ≤ C) :
    ∃ Y, IsProjection S P X Y := by
  -- simple processes have projections
  have hsimple (g : SimpleFunc (ι × Ω) E) : ∃ Y, IsProjection S P (curry g) Y := by
    have hint (g : SimpleFunc (ι × Ω) E) (τ) (h : τ ∈ S.times) :
        Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue (curry g) τ)) P := by
      obtain ⟨C, hC⟩ := g.exists_forall_norm_le
      exact integrable_indicator_stoppedValue_of_norm_le (X := curry g)
        g.stronglyMeasurable (fun t ω ↦ hC (t, ω)) (hτ τ h)
    induction g using SimpleFunc.induction with
    | @const c B hB =>
      obtain ⟨Y, hY⟩ := hS.exists_isProjection_indicator hτ h_Icc hB
      refine ⟨_, (hY.clm_comp (fun τ h ↦ ?_) (ContinuousLinearMap.toSpanSingleton ℝ c)).congr_left
        (ae_of_all _ fun ω t ↦ ?_)⟩
      · exact integrable_indicator_stoppedValue_of_norm_le (C := 1)
          (X := curry (B.indicator fun _ ↦ (1 : ℝ))) (stronglyMeasurable_const.indicator hB)
          (fun t ω ↦ (norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) (t, ω)).trans_eq norm_one)
          (hτ τ h)
      · by_cases h : (t, ω) ∈ B <;> simp [Function.curry, h]
    | @add f g _ hf hg =>
      obtain ⟨Y, hY⟩ := hf
      obtain ⟨Y', hY'⟩ := hg
      have hadd : curry (f + g : SimpleFunc (ι × Ω) E) = curry f + curry g := by
        rw [FunLike.coe_add]
        ext t ω
        simp only [curry_apply, Pi.add_apply]
      rw [hadd]
      exact ⟨_, hY.add hY' (hint f) (hint g)⟩
  choose Y hY using fun n ↦ hsimple (hX.approxBounded (max C 0) n)
  exact ⟨_, .limUnder_of_norm_le hY hτ
    (fun n ↦ (hX.approxBounded (max C 0) n).stronglyMeasurable)
    (fun n t ω ↦ hX.norm_approxBounded_le (le_max_right _ _) n (t, ω))
    fun t ω ↦ hX.tendsto_approxBounded_of_norm_le ((hC t ω).trans (le_max_left _ _))⟩

/-- *Existence of the projection, for processes integrable at the times of the setting.* Let `ι` be
a linear order with a second-countable order topology and its Borel σ-algebra. For a compatible
setting with measurable times and a finite measure, if the indicators of the rectangles `[a, b] × G`
have projections, then every strongly measurable process with values in a Banach space has a
projection, provided that its values at the times of `S`, set to `0` where the time is infinite, are
integrable. -/
theorem exists_isProjection_of_integrable [CompleteSpace E] (hS : S.IsCompatible)
    (hτ : ∀ τ ∈ S.times, Measurable τ)
    (h_Icc : ∀ (a b : ι) {G : Set Ω}, a ≤ b → MeasurableSet G →
      ∃ Y, IsProjection S P (curry ((Icc a b ×ˢ G).indicator fun _ ↦ (1 : ℝ))) Y)
    (hX : StronglyMeasurable (uncurry X))
    (hXi : ∀ τ ∈ S.times, Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    ∃ Y, IsProjection S P X Y := by
  -- the truncations `X 1_{‖X‖ ≤ n}` are bounded, and dominated by `X` at the times of `S`
  obtain ⟨Z, hZ, -, hZn, hZX, hlim⟩ := hX.exists_seq_tendsto_norm_le
  have hZn' (n : ℕ) (t : ι) (ω : Ω) : ‖curry (Z n) t ω‖ ≤ n := hZn n (t, ω)
  choose Y hY using fun n ↦ hS.exists_isProjection (X := curry (Z n)) hτ h_Icc (hZ n) (hZn' n)
  refine ⟨_, .limUnder hY (fun n τ h ↦ (integrable_indicator_stoppedValue_of_norm_le
    (X := curry (Z n)) (hZ n) (hZn' n) (hτ τ h)).aestronglyMeasurable)
    (fun τ h ↦ ⟨_, (hXi τ h).norm, fun n ↦ ae_of_all _ fun ω ↦ ?_⟩)
    fun τ _ ↦ ae_of_all _ fun ω ↦ ?_⟩
  · simpa only [norm_indicator_eq_indicator_norm] using indicator_le_indicator (hZX n (_, ω))
  · by_cases hω : τ ω = ⊤
    · simp [hω]
    · simpa [hω, stoppedValue] using hlim (_, ω)

end ProjectionSetting.IsCompatible

end Compatible

end MeasureTheory
