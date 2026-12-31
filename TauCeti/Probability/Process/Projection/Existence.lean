/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Optional
public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.Process.Projection.Optional
public import TauCeti.Probability.Process.Projection.Predictable
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.RightLimit
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Projection.Martingale

/-!
# Existence of the optional and predictable projections

Let `𝓕` be a filtration satisfying the usual conditions for a finite measure `P`. This file proves
that a jointly strongly measurable process `X` with values in a Banach space has an optional
projection as soon as the variables `X_τ 1_{τ < ∞}` are integrable, for all stopping times `τ`, and
a predictable projection as soon as they are integrable for all predictable times `τ`. In particular
every bounded jointly strongly measurable process has both, and they can be chosen with the same
bound. For real processes, or more generally with values in a separable space, joint strong
measurability is the same as joint measurability.

The projections are explicit for processes which do not depend on time. If `ξ` is an integrable
variable and `M` is an optional process with right-continuous paths such that `M_t = E[ξ | 𝓕_t]` for
every `t`, then `M` is an optional projection of the process equal to `ξ` at all times: this is the
optional sampling theorem for the martingale `M` closed by `ξ`, at stopping times which may be
infinite. Multiplying by the indicator of a Borel set `S` of times, `1_S M` is an optional
projection of `1_S ξ`. If `M` is adapted with càdlàg paths, the predictable projections are obtained
by replacing `M` by its left-limit process `M₋`, since `M₋` is the predictable projection of the
martingale `M`. When `ξ` is the indicator of an event, this gives the projections of the indicator
of a rectangle, and the general case follows by a monotone class argument.

The usual conditions are only used to choose `M` with càdlàg paths. For the optional projection,
time is any nonempty second-countable linear order with the order topology. For the predictable
projection, it is moreover conditionally complete with a least element.

## Main results

* `MeasureTheory.IsStronglyOptional.isOptionalProjection_const`: the optional projection of a
  process constant in time.
* `MeasureTheory.IsStronglyOptional.isOptionalProjection_indicator`: the optional projection of a
  process constant in time, multiplied by the indicator of a set of times.
* `MeasureTheory.IsStronglyOptional.isOptionalProjection_indicator_prod`: the optional projection of
  the indicator of a rectangle `S × G`.
* `MeasureTheory.exists_isOptionalProjection`: existence for processes with integrable values at the
  stopping times.
* `MeasureTheory.exists_isOptionalProjection_of_norm_le`: existence for bounded processes, with the
  same bound.
* `MeasureTheory.StronglyAdapted.isPredictableProjection_const`,
  `MeasureTheory.StronglyAdapted.isPredictableProjection_indicator`,
  `MeasureTheory.StronglyAdapted.isPredictableProjection_indicator_prod`: the predictable projection
  of a process constant in time, of its product by the indicator of a set of times, and of the
  indicator of a rectangle `S × G`.
* `MeasureTheory.exists_isPredictableProjection`: existence for processes with integrable values at
  the predictable times.
* `MeasureTheory.exists_isPredictableProjection_of_norm_le`: existence for bounded processes, with
  the same bound.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 14.2 and 14.4.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Theorems 5.1 and 5.2.
* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, Chapter VI, Theorem 43.

## Provenance

The construction follows brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: files
`BrownianMotion/GeneralTheory/OptionalProjection.lean` and
`BrownianMotion/GeneralTheory/PredictableProjection.lean` by Rémy Degenne, declarations
`isOptionalProjection_indicator_Icc_prod`, `exists_isOptionalProjection`,
`isPredictableProjection_indicator_Icc_prod` and `exists_isPredictableProjection`, which treat
rectangles and bounded real processes.
-/

public section

open Function ProbabilityTheory Set

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The indicator of a rectangle `S × G`, as a process, is the indicator of `S` times the process
equal to the indicator of `G` at all times. -/
private theorem indicator_const_indicator_eq_curry (S : Set ι) (G : Set Ω) :
    (S.indicator fun _ ↦ G.indicator fun _ ↦ (1 : ℝ)) =
      curry ((S ×ˢ G).indicator fun _ ↦ (1 : ℝ)) := by
  ext t ω
  by_cases ht : t ∈ S <;> by_cases hω : ω ∈ G <;> simp [ht, hω]

section Const

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {𝓕 : Filtration ι mΩ} {M : ι → Ω → E} {ξ : Ω → E}

/-- **The optional projection of a process constant in time.** Let `ξ` be an integrable variable and
`M` an optional process with almost surely right-continuous paths, such that `M_t = E[ξ | 𝓕_t]`
almost surely for every `t`. Then `M` is an optional projection of the process equal to `ξ` at all
times. -/
theorem IsStronglyOptional.isOptionalProjection_const [Nonempty ι] (hM : IsStronglyOptional 𝓕 M)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (hξ : Integrable ξ P)
    (hMξ : ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t]) : IsOptionalProjection 𝓕 P (fun _ ↦ ξ) M := by
  borelize ι
  have hstop (τ : Ω → WithTop ι) : stoppedValue (fun _ : ι ↦ ξ) τ = ξ := rfl
  refine ⟨isStronglyOptional_iff.1 hM, fun τ (hτ : IsStoppingTime 𝓕 τ) ↦ ?_⟩
  have hfin : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} :=
    hτ.measurable (measurableSet_singleton ⊤).compl
  have hfin' : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
  rw [hstop]
  exact ((ae_eq_restrict_iff_indicator_ae_eq hfin').1 <|
    hM.isStronglyProgressive.stoppedValue_ae_eq_restrict_ne_top_of_ae_eq_condExp hcont hMξ hτ).trans
    (condExp_indicator hξ hfin).symm

/-- **The optional projection of a process constant on a set of times and zero elsewhere.** Let `ξ`
be an integrable variable and `M` an optional process with almost surely right-continuous paths,
such that `M_t = E[ξ | 𝓕_t]` almost surely for every `t`. For every Borel set `S` of times, `1_S M`
is an optional projection of `1_S ξ`. -/
theorem IsStronglyOptional.isOptionalProjection_indicator [Nonempty ι] [MeasurableSpace ι]
    [BorelSpace ι] (hM : IsStronglyOptional 𝓕 M) (hcont : ∀ᵐ ω ∂P, IsRightContinuous (M · ω))
    (hξ : Integrable ξ P) (hMξ : ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t]) {S : Set ι} (hS : MeasurableSet S) :
    IsOptionalProjection 𝓕 P (S.indicator fun _ ↦ ξ) (S.indicator M) :=
  (hM.isOptionalProjection_const hcont hξ hMξ).indicator
    (ProjectionSetting.isCompatible_optional 𝓕) (𝓕.measurable_fst_optional hS)
    fun τ (hτ : IsStoppingTime 𝓕 τ) ↦ hξ.indicator hτ.measurableSet_eq_top.compl

/-- **The optional projection of the indicator of a rectangle.** Let `G` be an event and `M` an
optional process with almost surely right-continuous paths, such that `M_t = P(G | 𝓕_t)` almost
surely for every `t`. For every Borel set `S` of times, `1_S M` is an optional projection of the
indicator of `S × G`. -/
theorem IsStronglyOptional.isOptionalProjection_indicator_prod [Nonempty ι] [MeasurableSpace ι]
    [BorelSpace ι] {M : ι → Ω → ℝ} (hM : IsStronglyOptional 𝓕 M)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) {G : Set Ω} (hG : MeasurableSet G)
    (hMG : ∀ t, M t =ᵐ[P] P[G.indicator fun _ ↦ (1 : ℝ) | 𝓕 t]) {S : Set ι}
    (hS : MeasurableSet S) :
    IsOptionalProjection 𝓕 P (curry ((S ×ˢ G).indicator fun _ ↦ (1 : ℝ))) (S.indicator M) :=
  indicator_const_indicator_eq_curry S G ▸
    hM.isOptionalProjection_indicator hcont ((integrable_const 1).indicator hG) hMG hS

end Const

section ConstPredictable

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} {M : ι → Ω → E} {ξ : Ω → E}

/-- **The predictable projection of a process constant in time.** Let `ξ` be an integrable variable
and `M` an adapted càdlàg process such that `M_t = E[ξ | 𝓕_t]` almost surely for every `t`. Then the
left-limit process of `M` is a predictable projection of the process equal to `ξ` at all times. -/
theorem StronglyAdapted.isPredictableProjection_const (hM : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, IsCadlag (M · ω)) (hξ : Integrable ξ P) (hMξ : ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t]) :
    IsPredictableProjection 𝓕 P (fun _ ↦ ξ) (leftLimProcess M) := by
  borelize ι
  -- `M` is an optional projection of the constant process, so both have the same predictable
  -- projections
  have hopt : IsOptionalProjection 𝓕 P (fun _ ↦ ξ) M :=
    (hM.isStronglyOptional_of_isCadlag hc).isOptionalProjection_const
      (.of_forall fun ω ↦ (hc ω).isRightContinuous) hξ hMξ
  have hMm : Martingale M 𝓕 P := (martingale_condExp ξ 𝓕 P).congr hM fun t ↦ (hMξ t).symm
  exact hopt.isPredictableProjection_iff.1 <| hMm.isPredictableProjection_leftLimProcess hc
    fun τ hτ ↦ integrable_condExp.congr (hopt.indicator_stoppedValue_ae_eq τ hτ.isStoppingTime).symm

variable [MeasurableSpace ι] [BorelSpace ι]

/-- **The predictable projection of a process constant on a set of times and zero elsewhere.** Let
`ξ` be an integrable variable and `M` an adapted càdlàg process such that `M_t = E[ξ | 𝓕_t]` almost
surely for every `t`. For every Borel set `S` of times, `1_S M₋` is a predictable projection of
`1_S ξ`. -/
theorem StronglyAdapted.isPredictableProjection_indicator (hM : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, IsCadlag (M · ω)) (hξ : Integrable ξ P) (hMξ : ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t])
    {S : Set ι} (hS : MeasurableSet S) :
    IsPredictableProjection 𝓕 P (S.indicator fun _ ↦ ξ) (S.indicator (leftLimProcess M)) :=
  (hM.isPredictableProjection_const hc hξ hMξ).indicator
    (ProjectionSetting.isCompatible_predictable 𝓕) (𝓕.measurable_fst_predictable hS)
    fun _ hτ ↦ hξ.indicator (IsPredictableTime.isStoppingTime hτ).measurableSet_eq_top.compl

/-- **The predictable projection of the indicator of a rectangle.** Let `G` be an event and `M` an
adapted càdlàg process such that `M_t = P(G | 𝓕_t)` almost surely for every `t`. For every Borel set
`S` of times, `1_S M₋` is a predictable projection of the indicator of `S × G`. -/
theorem StronglyAdapted.isPredictableProjection_indicator_prod {M : ι → Ω → ℝ}
    (hM : StronglyAdapted 𝓕 M) (hc : ∀ ω, IsCadlag (M · ω)) {G : Set Ω} (hG : MeasurableSet G)
    (hMG : ∀ t, M t =ᵐ[P] P[G.indicator fun _ ↦ (1 : ℝ) | 𝓕 t]) {S : Set ι}
    (hS : MeasurableSet S) :
    IsPredictableProjection 𝓕 P (curry ((S ×ˢ G).indicator fun _ ↦ (1 : ℝ)))
      (S.indicator (leftLimProcess M)) :=
  indicator_const_indicator_eq_curry S G ▸
    hM.isPredictableProjection_indicator hc ((integrable_const 1).indicator hG) hMG hS

end ConstPredictable

section Existence

variable [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P]

variable [MeasurableSpace ι] [BorelSpace ι] {X : ι → Ω → E}

/-- **Existence of the optional projection.** For a finite measure and a filtration satisfying the
usual conditions, every jointly strongly measurable process `X` with values in a Banach space, for
which `X_τ 1_{τ < ∞}` is integrable for every stopping time `τ`, has an optional projection. -/
theorem exists_isOptionalProjection (hX : StronglyMeasurable (uncurry X))
    (hXi : ∀ τ, IsStoppingTime 𝓕 τ → Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    ∃ Y, IsOptionalProjection 𝓕 P X Y := by
  refine (ProjectionSetting.isCompatible_optional 𝓕).exists_isProjection_of_integrable
    (fun τ hτ ↦ IsStoppingTime.measurable' hτ) (fun a b G _ hG ↦ ?_) hX hXi
  -- the projection of the indicator of `[a, b] × G` is `1_{[a, b]} M`, where `M` is the càdlàg
  -- version of the martingale `E[1_G | 𝓕_t]`
  obtain ⟨M, hM, hMc, hMG⟩ :=
    (martingale_condExp (G.indicator fun _ ↦ (1 : ℝ)) 𝓕 P).exists_isCadlag_modification
  have hMo : IsStronglyOptional 𝓕 M := isStronglyOptional_iff.2
    (𝓕.measurable_optional hM.stronglyAdapted.adapted hMc).stronglyMeasurable
  exact ⟨_, hMo.isOptionalProjection_indicator_prod
    (ae_of_all P fun ω ↦ (hMc ω).isRightContinuous) hG hMG measurableSet_Icc⟩

/-- **Existence of the optional projection of a bounded process.** For a finite measure and a
filtration satisfying the usual conditions, every jointly strongly measurable process with values in
a Banach space bounded by a constant has an optional projection which is bounded by the same
constant. -/
theorem exists_isOptionalProjection_of_norm_le (hX : StronglyMeasurable (uncurry X)) {C : ℝ}
    (hC : ∀ t ω, ‖X t ω‖ ≤ C) : ∃ Y, IsOptionalProjection 𝓕 P X Y ∧ ∀ t ω, ‖Y t ω‖ ≤ C := by
  obtain ⟨Y, hY⟩ := exists_isOptionalProjection (𝓕 := 𝓕) (P := P) hX fun τ hτ ↦
    integrable_indicator_stoppedValue_of_norm_le hX hC hτ.measurable'
  exact hY.exists_norm_le hC

end Existence

section ExistencePredictable

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [MeasurableSpace ι] [BorelSpace ι] {X : ι → Ω → E}

/-- **Existence of the predictable projection.** For a finite measure and a filtration satisfying
the usual conditions, every jointly strongly measurable process `X` with values in a Banach space,
for which `X_τ 1_{τ < ∞}` is integrable for every predictable time `τ`, has a predictable
projection. -/
theorem exists_isPredictableProjection (hX : StronglyMeasurable (uncurry X))
    (hXi : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    ∃ Y, IsPredictableProjection 𝓕 P X Y := by
  refine (ProjectionSetting.isCompatible_predictable 𝓕).exists_isProjection_of_integrable
    (fun τ hτ ↦ (IsPredictableTime.isStoppingTime hτ).measurable') (fun a b G _ hG ↦ ?_) hX hXi
  -- the projection of the indicator of `[a, b] × G` is `1_{[a, b]} M₋`, where `M` is the càdlàg
  -- version of the martingale `E[1_G | 𝓕_t]`
  obtain ⟨M, hM, hMc, hMG⟩ :=
    (martingale_condExp (G.indicator fun _ ↦ (1 : ℝ)) 𝓕 P).exists_isCadlag_modification
  exact ⟨_, hM.stronglyAdapted.isPredictableProjection_indicator_prod hMc hG hMG measurableSet_Icc⟩

/-- **Existence of the predictable projection of a bounded process.** For a finite measure and a
filtration satisfying the usual conditions, every jointly strongly measurable process with values in
a Banach space bounded by a constant has a predictable projection which is bounded by the same
constant. -/
theorem exists_isPredictableProjection_of_norm_le (hX : StronglyMeasurable (uncurry X)) {C : ℝ}
    (hC : ∀ t ω, ‖X t ω‖ ≤ C) : ∃ Y, IsPredictableProjection 𝓕 P X Y ∧ ∀ t ω, ‖Y t ω‖ ≤ C := by
  obtain ⟨Y, hY⟩ := exists_isPredictableProjection (𝓕 := 𝓕) (P := P) hX fun τ hτ ↦
    integrable_indicator_stoppedValue_of_norm_le hX hC hτ.isStoppingTime.measurable'
  exact hY.exists_norm_le hC

end ExistencePredictable

end MeasureTheory
