/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.Process.Optional
public import TauCeti.Probability.Process.Projection.Optional
public import TauCeti.Probability.Process.Projection.Predictable
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.PredictableTime
import TauCeti.Probability.Martingale.RightContinuousFiltration
import TauCeti.Probability.Martingale.RightLimit
import TauCeti.Probability.Process.Foretellable.Predictable
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Existence of the optional and predictable projections

Let `𝓕` be a filtration satisfying the usual conditions for a finite measure `P`. This file proves
that a jointly strongly measurable process `X` with values in a Banach space has an optional
projection as soon as the variables `X_τ 1_{τ < ∞}` are integrable for all stopping times `τ`, and a
predictable projection as soon as they are integrable for all predictable times `τ`. In particular
every bounded jointly strongly measurable process has both, and they can be chosen with the same
bound. For real processes, or more generally with values in a separable space, joint strong
measurability is the same as joint measurability.

The projections are explicit for processes which do not depend on time. Let `ξ` be an integrable
variable and `M` a càdlàg adapted process such that `M_t = E[ξ | 𝓕_t]` for every `t`. Then `M` is an
optional projection of the process equal to `ξ` at all times: this is the optional sampling theorem
for the martingale `M` closed by `ξ`, at stopping times which may be infinite. The left-limit
process `M₋` is a predictable projection of the same process: a martingale does not jump in
conditional mean at a predictable time, which is foretellable for the right-continuous filtration
`𝓕₊`. Multiplying by the indicator of a
Borel set `S` of times, `1_S M` and `1_S M₋` are the projections of `1_S ξ`. When `ξ` is the
indicator of an event, these are the projections of the indicator of a rectangle, and the general
case follows by a monotone class argument.

For a càdlàg martingale `M`, this also gives the predictable projection of `M` itself: it is `M₋`
on every interval `[⊥, t]`, and on all times if `M` is integrable at the predictable times.

For the optional projection, time is any nonempty second-countable linear order with the order
topology; for the predictable projection it is moreover conditionally complete, with a least
element. These formulas hold for every filtration: the usual conditions are only used to choose `M`
with càdlàg paths.

## Main results

* `MeasureTheory.IsStronglyOptional.isOptionalProjection_const`,
  `MeasureTheory.StronglyAdapted.isPredictableProjection_const`: the projections of a process
  constant in time.
* `MeasureTheory.IsStronglyOptional.isOptionalProjection_indicator`,
  `MeasureTheory.StronglyAdapted.isPredictableProjection_indicator`: the projections of a process
  constant in time, multiplied by the indicator of a set of times.
* `MeasureTheory.IsStronglyOptional.isOptionalProjection_indicator_prod`,
  `MeasureTheory.StronglyAdapted.isPredictableProjection_indicator_prod`: the projections of the
  indicator of a rectangle `S × G`.
* `MeasureTheory.Martingale.isPredictableProjection_indicator_Iic`,
  `MeasureTheory.Martingale.isPredictableProjection_leftLimProcess`: the predictable projection of a
  martingale is its left-limit process.
* `MeasureTheory.exists_isOptionalProjection`, `MeasureTheory.exists_isPredictableProjection`:
  existence for processes with integrable values at the stopping times, respectively predictable
  times.
* `MeasureTheory.exists_isOptionalProjection_of_norm_le`,
  `MeasureTheory.exists_isPredictableProjection_of_norm_le`: existence for bounded processes, with
  the same bound.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 14.2, 14.4 and 14.5.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Theorems 5.1 and 5.2.
* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, Chapter VI, Theorem 43.

## Provenance

The constructions follow brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/OptionalProjection.lean` by Rémy Degenne, declarations
`isOptionalProjection_indicator_Icc_prod` and `exists_isOptionalProjection`, and file
`BrownianMotion/GeneralTheory/PredictableProjection.lean` by Rémy Degenne, declarations
`isPredictableProjection_indicator_Icc_prod`, `exists_isPredictableProjection` and
`Martingale.isPredictableProjection_indicator_Iic`. Those files treat rectangles and bounded real
processes for existence.
-/

public section

open Function ProbabilityTheory Set

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The indicator of the rectangle `S × G`, as a process, is the indicator of `G` restricted to the
times of `S`. -/
private theorem curry_indicator_prod_one (S : Set ι) (G : Set Ω) (t : ι) (ω : Ω) :
    curry ((S ×ˢ G).indicator fun _ ↦ (1 : ℝ)) t ω =
      S.indicator (fun _ ↦ G.indicator fun _ ↦ (1 : ℝ)) t ω := by
  rw [indicator_apply_apply]
  refine (indicator_prod_one (M₀ := ℝ) (s := S) (t := G) (i := t) (j := ω)).trans ?_
  simpa only [Pi.one_def, one_mul] using
    (indicator_mul_const S (fun _ ↦ (1 : ℝ)) (G.indicator (fun _ ↦ 1) ω) t).symm

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The value at a random time `τ`, where finite, of a process restricted to the times up to `t` is
the value at `τ` of the process on `{τ ≤ t}`, and zero elsewhere. -/
private theorem indicator_stoppedValue_indicator_Iic [Preorder ι] [Nonempty ι] (N : ι → Ω → E)
    (τ : Ω → WithTop ι) (t : ι) :
    {ω | τ ω ≠ ⊤}.indicator (stoppedValue ((Iic t).indicator N) τ) =
      {ω | τ ω ≤ t}.indicator (stoppedValue N τ) := by
  ext ω
  cases hω : τ ω with
  | top => simp [hω]
  | coe s => by_cases hs : s ≤ t <;> simp [stoppedValue, hω, hs]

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
  (hM.isOptionalProjection_indicator hcont ((integrable_const 1).indicator hG) hMG
    hS).congr_left (ae_of_all _ fun ω t ↦ (curry_indicator_prod_one S G t ω).symm)

end Const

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

section Predictable

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} {M : ι → Ω → E} {ξ : Ω → E}

/-- **The predictable projection of a martingale up to a time.** Let `M` be a martingale with càdlàg
paths, for a finite measure, and `t` a time. The left-limit process `M₋`, restricted to the times up
to `t`, is a predictable projection of `M` restricted to the times up to `t`:
`ᵖ(M 1_{[⊥, t]}) = M₋ 1_{[⊥, t]}`. If time has a largest element, taking `t` equal to it gives
`ᵖM = M₋`. -/
theorem Martingale.isPredictableProjection_indicator_Iic (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, IsCadlag (M · ω)) (t : ι) :
    IsPredictableProjection 𝓕 P ((Iic t).indicator M) ((Iic t).indicator (leftLimProcess M)) := by
  borelize ι
  have hleft := hM.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag hc
  refine ⟨?_, fun τ (hτ : IsPredictableTime 𝓕 τ) ↦ ?_⟩
  · have hpred : StronglyMeasurable[𝓕.predictable]
        ((Prod.fst ⁻¹' Iic t).indicator (uncurry (leftLimProcess M))) :=
      hleft.indicator (𝓕.measurable_fst_predictable (measurableSet_Iic (a := t)))
    convert hpred using 1
    ext ⟨s, ω⟩
    by_cases hs : s ≤ t <;> simp [hs]
  rw [indicator_stoppedValue_indicator_Iic, indicator_stoppedValue_indicator_Iic,
    ProjectionSetting.predictable_past hτ]
  -- `M` is a martingale, and `τ` a foretellable time, for the right-continuous filtration `𝓕₊`
  have hcont (ω : Ω) : IsRightContinuous (M · ω) := (hc ω).isRightContinuous
  have hM' : Martingale M 𝓕.rightCont P := hM.rightCont fun s ↦ ae_of_all _ fun ω ↦ hcont ω s
  have hτ' : IsPredictableTime 𝓕.rightCont τ := isPredictableTime_iff.2
    (Filtration.predictable_mono 𝓕.le_rightCont _ hτ.measurableSet_predictable_le)
  have hval := hM'.condExp_indicator_stoppedValue_ae_eq_leftLimProcess
    (hM'.stronglyAdapted.isStronglyProgressive_of_isRightContinuous hcont) (ae_of_all _ hc)
    hτ'.isForetellable t
  -- the left value is known strictly before `τ` for `𝓕` itself, so we can condition on `𝓕_{τ−}`
  have hmeas : StronglyMeasurable[𝓕.leftMeasurableSpace τ]
      ({ω | τ ω ≤ t}.indicator (stoppedValue (leftLimProcess M) τ)) := by
    have hsub : {ω | τ ω ≤ t} ⊆ {ω | τ ω ≠ ⊤} := fun ω hω ↦
      (lt_of_le_of_lt hω (WithTop.coe_lt_top t)).ne
    rw [← inter_eq_left.2 hsub, ← indicator_indicator]
    exact (hleft.stronglyMeasurable_indicator_stoppedValue_left τ).indicator
      (𝓕.measurable_leftMeasurableSpace τ measurableSet_Iic)
  have htower := condExp_condExp_of_le (μ := P)
    (f := {ω | τ ω ≤ t}.indicator (stoppedValue M τ))
    (Filtration.leftMeasurableSpace_mono 𝓕.le_rightCont τ)
    hτ'.isStoppingTime.leftMeasurableSpace_le_ambient
  exact (htower.symm.trans <| (condExp_congr_ae hval).trans <|
    (condExp_of_stronglyMeasurable hτ.isStoppingTime.leftMeasurableSpace_le_ambient hmeas
      (integrable_condExp.congr hval)).eventuallyEq).symm

/-- **The predictable projection of a martingale is its left-limit process.** Let `M` be a
martingale with càdlàg paths, for a finite measure, such that `M_τ 1_{τ < ∞}` is integrable for
every predictable time `τ`. Then `M₋` is a predictable projection
of `M`. Without this integrability, see
`MeasureTheory.Martingale.isPredictableProjection_indicator_Iic`. -/
theorem Martingale.isPredictableProjection_leftLimProcess (hM : Martingale M 𝓕 P)
    (hc : ∀ ω, IsCadlag (M · ω))
    (hMi : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue M τ)) P) :
    IsPredictableProjection 𝓕 P M (leftLimProcess M) := by
  borelize ι
  refine ⟨hM.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag hc,
    fun τ (hτ : IsPredictableTime 𝓕 τ) ↦ ?_⟩
  set J := {ω | τ ω ≠ ⊤}.indicator (stoppedValue M τ) with hJ
  have hJi : Integrable J P := hMi τ hτ
  -- it suffices to compare the two sides on `{τ ≤ t}`, for every time `t`
  have hle (t : ι) : ∀ᵐ ω ∂P, τ ω ≤ t →
      stoppedValue (leftLimProcess M) τ ω = P[J | 𝓕.leftMeasurableSpace τ] ω := by
    have hJt : {ω | τ ω ≤ t}.indicator J = {ω | τ ω ≤ t}.indicator (stoppedValue M τ) := by
      have hsub : {ω | τ ω ≤ t} ⊆ {ω | τ ω ≠ ⊤} := fun ω hω ↦
        (lt_of_le_of_lt hω (WithTop.coe_lt_top t)).ne
      rw [hJ, indicator_indicator, inter_eq_left.2 hsub]
    have hA : MeasurableSet[𝓕.leftMeasurableSpace τ] {ω | τ ω ≤ t} :=
      𝓕.measurable_leftMeasurableSpace τ measurableSet_Iic
    have h := condExp_indicator hJi hA
    rw [hJt] at h
    have hIic := (hM.isPredictableProjection_indicator_Iic hc t).indicator_stoppedValue_ae_eq τ hτ
    rw [indicator_stoppedValue_indicator_Iic, indicator_stoppedValue_indicator_Iic,
      ProjectionSetting.predictable_past hτ] at hIic
    filter_upwards [h, hIic] with ω h₁ h₂ hω
    rw [← h₂, indicator_of_mem (s := {ω | τ ω ≤ t}) hω,
      indicator_of_mem (s := {ω | τ ω ≤ t}) hω] at h₁
    exact h₁
  -- both sides vanish on `{τ = ∞}`
  have hτfin : MeasurableSet[𝓕.leftMeasurableSpace τ] {ω | τ ω ≠ ⊤} :=
    (𝓕.measurableSet_leftMeasurableSpace_eq_top τ).compl
  have hfin := condExp_indicator hJi hτfin
  rw [hJ, indicator_indicator, inter_self, ← hJ] at hfin
  filter_upwards [ae_imp_of_forall_ae_le_imp hle, hfin] with ω h₁ h₂
  rw [h₂]
  by_cases hω : τ ω = ⊤
  · simp [hω]
  · rw [indicator_of_mem (s := {ω | τ ω ≠ ⊤}) hω, indicator_of_mem (s := {ω | τ ω ≠ ⊤}) hω]
    exact h₁ (lt_top_iff_ne_top.2 hω)

/-- **The predictable projection of a process constant in time.** Let `ξ` be an integrable variable
and `M` an adapted process with càdlàg paths such that `M_t = E[ξ | 𝓕_t]` almost surely for every
`t`, for a finite measure. Then `M₋` is a predictable projection of the process equal to `ξ` at all
times. -/
theorem StronglyAdapted.isPredictableProjection_const (hM : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, IsCadlag (M · ω)) (hξ : Integrable ξ P) (hMξ : ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t]) :
    IsPredictableProjection 𝓕 P (fun _ ↦ ξ) (leftLimProcess M) := by
  borelize ι
  have hmart : Martingale M 𝓕 P := (martingale_condExp ξ 𝓕 P).congr hM fun t ↦ (hMξ t).symm
  have hopt := (hM.isStronglyOptional_of_isCadlag hc).isOptionalProjection_const
    (ae_of_all P fun ω ↦ (hc ω).isRightContinuous) hξ hMξ
  exact (hmart.isPredictableProjection_leftLimProcess hc fun τ hτ ↦ integrable_condExp.congr
    (hopt.indicator_stoppedValue_ae_eq τ hτ.isStoppingTime).symm).of_isOptionalProjection hopt

/-- **The predictable projection of a process constant on a set of times and zero elsewhere.** Let
`ξ` be an integrable variable and `M` an adapted process with càdlàg paths such that
`M_t = E[ξ | 𝓕_t]` almost surely for every `t`, for a finite measure. For every Borel set `S` of
times, `1_S M₋` is a predictable projection of `1_S ξ`. -/
theorem StronglyAdapted.isPredictableProjection_indicator [MeasurableSpace ι] [BorelSpace ι]
    (hM : StronglyAdapted 𝓕 M) (hc : ∀ ω, IsCadlag (M · ω)) (hξ : Integrable ξ P)
    (hMξ : ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t]) {S : Set ι} (hS : MeasurableSet S) :
    IsPredictableProjection 𝓕 P (S.indicator fun _ ↦ ξ) (S.indicator (leftLimProcess M)) :=
  (hM.isPredictableProjection_const hc hξ hMξ).indicator
    (ProjectionSetting.isCompatible_predictable 𝓕) (𝓕.measurable_fst_predictable hS)
    fun τ (hτ : IsPredictableTime 𝓕 τ) ↦ hξ.indicator hτ.isStoppingTime.measurableSet_eq_top.compl

/-- **The predictable projection of the indicator of a rectangle.** Let `G` be an event and `M` an
adapted process with càdlàg paths such that `M_t = P(G | 𝓕_t)` almost surely for every `t`, for a
finite measure. For every Borel set `S` of times, `1_S M₋` is a predictable projection of the
indicator of `S × G`. -/
theorem StronglyAdapted.isPredictableProjection_indicator_prod [MeasurableSpace ι] [BorelSpace ι]
    {M : ι → Ω → ℝ} (hM : StronglyAdapted 𝓕 M) (hc : ∀ ω, IsCadlag (M · ω)) {G : Set Ω}
    (hG : MeasurableSet G) (hMG : ∀ t, M t =ᵐ[P] P[G.indicator fun _ ↦ (1 : ℝ) | 𝓕 t])
    {S : Set ι} (hS : MeasurableSet S) :
    IsPredictableProjection 𝓕 P (curry ((S ×ˢ G).indicator fun _ ↦ (1 : ℝ)))
      (S.indicator (leftLimProcess M)) :=
  (hM.isPredictableProjection_indicator hc ((integrable_const 1).indicator hG) hMG
    hS).congr_left (ae_of_all _ fun ω t ↦ (curry_indicator_prod_one S G t ω).symm)

variable [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {X : ι → Ω → E}

/-- **Existence of the predictable projection.** For a finite measure and a filtration satisfying
the usual conditions, every jointly strongly measurable process `X` with values in a Banach space,
for which `X_τ 1_{τ < ∞}` is integrable for every predictable time `τ`, has a predictable
projection. -/
theorem exists_isPredictableProjection (hX : StronglyMeasurable (uncurry X))
    (hXi : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    ∃ Y, IsPredictableProjection 𝓕 P X Y := by
  refine (ProjectionSetting.isCompatible_predictable 𝓕).exists_isProjection_of_integrable
    (fun τ (hτ : IsPredictableTime 𝓕 τ) ↦ hτ.isStoppingTime.measurable') (fun a b G _ hG ↦ ?_)
    hX hXi
  -- the projection of the indicator of `[a, b] × G` is `1_{[a, b]} M₋`, where `M` is the càdlàg
  -- version of the martingale `E[1_G | 𝓕_t]`
  obtain ⟨M, hM, hMc, hMG⟩ :=
    (martingale_condExp (G.indicator fun _ ↦ (1 : ℝ)) 𝓕 P).exists_isCadlag_modification
  exact ⟨_, hM.stronglyAdapted.isPredictableProjection_indicator_prod hMc hG hMG
    measurableSet_Icc⟩

/-- **Existence of the predictable projection of a bounded process.** For a finite measure and a
filtration satisfying the usual conditions, every jointly strongly measurable process with values in
a Banach space bounded by a constant has a predictable projection which is bounded by the same
constant. -/
theorem exists_isPredictableProjection_of_norm_le (hX : StronglyMeasurable (uncurry X)) {C : ℝ}
    (hC : ∀ t ω, ‖X t ω‖ ≤ C) : ∃ Y, IsPredictableProjection 𝓕 P X Y ∧ ∀ t ω, ‖Y t ω‖ ≤ C := by
  obtain ⟨Y, hY⟩ := exists_isPredictableProjection (𝓕 := 𝓕) (P := P) hX
    fun τ (hτ : IsPredictableTime 𝓕 τ) ↦
      integrable_indicator_stoppedValue_of_norm_le hX hC hτ.isStoppingTime.measurable'
  exact hY.exists_norm_le hC

end Predictable

end MeasureTheory
