/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Optional
public import TauCeti.Probability.Process.Projection.Optional
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.Quasimartingale
import TauCeti.Probability.Martingale.RightLimit
import TauCeti.Probability.Process.Alternation
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SectionTheorem.Optional
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Topology.Order.LeftRight

/-!
# Existence of the optional projection

Let `𝓕` be a filtration satisfying the usual conditions for a finite measure `P`. This file proves
that a jointly measurable process `X` with values in a Banach space has an optional projection as
soon as the variables `X_τ 1_{τ < ∞}` are integrable, for all stopping times `τ`. In particular
every bounded measurable process has one, and it can be chosen with the same bound.

The projection is explicit for processes which do not depend on time. If `ξ` is an integrable
variable and `M` is an optional process with right-continuous paths such that `M_t = E[ξ | 𝓕_t]` for
every `t`, then `M` is an optional projection of the process equal to `ξ` at all times: this is the
optional sampling theorem for the martingale `M` closed by `ξ`, at stopping times which may be
infinite. Multiplying by the indicator of a Borel set `S` of times, `1_S M` is an optional
projection of `1_S ξ`. When `ξ` is the indicator of an event, this gives the projection of the
indicator of a rectangle, and the general case follows by a monotone class argument.

The usual conditions are only used to choose `M` with càdlàg paths.

## Main results

* `MeasureTheory.IsStronglyOptional.isOptionalProjection_const`: the optional projection of a
  process constant in time.
* `MeasureTheory.IsStronglyOptional.isOptionalProjection_indicator`: the optional projection of a
  process constant in time, multiplied by the indicator of a set of times.
* `MeasureTheory.IsStronglyOptional.isOptionalProjection_indicator_prod`: the optional projection of
  the indicator of a rectangle `S × G`.
* `MeasureTheory.IsOptionalProjection.ae_forall_norm_le`: a bound for the values of `X` at the
  stopping times is a bound for the paths of an optional projection of `X`, almost surely.
* `MeasureTheory.exists_isOptionalProjection`: existence for processes with integrable values at the
  stopping times.
* `MeasureTheory.exists_isOptionalProjection_of_norm_le`: existence for bounded processes, with the
  same bound.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 14.4.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Theorem 5.1.
* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, Chapter VI, Theorem 43.

## Provenance

The construction follows brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/OptionalProjection.lean` by Rémy Degenne, declarations
`isOptionalProjection_indicator_Icc_prod` and `exists_isOptionalProjection`, which treat rectangles
and bounded real processes.
-/

public section

open Filter Function ProbabilityTheory Set
open scoped Topology

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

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
  filter_upwards [hM.isStronglyProgressive.stoppedValue_ae_eq_condExp_of_ae_eq_condExp hcont hMξ hτ,
    condExp_indicator hξ hfin] with ω h₁ h₂
  rw [hstop, h₂]
  by_cases hω : τ ω = ⊤
  · simp [hω]
  · simpa [hω] using h₁ hω

/-- **The optional projection of a process constant on a set of times and zero elsewhere.** Let `ξ`
be an integrable variable and `M` an optional process with almost surely right-continuous paths,
such that `M_t = E[ξ | 𝓕_t]` almost surely for every `t`. For every Borel set `S` of times, `1_S M`
is an optional projection of `1_S ξ`. -/
theorem IsStronglyOptional.isOptionalProjection_indicator [OrderBot ι] [MeasurableSpace ι]
    [BorelSpace ι] (hM : IsStronglyOptional 𝓕 M) (hcont : ∀ᵐ ω ∂P, IsRightContinuous (M · ω))
    (hξ : Integrable ξ P) (hMξ : ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t]) {S : Set ι} (hS : MeasurableSet S) :
    IsOptionalProjection 𝓕 P (S.indicator fun _ ↦ ξ) (S.indicator M) := by
  have hS' : MeasurableSet[𝓕.optional] (Prod.fst ⁻¹' S : Set (ι × Ω)) :=
    𝓕.predictable_le_optional _ (𝓕.measurable_fst_predictable hS)
  have hZ : StronglyMeasurable[𝓕.optional] (uncurry (S.indicator (1 : ι → Ω → ℝ))) := by
    convert (stronglyMeasurable_const (b := (1 : ℝ))).indicator hS' using 1
    ext ⟨t, ω⟩
    by_cases ht : t ∈ S <;> simp [ht]
  have hZM (N : ι → Ω → E) : S.indicator (1 : ι → Ω → ℝ) • N = S.indicator N := by
    ext t ω
    by_cases ht : t ∈ S <;> simp [ht]
  have h := (hM.isOptionalProjection_const hcont hξ hMξ).smul_left_of_norm_le
    (ProjectionSetting.isCompatible_optional 𝓕) hZ (C := 1) (fun t ω ↦ ?_)
    fun τ (hτ : IsStoppingTime 𝓕 τ) ↦ ?_
  · rwa [hZM, hZM] at h
  · by_cases ht : t ∈ S <;> simp [ht]
  · exact hξ.indicator (hτ.measurable' (measurableSet_singleton ⊤).compl)

/-- **The optional projection of the indicator of a rectangle.** Let `G` be an event and `M` an
optional process with almost surely right-continuous paths, such that `M_t = P(G | 𝓕_t)` almost
surely for every `t`. For every Borel set `S` of times, `1_S M` is an optional projection of the
indicator of `S × G`. -/
theorem IsStronglyOptional.isOptionalProjection_indicator_prod [OrderBot ι] [MeasurableSpace ι]
    [BorelSpace ι] {M : ι → Ω → ℝ} (hM : IsStronglyOptional 𝓕 M)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) {G : Set Ω} (hG : MeasurableSet G)
    (hMG : ∀ t, M t =ᵐ[P] P[G.indicator fun _ ↦ (1 : ℝ) | 𝓕 t]) {S : Set ι}
    (hS : MeasurableSet S) :
    IsOptionalProjection 𝓕 P (curry ((S ×ˢ G).indicator fun _ ↦ (1 : ℝ))) (S.indicator M) := by
  refine (hM.isOptionalProjection_indicator hcont ((integrable_const 1).indicator hG) hMG
    hS).congr_left (ae_of_all _ fun ω t ↦ ?_)
  by_cases ht : t ∈ S <;> by_cases hω : ω ∈ G <;> simp [Function.curry, ht, hω]

end Const

section NormBound

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} {X Y : ι → Ω → E}

omit [IsFiniteMeasure P] in
/-- If the values of a process `X` at the stopping times are almost surely bounded by `C`, then
almost every path of an optional projection of `X` is bounded by `C`. -/
theorem IsOptionalProjection.ae_forall_norm_le [SFinite P] (h : IsOptionalProjection 𝓕 P X Y)
    {C : ℝ} (hX : ∀ τ, IsStoppingTime 𝓕 τ → ∀ᵐ ω ∂P, τ ω ≠ ⊤ → ‖stoppedValue X τ ω‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, ‖Y t ω‖ ≤ C := by
  -- a negative bound at the time `⊥` is only possible for the zero measure
  rcases lt_or_ge C 0 with hC | hC
  · filter_upwards [hX _ (isStoppingTime_const 𝓕 ⊥)] with ω hω
    exact absurd ((norm_nonneg _).trans (hω WithTop.coe_ne_top)) hC.not_ge
  let A : Set (ι × Ω) := {p | C < ‖uncurry Y p‖}
  have hA : MeasurableSet[𝓕.optional] A :=
    h.stronglyMeasurable.norm.measurable measurableSet_Ioi
  -- the exceptional set does not meet the graph of any stopping time
  have hnull : P (Prod.snd '' A) = 0 := by
    refine hA.measure_snd_image_eq_zero_of_isStoppingTime fun τ hτ ↦ ?_
    have hbdd : ∀ᵐ ω ∂P, ‖{ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) ω‖ ≤ C := by
      filter_upwards [hX τ hτ] with ω hω
      by_cases hτω : τ ω = ⊤
      · simpa [hτω] using hC
      · simpa [hτω] using hω hτω
    rw [snd_image_stochGraph_inter, measure_eq_zero_iff_ae_notMem]
    filter_upwards [h.indicator_stoppedValue_ae_eq τ hτ,
      ae_bdd_norm_condExp_of_ae_bdd_norm hbdd] with ω h₁ h₂
    rintro ⟨t, ht, htA⟩
    have hYt : {ω | τ ω ≠ ⊤}.indicator (stoppedValue Y τ) ω = Y t ω := by
      simp [stoppedValue, ← ht]
    rw [← h₁, hYt] at h₂
    exact h₂.not_gt htA
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω t
  exact not_lt.1 fun hlt ↦ hω ⟨(t, ω), hlt, rfl⟩

end NormBound

section Existence

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- Under the usual conditions, the martingale closed by a real integrable variable has a version
which is a strongly adapted process with càdlàg paths. -/
private theorem exists_isCadlag_ae_eq_condExp (ξ : Ω → ℝ) :
    ∃ M : ι → Ω → ℝ, StronglyAdapted 𝓕 M ∧ (∀ ω, IsCadlag (M · ω)) ∧
      ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t] := by
  have hN := martingale_condExp ξ 𝓕 P
  obtain ⟨D, hDc, hD, hDi⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  -- almost every path is regular along `D` up to every time of `D`
  have hreg := (ae_ball_iff hDc).2 fun d _ ↦
    hN.submartingale.ae_mem_regularitySet hDc (fun t _ ↦ bot_le (a := t)) d
  have hfam := TauCeti.isRegularityFamily_regularitySet D fun t ↦ P[ξ | 𝓕 t]
  have hgt (t : ι) : 𝓝[>] t = ⊥ ∨ ∃ d ∈ D, t < d := by
    rcases (Ioi t).eq_empty_or_nonempty with h | h
    · exact .inl (by rw [h, nhdsWithin_empty])
    · exact .inr (hD.exists_mem_open isOpen_Ioi h)
  have hright : ∀ᵐ ω ∂P, ∀ t, ∃ y,
      Tendsto (fun s ↦ (P[ξ | 𝓕 s]) ω) (𝓝[D ∩ Ioi t] t) (𝓝 y) := by
    filter_upwards [hreg] with ω hω t
    rcases hgt t with h | ⟨d, hd, htd⟩
    · exact ⟨0, by simp [eq_bot_mono (nhdsWithin_mono t inter_subset_right) h]⟩
    · exact hfam.exists_tendsto_nhdsGT htd (hω d hd)
  have hleft : ∀ᵐ ω ∂P, ∀ t, ∃ y,
      Tendsto (fun s ↦ (P[ξ | 𝓕 s]) ω) (𝓝[D ∩ Iio t] t) (𝓝 y) := by
    filter_upwards [hreg] with ω hω t
    rcases hgt t with h | ⟨d, hd, htd⟩
    · exact hfam.exists_tendsto_nhdsLT le_rfl (hω t (hDi t h))
    · exact hfam.exists_tendsto_nhdsLT htd.le (hω d hd)
  obtain ⟨M, hM, hMc, hMN⟩ := hN.exists_isCadlag_ae_eq hDc hD hDi hright hleft
  exact ⟨M, hM.stronglyAdapted, hMc, hMN⟩

variable [MeasurableSpace ι] [BorelSpace ι] {X : ι → Ω → E}

/-- **Existence of the optional projection.** For a finite measure and a filtration satisfying the
usual conditions, every jointly measurable process `X` with values in a Banach space, for which
`X_τ 1_{τ < ∞}` is integrable for every stopping time `τ`, has an optional projection. -/
theorem exists_isOptionalProjection (hX : StronglyMeasurable (uncurry X))
    (hXi : ∀ τ, IsStoppingTime 𝓕 τ → Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    ∃ Y, IsOptionalProjection 𝓕 P X Y := by
  refine (ProjectionSetting.isCompatible_optional 𝓕).exists_isProjection_of_integrable
    (fun τ hτ ↦ IsStoppingTime.measurable' hτ) (fun a b G _ hG ↦ ?_) hX hXi
  -- the projection of the indicator of `[a, b] × G` is `1_{[a, b]} M`, where `M` is the càdlàg
  -- version of the martingale `E[1_G | 𝓕_t]`
  obtain ⟨M, hM, hMc, hMG⟩ :=
    exists_isCadlag_ae_eq_condExp (P := P) (𝓕 := 𝓕) (G.indicator fun _ ↦ (1 : ℝ))
  exact ⟨_, (hM.isStronglyOptional_of_isCadlag hMc).isOptionalProjection_indicator_prod
    (ae_of_all P fun ω ↦ (hMc ω).isRightContinuous) hG hMG measurableSet_Icc⟩

/-- **Existence of the optional projection of a bounded process.** For a finite measure and a
filtration satisfying the usual conditions, every jointly measurable process with values in a Banach
space bounded by a constant has an optional projection which is bounded by the same constant. -/
theorem exists_isOptionalProjection_of_norm_le (hX : StronglyMeasurable (uncurry X)) {C : ℝ}
    (hC : ∀ t ω, ‖X t ω‖ ≤ C) : ∃ Y, IsOptionalProjection 𝓕 P X Y ∧ ∀ t ω, ‖Y t ω‖ ≤ C := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact ⟨0, ⟨@StronglyMeasurable.of_subsingleton_dom _ _ 𝓕.optional _ _ _,
      fun _ _ ↦ ae_of_all _ isEmptyElim⟩, fun _ ↦ isEmptyElim⟩
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC ⊥ ω₀)
  obtain ⟨Y, hY⟩ := exists_isOptionalProjection (𝓕 := 𝓕) (P := P) hX fun τ hτ ↦
    integrable_indicator_stoppedValue_of_norm_le hX hC hτ.measurable'
  have hA : MeasurableSet[𝓕.optional] {p : ι × Ω | ‖uncurry Y p‖ ≤ C} :=
    hY.stronglyMeasurable.norm.measurable measurableSet_Iic
  -- set `Y` to zero where it exceeds the bound, which happens on an evanescent set
  let Z : ι → Ω → E := curry ({p | ‖uncurry Y p‖ ≤ C}.indicator (uncurry Y))
  have hZ_of_le {t : ι} {ω : Ω} (h : ‖Y t ω‖ ≤ C) : Z t ω = Y t ω :=
    indicator_of_mem (s := {p | ‖uncurry Y p‖ ≤ C}) (a := (t, ω)) h _
  have hZ_of_lt {t : ι} {ω : Ω} (h : ¬‖Y t ω‖ ≤ C) : Z t ω = 0 :=
    indicator_of_notMem (s := {p | ‖uncurry Y p‖ ≤ C}) (a := (t, ω)) h _
  refine ⟨Z, hY.congr_right ?_ ?_, fun t ω ↦ ?_⟩
  · simpa only [Z, uncurry_curry] using hY.stronglyMeasurable.indicator hA
  · filter_upwards [hY.ae_forall_norm_le fun τ _ ↦ ae_of_all _ fun ω _ ↦ hC _ ω] with ω hω t
    exact (hZ_of_le (hω t)).symm
  · by_cases h : ‖Y t ω‖ ≤ C
    · rwa [hZ_of_le h]
    · simpa [hZ_of_lt h] using hC₀

end Existence

end MeasureTheory
