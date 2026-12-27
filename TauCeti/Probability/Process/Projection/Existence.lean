/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Optional
public import TauCeti.Probability.Process.Projection.Optional
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.RightLimit
import TauCeti.Probability.Process.SectionTheorem.Optional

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

The usual conditions are only used to choose `M` with càdlàg paths. Time is any nonempty
second-countable linear order with the order topology. Only the bound for almost every path of a
projection, which uses the optional section theorem, needs a conditionally complete order with a
least element.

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

open Function ProbabilityTheory Set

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
  have hfin' : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSpace_le _ hfin
  rw [hstop]
  exact ((ae_eq_restrict_iff_indicator_ae_eq hfin').1 <| (ae_restrict_iff' hfin').2 <|
    hM.isStronglyProgressive.stoppedValue_ae_eq_condExp_of_ae_eq_condExp hcont hMξ hτ).trans
    (condExp_indicator hξ hfin).symm

/-- **The optional projection of a process constant on a set of times and zero elsewhere.** Let `ξ`
be an integrable variable and `M` an optional process with almost surely right-continuous paths,
such that `M_t = E[ξ | 𝓕_t]` almost surely for every `t`. For every Borel set `S` of times, `1_S M`
is an optional projection of `1_S ξ`. -/
theorem IsStronglyOptional.isOptionalProjection_indicator [Nonempty ι] [MeasurableSpace ι]
    [BorelSpace ι] (hM : IsStronglyOptional 𝓕 M) (hcont : ∀ᵐ ω ∂P, IsRightContinuous (M · ω))
    (hξ : Integrable ξ P) (hMξ : ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t]) {S : Set ι} (hS : MeasurableSet S) :
    IsOptionalProjection 𝓕 P (S.indicator fun _ ↦ ξ) (S.indicator M) := by
  have hS' : MeasurableSet[𝓕.optional] (Prod.fst ⁻¹' S : Set (ι × Ω)) :=
    𝓕.measurable_fst_optional hS
  have hZ : StronglyMeasurable[𝓕.optional] (uncurry (S.indicator (1 : ι → Ω → ℝ))) := by
    convert (stronglyMeasurable_const (b := (1 : ℝ))).indicator hS' using 1
    ext ⟨t, ω⟩
    exact (indicator_apply_apply _ _).trans
      (indicator_comp_right Prod.fst (g := fun _ ↦ (1 : ℝ)) (x := (t, ω))).symm
  have hZM (N : ι → Ω → E) : S.indicator (1 : ι → Ω → ℝ) • N = S.indicator N := by
    refine (indicator_smul_left S (1 : ι → Ω → ℝ) N).symm.trans ?_
    simp only [Pi.one_apply, one_smul]
  have h := (hM.isOptionalProjection_const hcont hξ hMξ).smul_left_of_norm_le
    (ProjectionSetting.isCompatible_optional 𝓕) hZ (C := 1) (fun t ω ↦ ?_)
    fun τ (hτ : IsStoppingTime 𝓕 τ) ↦ ?_
  · rwa [hZM, hZM] at h
  · rw [indicator_apply_apply]
    exact (norm_indicator_le_norm_self _ t).trans (by simp)
  · exact hξ.indicator (hτ.measurable' (measurableSet_singleton ⊤).compl)

/-- **The optional projection of the indicator of a rectangle.** Let `G` be an event and `M` an
optional process with almost surely right-continuous paths, such that `M_t = P(G | 𝓕_t)` almost
surely for every `t`. For every Borel set `S` of times, `1_S M` is an optional projection of the
indicator of `S × G`. -/
theorem IsStronglyOptional.isOptionalProjection_indicator_prod [Nonempty ι] [MeasurableSpace ι]
    [BorelSpace ι] {M : ι → Ω → ℝ} (hM : IsStronglyOptional 𝓕 M)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) {G : Set Ω} (hG : MeasurableSet G)
    (hMG : ∀ t, M t =ᵐ[P] P[G.indicator fun _ ↦ (1 : ℝ) | 𝓕 t]) {S : Set ι}
    (hS : MeasurableSet S) :
    IsOptionalProjection 𝓕 P (curry ((S ×ˢ G).indicator fun _ ↦ (1 : ℝ))) (S.indicator M) := by
  refine (hM.isOptionalProjection_indicator hcont ((integrable_const 1).indicator hG) hMG
    hS).congr_left (ae_of_all _ fun ω t ↦ ?_)
  rw [indicator_apply_apply]
  refine Eq.trans ?_ (indicator_prod_one (M₀ := ℝ) (s := S) (t := G) (i := t) (j := ω)).symm
  simpa only [Pi.one_def, one_mul] using
    indicator_mul_const S (fun _ ↦ (1 : ℝ)) (G.indicator (fun _ ↦ 1) ω) t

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
      rw [norm_indicator_eq_indicator_norm]
      exact indicator_apply_le' hω fun _ ↦ hC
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

variable [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P]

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
    (martingale_condExp (G.indicator fun _ ↦ (1 : ℝ)) 𝓕 P).exists_isCadlag_modification
  have hMo : IsStronglyOptional 𝓕 M := isStronglyOptional_iff.2
    (𝓕.measurable_optional hM.stronglyAdapted.adapted hMc).stronglyMeasurable
  exact ⟨_, hMo.isOptionalProjection_indicator_prod
    (ae_of_all P fun ω ↦ (hMc ω).isRightContinuous) hG hMG measurableSet_Icc⟩

/-- **Existence of the optional projection of a bounded process.** For a finite measure and a
filtration satisfying the usual conditions, every jointly measurable process with values in a Banach
space bounded by a constant has an optional projection which is bounded by the same constant. -/
theorem exists_isOptionalProjection_of_norm_le (hX : StronglyMeasurable (uncurry X)) {C : ℝ}
    (hC : ∀ t ω, ‖X t ω‖ ≤ C) : ∃ Y, IsOptionalProjection 𝓕 P X Y ∧ ∀ t ω, ‖Y t ω‖ ≤ C := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact ⟨0, ⟨@StronglyMeasurable.of_subsingleton_dom _ _ 𝓕.optional _ _ _,
      fun _ _ ↦ ae_of_all _ isEmptyElim⟩, fun _ ↦ isEmptyElim⟩
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC (Classical.arbitrary ι) ω₀)
  obtain ⟨Y, hY⟩ := exists_isOptionalProjection (𝓕 := 𝓕) (P := P) hX fun τ hτ ↦
    integrable_indicator_stoppedValue_of_norm_le hX hC hτ.measurable'
  -- set `Y` to zero where it exceeds the bound: almost surely this does not change its value at a
  -- given stopping time, which is a conditional expectation of a variable bounded by `C`
  refine ⟨fun t ω ↦ if ‖Y t ω‖ ≤ C then Y t ω else 0,
    ⟨hY.stronglyMeasurable.ite_norm_le C, fun τ hτ ↦ ?_⟩, fun t ω ↦ ?_⟩
  · have hbdd : ∀ᵐ ω ∂P, ‖{ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) ω‖ ≤ C :=
      ae_of_all _ fun ω ↦ (norm_indicator_le_norm_self _ ω).trans (hC _ ω)
    filter_upwards [hY.indicator_stoppedValue_ae_eq τ hτ,
      ae_bdd_norm_condExp_of_ae_bdd_norm hbdd] with ω h₁ h₂
    rw [← h₁] at h₂ ⊢
    by_cases hω : ω ∈ {ω | τ ω ≠ ⊤}
    · rw [indicator_of_mem hω] at h₂ ⊢
      rw [indicator_of_mem hω]
      exact ite_eq_left h₂
    · simp only [indicator_of_notMem hω]
  · simpa only [indicator_apply, mem_ofPred_eq] using
      TauCeti.norm_indicator_setOf_norm_le_le (Y t) hC₀ ω

end Existence

end MeasureTheory
