/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Topology.Order.LeftRightLim
public import TauCeti.Probability.Martingale.SquareIntegrable.Basic
public import TauCeti.Probability.Process.LocalProperty
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.LevelCrossing
import TauCeti.Probability.Process.LocalProperty.Path
import TauCeti.Probability.Process.Progressive
import TauCeti.Topology.Order.Cadlag

/-!
# Locally square-integrable martingales

A process is a locally square-integrable martingale when it has locally, in the sense of
`ProbabilityTheory.Locally`, the property of being a square-integrable martingale: there are
stopping times `τ n`, almost surely nondecreasing and tending to `⊤`, such that every process
`1_{τ n > ⊥} X^{τ n}` is a martingale with càdlàg paths which is bounded in `L²`. These processes
are the integrators of the `L²` theory of stochastic integration. The time index is a linear order
with a least element and the order topology, so discrete time and compact intervals are allowed.

The indicator of `{τ n > ⊥}` allows initial values which are not integrable: for a finite measure,
an `ℱ ⊥`-measurable random variable is a locally square-integrable martingale, as a process constant
in time.

The main theorem is a criterion on the jumps, for a finite measure and under the usual conditions.
Let `X` be a local martingale with càdlàg stages and localizing sequence `τ`, and suppose that
almost surely all its jumps are bounded in norm by a random variable `ξ`. Let `ρ n` be the minimum
of `τ n` and the first time at which the norm of `X` reaches the level `n`. Then
`1_{ρ n > ⊥} X^{ρ n}` is a martingale bounded by `n + ξ`: it is zero on the paths with `ρ n = ⊥`,
and the others are bounded by `n` strictly before `ρ n`. Hence `X` is locally square integrable as
soon as `ξ` is in `L²`, in particular if the jumps are bounded by a constant or if there are none.

The jump of a path at a time `t` with an immediate predecessor `s` (`s ⋖ t`) is its increment from
`s` to `t`; at the other times it is the difference with the left limit `Function.leftLim`. A bound
on the jumps is therefore stated as two conditions. The first one is void when time is densely
ordered; in the second one, `Function.leftLim f t = f t` if `t` is not approached from the left.

## Main definitions

* `TauCeti.IsLocallySquareIntegrable X ℱ μ`: `X` is locally a square-integrable martingale.

## Main statements

* `TauCeti.IsLocallySquareIntegrable.neg`, `.const_smul`, `.continuousLinearMap_comp`: images by
  linear maps.
* `MeasureTheory.StronglyMeasurable.isLocallySquareIntegrable_const_fun`: for a finite measure,
  processes constant in time with an `ℱ ⊥`-measurable value.
* `TauCeti.IsLocallySquareIntegrable.sub_initialValue`: subtraction of the initial value.
* `TauCeti.IsLocallySquareIntegrable.congr`: an adapted process with càdlàg paths indistinguishable
  from a locally square-integrable martingale is one.
* `TauCeti.IsLocallySquareIntegrable.locally_submartingale_sq_norm`: `‖X‖²` is locally a
  submartingale with càdlàg paths.
* `ProbabilityTheory.Locally.exists_isLocalizingSequence_norm_le_add`: a local martingale with jumps
  bounded by `ξ` has a localizing sequence whose `n`-th stage is a martingale bounded by `n + ξ`.
* `ProbabilityTheory.Locally.isLocallySquareIntegrable_of_jump_le_memLp`: a local martingale whose
  jumps are bounded by a random variable in `L²` is locally square integrable. The case of a
  constant is `ProbabilityTheory.Locally.isLocallySquareIntegrable_of_jump_le`, and
  `MeasureTheory.Martingale.isLocallySquareIntegrable_of_jump_le` for martingales.
* `ProbabilityTheory.Locally.isLocallySquareIntegrable_of_jump_eq_zero`: a local martingale without
  jumps is locally square integrable.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §§16–17, 23.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VII.

## Provenance

The definition of `IsLocallySquareIntegrable` is that of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/SquareIntegrable.lean` by Rémy Degenne, with code by Etienne
Marion and Yongxi Lin. The proofs were written for this file.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace TauCeti

variable {ι Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ℱ : Filtration ι mΩ} {X Y : ι → Ω → E}

/-- A locally square-integrable martingale: a process `X` with a localizing sequence `τ` such that
every `1_{τ n > ⊥} X^{τ n}` is a martingale with càdlàg paths bounded in `L²`. The process itself
need be neither adapted nor càdlàg. -/
def IsLocallySquareIntegrable (X : ι → Ω → E) (ℱ : Filtration ι mΩ) (μ : Measure Ω) : Prop :=
  Locally (IsSquareIntegrable · ℱ μ) ℱ X μ

/-- The definition of locally square-integrable martingales through `Locally`. -/
theorem isLocallySquareIntegrable_iff :
    IsLocallySquareIntegrable X ℱ μ ↔ Locally (IsSquareIntegrable · ℱ μ) ℱ X μ := Iff.rfl

/-- A square-integrable martingale is locally square integrable. -/
theorem IsSquareIntegrable.isLocallySquareIntegrable (hX : IsSquareIntegrable X ℱ μ) :
    IsLocallySquareIntegrable X ℱ μ :=
  Locally.of_prop hX

/-- The zero process is a locally square-integrable martingale. -/
@[simp]
theorem _root_.MeasureTheory.Filtration.isLocallySquareIntegrable_zero (ℱ : Filtration ι mΩ)
    (μ : Measure Ω) : IsLocallySquareIntegrable (0 : ι → Ω → E) ℱ μ :=
  (ℱ.isSquareIntegrable_zero μ).isLocallySquareIntegrable

/-- For a finite measure, a process constant in time whose value is strongly measurable for the
initial σ-algebra `ℱ ⊥` is a locally square-integrable martingale. The value need not be
integrable. -/
theorem _root_.MeasureTheory.StronglyMeasurable.isLocallySquareIntegrable_const_fun
    [IsFiniteMeasure μ] {ξ : Ω → E} (hξ : StronglyMeasurable[ℱ ⊥] ξ) :
    IsLocallySquareIntegrable (fun _ : ι ↦ ξ) ℱ μ :=
  locally_const_of_stronglyMeasurable hξ fun n ↦
    have hA := hξ.indicator (measurableSet_le hξ.norm.measurable measurable_const)
    hA.isSquareIntegrable_const_fun <| .of_bound (hA.mono (ℱ.le ⊥)).aestronglyMeasurable n <|
      ae_of_all _ fun ω ↦ by
        by_cases hω : ‖ξ ω‖ ≤ n <;> simp [hω]

namespace IsLocallySquareIntegrable

/-- A locally square-integrable martingale is locally a martingale with càdlàg paths. -/
theorem locally_martingale_and_isCadlag (hX : IsLocallySquareIntegrable X ℱ μ) :
    Locally (fun Y ↦ Martingale Y ℱ μ ∧ ∀ ω, IsCadlag (Y · ω)) ℱ X μ :=
  Locally.mono (fun _ hY ↦ ⟨hY.martingale, hY.isCadlag⟩) hX

section Algebra

variable [CompleteSpace E]

/-- A continuous linear map between Banach spaces sends locally square-integrable martingales to
locally square-integrable martingales. -/
theorem continuousLinearMap_comp [CompleteSpace F] (hX : IsLocallySquareIntegrable X ℱ μ)
    (L : E →L[ℝ] F) : IsLocallySquareIntegrable (fun t ω ↦ L (X t ω)) ℱ μ :=
  Locally.map hX L (map_zero L) fun _ hY ↦ hY.continuousLinearMap_comp L

/-- A real multiple of a locally square-integrable martingale is a locally square-integrable
martingale. -/
theorem const_smul (hX : IsLocallySquareIntegrable X ℱ μ) (c : ℝ) :
    IsLocallySquareIntegrable (c • X) ℱ μ :=
  Locally.map hX (c • ·) (smul_zero c) fun _ hY ↦ hY.const_smul c

/-- The opposite of a locally square-integrable martingale is a locally square-integrable
martingale. -/
theorem neg (hX : IsLocallySquareIntegrable X ℱ μ) : IsLocallySquareIntegrable (-X) ℱ μ :=
  Locally.map hX (- ·) neg_zero fun _ hY ↦ hY.neg

/-- The squared norm of a locally square-integrable martingale is locally a submartingale with
càdlàg paths. -/
theorem locally_submartingale_sq_norm (hX : IsLocallySquareIntegrable X ℱ μ) :
    Locally (fun Y ↦ Submartingale Y ℱ μ ∧ ∀ ω, IsCadlag (Y · ω)) ℱ (fun t ω ↦ ‖X t ω‖ ^ 2) μ :=
  Locally.map hX (fun x ↦ ‖x‖ ^ 2) (by simp) fun _ hY ↦ ⟨hY.submartingale_sq_norm, fun ω ↦
    (hY.isCadlag ω).continuous_comp (g := fun x ↦ ‖x‖ ^ 2) (by fun_prop)⟩

/-- Subtracting the initial value of a locally square-integrable martingale gives a locally
square-integrable martingale. The initial value need be neither integrable nor `ℱ ⊥`-measurable. -/
theorem sub_initialValue [SigmaFiniteFiltration μ ℱ] (hX : IsLocallySquareIntegrable X ℱ μ) :
    IsLocallySquareIntegrable (fun t ω ↦ X t ω - X ⊥ ω) ℱ μ := by
  refine locally_iff_stopIndicator.2 ⟨hX.localSeq, hX.isLocalizingSequence_localSeq, fun n ↦ ?_⟩
  have hZ : IsSquareIntegrable (stopIndicator (hX.localSeq n) X) ℱ μ := hX.stopIndicator_localSeq n
  have hbot := (martingale_const_fun ℱ μ (hZ.martingale.stronglyMeasurable ⊥)
    (hZ.martingale.integrable ⊥)).isSquareIntegrable_of_eLpNorm_le (fun _ ↦ .const)
      (hZ.memLp_two ⊥).eLpNorm_ne_top fun _ ↦ le_rfl
  have h := hZ.sub hbot
  rw [stopIndicator_bot, ← stopIndicator_const, ← stopIndicator_sub] at h
  exact h

end Algebra

/-- An adapted process with càdlàg paths which is indistinguishable from a locally square-integrable
martingale is a locally square-integrable martingale. -/
theorem congr [CompleteSpace E] [SecondCountableTopology ι]
    (hX : IsLocallySquareIntegrable X ℱ μ) (hY : StronglyAdapted ℱ Y)
    (hc : ∀ ω, IsCadlag (Y · ω)) (h : X ≡ᵐ[μ] Y) : IsLocallySquareIntegrable Y ℱ μ := by
  borelize ι
  refine locally_iff_stopIndicator.2 ⟨hX.localSeq, hX.isLocalizingSequence_localSeq, fun n ↦ ?_⟩
  have hτ := hX.isLocalizingSequence_localSeq.isStoppingTime n
  refine IsSquareIntegrable.congr (hX.stopIndicator_localSeq n) (fun t ↦ ?_)
    (isStable_iff_stopIndicator.1 ℱ.isStable_isCadlag Y hc _ hτ) fun t ↦
      (h.stopIndicator _).mono fun ω hω ↦ hω t
  exact (isStable_iff_stopIndicator.1 ℱ.isStable_isStronglyProgressive Y
    (hY.isStronglyProgressive_of_isRightContinuous fun ω ↦ (hc ω).isRightContinuous) _
      hτ).stronglyAdapted t

end IsLocallySquareIntegrable

end TauCeti

namespace ProbabilityTheory.Locally

open TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] [StandardBorelSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous] [∀ t, (μ.trim (ℱ.le t)).IsComplete]
  {X : ι → Ω → E}

/-- Let `X` be a local martingale with càdlàg stages, on a right-continuous filtration with complete
trims, and suppose that almost surely all the jumps of `X` are at most `ξ` in norm. Then `X` has a
localizing sequence whose `n`-th stage is a martingale with càdlàg paths and is almost surely
bounded in norm by `n + ξ` at all times. No measurability of `ξ` is needed. -/
theorem exists_isLocalizingSequence_norm_le_add
    (hX : Locally (fun Y ↦ Martingale Y ℱ μ ∧ ∀ ω, IsCadlag (Y · ω)) ℱ X μ) {ξ : Ω → ℝ}
    (hcov : ∀ᵐ ω ∂μ, ∀ s t, s ⋖ t → ‖X t ω - X s ω‖ ≤ ξ ω)
    (hlim : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω - Function.leftLim (X · ω) t‖ ≤ ξ ω) :
    ∃ ρ : ℕ → Ω → WithTop ι, IsLocalizingSequence ℱ ρ μ ∧ ∀ n,
      Martingale (stopIndicator (ρ n) X) ℱ μ ∧ (∀ ω, IsCadlag (stopIndicator (ρ n) X · ω)) ∧
        ∀ᵐ ω ∂μ, ∀ t, ‖stopIndicator (ρ n) X t ω‖ ≤ n + ξ ω := by
  obtain ⟨τ, hτ, hZ⟩ := locally_iff_stopIndicator.1 hX
  have hcad : ∀ᵐ ω ∂μ, IsCadlag (X · ω) := by
    simp_rw [isCadlag_iff_forall]
    refine Locally.ae exists_forall_eqOn_Iic_continuousWithinAt_and_tendsto_nhdsLT
      (hX.mono fun Y hY ω ↦ ?_)
    exact isCadlag_iff_forall.1 (hY.2 ω)
  -- `σ n` is the first time at which the `n`-th stage reaches the level `n`.
  let σ (n : ℕ) : Ω → WithTop ι := leastGE (fun t ω ↦ ‖stopIndicator (τ n) X t ω‖) n
  have hprog (n : ℕ) : IsStronglyProgressive ℱ (stopIndicator (τ n) X) :=
    (hZ n).1.stronglyAdapted.isStronglyProgressive_of_isRightContinuous fun ω ↦
      ((hZ n).2 ω).isRightContinuous
  have hσ (n : ℕ) : IsStoppingTime ℱ (σ n) :=
    IsStronglyProgressive.isStoppingTime_leastGE
      (fun t ↦ continuous_norm.comp_stronglyMeasurable (hprog n t)) μ _
  -- Before `τ n`, the stage reaches `n` when `X` does.
  have hmin (n : ℕ) (ω : Ω) :
      min (τ n ω) (σ n ω) = min (τ n ω) (leastGE (fun t ω ↦ ‖X t ω‖) n ω) :=
    min_leastGE_norm_stopIndicator (τ n) X n ω
  refine ⟨fun n ↦ τ n ⊓ σ n, ⟨⟨fun n ↦ (hτ.isStoppingTime n).min (hσ n), ?_⟩, ?_⟩, fun n ↦ ?_⟩
  · filter_upwards [hτ.tendsto_top, hcad] with ω hω hc
    simp only [Pi.inf_apply, hmin]
    rw [← min_self (⊤ : WithTop ι)]
    exact hω.min ((hc.continuous_comp continuous_norm).tendsto_hittingAfter_Ici
      tendsto_natCast_atTop_atTop ⊥)
  · filter_upwards [hτ.mono] with ω hω
    simp only [Pi.inf_apply, hmin]
    exact hω.min fun m n hmn ↦ Function.hittingAfter_set_antitone _ ⊥
      (Ici_subset_Ici.2 (by exact_mod_cast hmn))
  · have hstage : stopIndicator (τ n ⊓ σ n) X = stopIndicator (σ n) (stopIndicator (τ n) X) := by
      rw [stopIndicator_stopIndicator, inf_comm]
    refine ⟨?_, ?_, ?_⟩
    · exact hstage ▸ (hZ n).1.stopIndicator (hprog n)
        (ae_of_all _ fun ω ↦ ((hZ n).2 ω).isRightContinuous) (hσ n)
    · exact hstage ▸ isStable_iff_stopIndicator.1 ℱ.isStable_isCadlag _ (hZ n).2 _ (hσ n)
    · filter_upwards [hcad, hcov, hlim] with ω hc h₁ h₂ t
      exact norm_stopIndicator_le_add_of_le_leastGE n.cast_nonneg hc h₁ h₂
        ((hmin n ω).trans_le (min_le_right _ _)) t

/-- Under the usual conditions, a local martingale with càdlàg stages whose jumps are almost surely
bounded in norm by a random variable in `L²` is a locally square-integrable martingale. -/
theorem isLocallySquareIntegrable_of_jump_le_memLp
    (hX : Locally (fun Y ↦ Martingale Y ℱ μ ∧ ∀ ω, IsCadlag (Y · ω)) ℱ X μ) {ξ : Ω → ℝ}
    (hξ : MemLp ξ 2 μ) (hcov : ∀ᵐ ω ∂μ, ∀ s t, s ⋖ t → ‖X t ω - X s ω‖ ≤ ξ ω)
    (hlim : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω - Function.leftLim (X · ω) t‖ ≤ ξ ω) :
    IsLocallySquareIntegrable X ℱ μ := by
  obtain ⟨ρ, hρ, h⟩ := hX.exists_isLocalizingSequence_norm_le_add hcov hlim
  refine locally_iff_stopIndicator.2 ⟨ρ, hρ, fun n ↦ ?_⟩
  obtain ⟨hM, hc, hle⟩ := h n
  exact hM.isSquareIntegrable_of_eLpNorm_le hc ((memLp_const (n : ℝ)).add hξ).eLpNorm_ne_top
    fun t ↦ eLpNorm_mono_ae_real (hM.integrable t).aestronglyMeasurable
      (hle.mono fun ω hω ↦ hω t)

/-- Under the usual conditions, a local martingale with càdlàg stages whose jumps are almost surely
bounded in norm by a constant is a locally square-integrable martingale. -/
theorem isLocallySquareIntegrable_of_jump_le
    (hX : Locally (fun Y ↦ Martingale Y ℱ μ ∧ ∀ ω, IsCadlag (Y · ω)) ℱ X μ) {C : ℝ}
    (hcov : ∀ᵐ ω ∂μ, ∀ s t, s ⋖ t → ‖X t ω - X s ω‖ ≤ C)
    (hlim : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω - Function.leftLim (X · ω) t‖ ≤ C) :
    IsLocallySquareIntegrable X ℱ μ :=
  hX.isLocallySquareIntegrable_of_jump_le_memLp (memLp_const C) hcov hlim

/-- Under the usual conditions, a local martingale with càdlàg stages and without jumps is a locally
square-integrable martingale. That there are no jumps means that almost every path is continuous and
takes the same value at two consecutive times; the latter is void when time is densely ordered. -/
theorem isLocallySquareIntegrable_of_jump_eq_zero
    (hX : Locally (fun Y ↦ Martingale Y ℱ μ ∧ ∀ ω, IsCadlag (Y · ω)) ℱ X μ)
    (hcov : ∀ᵐ ω ∂μ, ∀ s t, s ⋖ t → X s ω = X t ω) (hcont : ∀ᵐ ω ∂μ, Continuous (X · ω)) :
    IsLocallySquareIntegrable X ℱ μ :=
  hX.isLocallySquareIntegrable_of_jump_le (C := 0)
    (hcov.mono fun ω hω s t hst ↦ by simp [hω s t hst])
    (hcont.mono fun ω hω t ↦ by
      simp [(hω.continuousAt (x := t)).continuousWithinAt.leftLim_eq])

end ProbabilityTheory.Locally

/-- Under the usual conditions, a martingale with càdlàg paths whose jumps are almost surely bounded
in norm by a constant is a locally square-integrable martingale. Its values need not be in `L²`. -/
theorem MeasureTheory.Martingale.isLocallySquareIntegrable_of_jump_le {ι Ω E : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] [StandardBorelSpace ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous] [∀ t, (μ.trim (ℱ.le t)).IsComplete]
    {X : ι → Ω → E} (hX : Martingale X ℱ μ) (hc : ∀ ω, IsCadlag (X · ω)) {C : ℝ}
    (hcov : ∀ᵐ ω ∂μ, ∀ s t, s ⋖ t → ‖X t ω - X s ω‖ ≤ C)
    (hlim : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω - Function.leftLim (X · ω) t‖ ≤ C) :
    TauCeti.IsLocallySquareIntegrable X ℱ μ :=
  (Locally.of_prop ⟨hX, hc⟩).isLocallySquareIntegrable_of_jump_le hcov hlim
