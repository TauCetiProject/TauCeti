/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Topology.Order.LeftRightLim
public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Martingale.SquareIntegrable.Basic
public import TauCeti.Probability.Process.LocalProperty
public import TauCeti.Topology.Order.HasNoJumps
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.LevelCrossing
import TauCeti.Probability.Process.LocalProperty.Path
import TauCeti.Probability.Process.Progressive

/-!
# Locally square-integrable martingales

A process is a locally square-integrable martingale when it has locally, in the sense of
`ProbabilityTheory.Locally`, the property of being a square-integrable martingale: there are
stopping times `τ n`, almost surely nondecreasing and tending to `⊤`, such that every process
`1_{τ n > ⊥} X^{τ n}` is a martingale with càdlàg paths which is bounded in `L²`. These processes
are the integrators of the `L²` theory of stochastic integration. The time index is a linear order
with a least element and the order topology, so discrete time and compact intervals are allowed.

The indicator of `{τ n > ⊥}` allows initial values which are not integrable: for a finite measure,
a strongly `ℱ ⊥`-measurable random variable is a locally square-integrable martingale, as a process
constant in time.

The main theorem is a criterion on the jumps, for a finite measure and under the usual conditions.
It and its corollaries need more than the definition: the time index is a conditionally complete
linear order with a least element, second countable for the order topology and standard Borel for
its Borel σ-algebra, and the processes take values in a Banach space.

Let `X` be a local martingale with localizing sequence `τ`, and suppose that almost surely all its
jumps are bounded in norm by a random variable `ξ`. Let `ρ n` be the minimum of `τ n` and the first
time at which the norm of `X` reaches the level `n`. Then `1_{ρ n > ⊥} X^{ρ n}` is a martingale
bounded by `n + ξ`: it is zero on the paths with `ρ n = ⊥`, and the others are bounded by `n`
strictly before `ρ n`. Hence `X` is locally square integrable as soon as `ξ` is in `L²`, in
particular if the jumps are bounded by a constant or if there are none.

The jump of a path at a time `t` with an immediate predecessor `s` (`s ⋖ t`) is its increment from
`s` to `t`; at the other times it is the difference with the left limit `Function.leftLim`. A bound
on the jumps is therefore stated as two conditions. The first one is void when time is densely
ordered; in the second one, `Function.leftLim f t = f t` if `t` is not approached from the left.

## Main definitions

* `TauCeti.IsLocallySquareIntegrable X ℱ μ`: `X` is locally a square-integrable martingale.

## Main statements

* `TauCeti.IsLocallySquareIntegrable.isLocalMartingale`: a locally square-integrable martingale is a
  local martingale, so almost all its paths are càdlàg
  (`TauCeti.IsLocallySquareIntegrable.ae_isCadlag`).
* `TauCeti.IsLocallySquareIntegrable.neg`, `.const_smul`, `.continuousLinearMap_comp`: images by
  linear maps.
* `MeasureTheory.StronglyMeasurable.isLocallySquareIntegrable_const_fun`: for a finite measure,
  processes constant in time with a strongly `ℱ ⊥`-measurable value.
* `TauCeti.IsLocallySquareIntegrable.sub_bot`: subtraction of the initial value.
* `TauCeti.IsLocallySquareIntegrable.congr`: a strongly adapted process with càdlàg paths
  indistinguishable from a locally square-integrable martingale is one.
* `TauCeti.IsLocallySquareIntegrable.isLocalSubmartingale_sq_norm`: `‖X‖²` is a local
  submartingale.
* `ProbabilityTheory.IsLocalMartingale.exists_isLocalizingSequence_norm_le_add`: a local
  martingale with jumps bounded by `ξ` has a localizing sequence whose `n`-th stage is a martingale
  bounded by `n + ξ`.
* `ProbabilityTheory.IsLocalMartingale.isLocallySquareIntegrable_of_jump_le_memLp`: a local
  martingale whose jumps are bounded by a random variable in `L²` is locally square integrable. The
  case of a constant is
  `ProbabilityTheory.IsLocalMartingale.isLocallySquareIntegrable_of_jump_le`, and
  `MeasureTheory.Martingale.isLocallySquareIntegrable_of_jump_le` for martingales with càdlàg
  paths.
* `ProbabilityTheory.IsLocalMartingale.isLocallySquareIntegrable_of_jump_eq_zero`: a local
  martingale without jumps, in the sense of `TauCeti.HasNoJumps`, is locally square integrable.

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
  locally_const_of_stronglyMeasurable hξ fun _ ↦
    have hs := measurableSet_le hξ.norm.measurable measurable_const
    (hξ.indicator hs).isSquareIntegrable_const_fun <|
      memLp_indicator_of_forall_norm_le (hξ.mono (ℱ.le ⊥)).aestronglyMeasurable (ℱ.le ⊥ _ hs)
        (measure_ne_top μ _) (fun _ hω ↦ hω) 2

namespace IsLocallySquareIntegrable

/-- A locally square-integrable martingale is a local martingale. -/
theorem isLocalMartingale (hX : IsLocallySquareIntegrable X ℱ μ) : IsLocalMartingale X ℱ μ :=
  isLocalMartingale_iff.2 <| Locally.mono (fun _ hY ↦ ⟨hY.martingale, hY.isCadlag⟩) hX

/-- Almost every path of a locally square-integrable martingale is càdlàg. -/
theorem ae_isCadlag (hX : IsLocallySquareIntegrable X ℱ μ) : ∀ᵐ ω ∂μ, IsCadlag (X · ω) :=
  hX.isLocalMartingale.ae_isCadlag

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

/-- The squared norm of a locally square-integrable martingale is a local submartingale. -/
theorem isLocalSubmartingale_sq_norm (hX : IsLocallySquareIntegrable X ℱ μ) :
    IsLocalSubmartingale (fun t ω ↦ ‖X t ω‖ ^ 2) ℱ μ :=
  isLocalSubmartingale_iff.2 <| Locally.map hX (fun x ↦ ‖x‖ ^ 2) (by simp) fun _ hY ↦
    ⟨hY.submartingale_sq_norm, fun ω ↦
      (hY.isCadlag ω).continuous_comp (g := fun x ↦ ‖x‖ ^ 2) (by fun_prop)⟩

/-- Subtracting the initial value of a locally square-integrable martingale gives a locally
square-integrable martingale. The initial value need be neither integrable nor `ℱ ⊥`-measurable. -/
theorem sub_bot (hX : IsLocallySquareIntegrable X ℱ μ) :
    IsLocallySquareIntegrable (X - fun _ ↦ X ⊥) ℱ μ := by
  refine locally_iff_stopIndicator.2 ⟨hX.localSeq, hX.isLocalizingSequence_localSeq, fun n ↦ ?_⟩
  have hZ : IsSquareIntegrable (stopIndicator (hX.localSeq n) X) ℱ μ := hX.stopIndicator_localSeq n
  rw [stopIndicator_sub, stopIndicator_const, ← stopIndicator_bot]
  have hM : Martingale (stopIndicator (hX.localSeq n) X - fun _ ↦
      stopIndicator (hX.localSeq n) X ⊥) ℱ μ :=
    ⟨fun t ↦ (hZ.martingale.stronglyAdapted t).sub
      ((hZ.martingale.stronglyAdapted ⊥).mono (ℱ.mono bot_le)),
      fun hst ↦ hZ.martingale.condExp_sub_ae_eq bot_le hst⟩
  have hC := hZ.iSup_eLpNorm_lt_top.ne
  exact hM.isSquareIntegrable_of_eLpNorm_le (fun ω ↦ (hZ.isCadlag ω).sub .const)
    (ENNReal.add_ne_top.2 ⟨hC, hC⟩) fun t ↦ (eLpNorm_sub_le one_le_two).trans <|
      add_le_add (le_iSup (fun t ↦ eLpNorm (stopIndicator (hX.localSeq n) X t) 2 μ) t)
        (le_iSup (fun t ↦ eLpNorm (stopIndicator (hX.localSeq n) X t) 2 μ) ⊥)

end Algebra

/-- A strongly adapted process with càdlàg paths which is indistinguishable from a locally
square-integrable martingale is a locally square-integrable martingale. -/
theorem congr [CompleteSpace E] [SecondCountableTopology ι]
    (hX : IsLocallySquareIntegrable X ℱ μ) (hY : StronglyAdapted ℱ Y)
    (hc : ∀ ω, IsCadlag (Y · ω)) (h : X ≡ᵐ[μ] Y) : IsLocallySquareIntegrable Y ℱ μ := by
  refine locally_iff_stopIndicator.2 ⟨hX.localSeq, hX.isLocalizingSequence_localSeq, fun n ↦ ?_⟩
  have hτ := hX.isLocalizingSequence_localSeq.isStoppingTime n
  exact IsSquareIntegrable.congr (hX.stopIndicator_localSeq n)
    (hY.stopIndicator (fun ω ↦ (hc ω).isRightContinuous) hτ)
    (isStable_iff_stopIndicator.1 ℱ.isStable_isCadlag Y hc _ hτ)
    (h.stopIndicator _).ae_eq_eval

end IsLocallySquareIntegrable

end TauCeti

namespace ProbabilityTheory.IsLocalMartingale

open TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] [StandardBorelSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous] [∀ t, (μ.trim (ℱ.le t)).IsComplete]
  {X : ι → Ω → E}

/-- Let `X` be a local martingale, on a right-continuous filtration with complete trims, and
suppose that almost surely all the jumps of `X` are at most `ξ` in norm. Then `X` has a localizing
sequence whose `n`-th stage is a martingale with càdlàg paths and is almost surely bounded in norm
by `n + ξ` at all times. No measurability of `ξ` is needed. -/
theorem exists_isLocalizingSequence_norm_le_add (hX : IsLocalMartingale X ℱ μ) {ξ : Ω → ℝ}
    (hcov : ∀ᵐ ω ∂μ, ∀ s t, s ⋖ t → ‖X t ω - X s ω‖ ≤ ξ ω)
    (hlim : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω - Function.leftLim (X · ω) t‖ ≤ ξ ω) :
    ∃ ρ : ℕ → Ω → WithTop ι, IsLocalizingSequence ℱ ρ μ ∧ ∀ n,
      Martingale (stopIndicator (ρ n) X) ℱ μ ∧ (∀ ω, IsCadlag (stopIndicator (ρ n) X · ω)) ∧
        ∀ᵐ ω ∂μ, ∀ t, ‖stopIndicator (ρ n) X t ω‖ ≤ n + ξ ω := by
  obtain ⟨τ, hτ, hZ⟩ := locally_iff_stopIndicator.1 (isLocalMartingale_iff.1 hX)
  -- `σ n` is the first time at which the `n`-th stage reaches the level `n`.
  let σ (n : ℕ) : Ω → WithTop ι := leastGE (fun t ω ↦ ‖stopIndicator (τ n) X t ω‖) n
  have hprog (n : ℕ) : IsStronglyProgressive ℱ (stopIndicator (τ n) X) :=
    (hZ n).1.stronglyAdapted.isStronglyProgressive_of_isRightContinuous fun ω ↦
      ((hZ n).2 ω).isRightContinuous
  have hσ (n : ℕ) : IsStoppingTime ℱ (σ n) :=
    IsStronglyProgressive.isStoppingTime_leastGE
      (fun t ↦ continuous_norm.comp_stronglyMeasurable (hprog n t)) μ _
  have hρ (n : ℕ) : IsStoppingTime ℱ (τ n ⊓ σ n) := (hτ.isStoppingTime n).min (hσ n)
  -- Before `τ n`, the stage reaches `n` when `X` does.
  have hmin (n : ℕ) (ω : Ω) :
      min (τ n ω) (σ n ω) = min (τ n ω) (leastGE (fun t ω ↦ ‖X t ω‖) n ω) :=
    min_leastGE_norm_stopIndicator (τ n) X n ω
  refine ⟨fun n ↦ τ n ⊓ σ n, ⟨⟨hρ, ?_⟩, ?_⟩, fun n ↦ ?_⟩
  · filter_upwards [hτ.tendsto_top, hX.ae_isCadlag] with ω hω hc
    simp only [Pi.inf_apply, hmin]
    rw [← min_self (⊤ : WithTop ι)]
    exact hω.min ((hc.continuous_comp continuous_norm).tendsto_hittingAfter_Ici
      tendsto_natCast_atTop_atTop ⊥)
  · filter_upwards [hτ.mono] with ω hω
    simp only [Pi.inf_apply, hmin]
    exact hω.min fun m n hmn ↦ Function.hittingAfter_set_antitone _ ⊥
      (Ici_subset_Ici.2 (by exact_mod_cast hmn))
  · have hstage := (ℱ.isStable_martingale_isCadlag (P := μ)).stopIndicator_of_le (hρ n)
      (fun _ ↦ min_le_left _ _) (hZ n)
    refine ⟨hstage.1, hstage.2, ?_⟩
    filter_upwards [hX.ae_isCadlag, hcov, hlim] with ω hc h₁ h₂ t
    exact norm_stopIndicator_le_add_of_le_leastGE n.cast_nonneg hc h₁ h₂
      ((hmin n ω).trans_le (min_le_right _ _)) t

/-- Under the usual conditions, a local martingale whose jumps are almost surely bounded in norm
by a random variable in `L²` is a locally square-integrable martingale. -/
theorem isLocallySquareIntegrable_of_jump_le_memLp (hX : IsLocalMartingale X ℱ μ) {ξ : Ω → ℝ}
    (hξ : MemLp ξ 2 μ) (hcov : ∀ᵐ ω ∂μ, ∀ s t, s ⋖ t → ‖X t ω - X s ω‖ ≤ ξ ω)
    (hlim : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω - Function.leftLim (X · ω) t‖ ≤ ξ ω) :
    IsLocallySquareIntegrable X ℱ μ := by
  obtain ⟨ρ, hρ, h⟩ := hX.exists_isLocalizingSequence_norm_le_add hcov hlim
  refine locally_iff_stopIndicator.2 ⟨ρ, hρ, fun n ↦ ?_⟩
  obtain ⟨hM, hc, hle⟩ := h n
  exact hM.isSquareIntegrable_of_eLpNorm_le hc ((memLp_const (n : ℝ)).add hξ).eLpNorm_ne_top
    fun t ↦ eLpNorm_mono_ae_real (hM.integrable t).aestronglyMeasurable
      (forall_eventually_of_eventually_forall hle t)

/-- Under the usual conditions, a local martingale whose jumps are almost surely bounded in norm
by a constant is a locally square-integrable martingale. -/
theorem isLocallySquareIntegrable_of_jump_le (hX : IsLocalMartingale X ℱ μ) {C : ℝ}
    (hcov : ∀ᵐ ω ∂μ, ∀ s t, s ⋖ t → ‖X t ω - X s ω‖ ≤ C)
    (hlim : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω - Function.leftLim (X · ω) t‖ ≤ C) :
    IsLocallySquareIntegrable X ℱ μ :=
  hX.isLocallySquareIntegrable_of_jump_le_memLp (memLp_const C) hcov hlim

/-- Under the usual conditions, a local martingale without jumps is a locally square-integrable
martingale. When time is densely ordered, `TauCeti.HasNoJumps` is continuity of the path. -/
theorem isLocallySquareIntegrable_of_jump_eq_zero (hX : IsLocalMartingale X ℱ μ)
    (h : ∀ᵐ ω ∂μ, HasNoJumps (X · ω)) : IsLocallySquareIntegrable X ℱ μ :=
  hX.isLocallySquareIntegrable_of_jump_le (C := 0)
    (h.mono fun ω hω s t hst ↦ by simp [hω.eq_of_covBy hst])
    (h.mono fun ω hω t ↦ by simp [hω.continuous.continuousWithinAt.leftLim_eq])

end ProbabilityTheory.IsLocalMartingale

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
  (hX.isLocalMartingale hc).isLocallySquareIntegrable_of_jump_le hcov hlim
