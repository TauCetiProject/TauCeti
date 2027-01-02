/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Martingale.SquareIntegrable.Basic
public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Topology.Order.HasNoJumps
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Martingale.Local.Bounded
import TauCeti.Probability.Martingale.Local.Stability
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.LocalProperty.Path
import TauCeti.Probability.Process.Patching
import TauCeti.Probability.Process.StoppedProcessBefore

/-!
# Locally square-integrable martingales

A process `X` is a locally square-integrable martingale if there are stopping times `τ n`, almost
surely nondecreasing and tending to `⊤`, such that every process `1_{τ n > ⊥} X^{τ n}` is a
square-integrable martingale: a martingale with càdlàg paths, bounded in `L²`. These processes are
the integrators of the `L²` theory of stochastic integration. The time index is a linear order with
a least element and the order topology, so discrete time and compact intervals are allowed. Some
statements below need more: stopping, sums, differences, indistinguishable processes and gluing need
a second-countable time index, and the assumptions of the criteria are given with them.

The indicator of `{τ n > ⊥}` allows initial values which are not integrable: for a measure which is
σ-finite on the filtration, a process constant in time with a strongly `ℱ ⊥`-measurable value is a
locally square-integrable martingale.

## Main definitions

* `TauCeti.IsLocallySquareIntegrable X ℱ μ`: `X` is locally a square-integrable martingale.

## Main statements

* `TauCeti.IsLocallySquareIntegrable.isLocalMartingale`: a locally square-integrable martingale is a
  local martingale.
* `TauCeti.IsLocallySquareIntegrable.add`, `.sub`, `.neg`, `.const_smul`,
  `.continuousLinearMap_comp`: sums, differences and images by linear maps.
* `TauCeti.IsLocallySquareIntegrable.stopIndicator`, `.stoppedProcess`: stopping at a stopping time.
* `TauCeti.exists_isLocallySquareIntegrable_of_indist_stopIndicator`: gluing. On a complete
  filtration, a process null at `⊥` whose stopped processes along a localizing sequence are
  indistinguishable from square-integrable martingales is indistinguishable from a locally
  square-integrable martingale.
* `TauCeti.IsLocallySquareIntegrable.isLocalSubmartingale_sq_norm`: `‖X‖²` is a local
  submartingale.
* `MeasureTheory.StronglyMeasurable.isLocallySquareIntegrable_const_fun`: for a measure which is
  σ-finite on the filtration, processes constant in time with a strongly `ℱ ⊥`-measurable value.
* `MeasureTheory.Martingale.isLocallySquareIntegrable_of_memLp_two`: a martingale with càdlàg paths
  and with values in `L²`, not necessarily bounded in `L²`. The filter `atTop` on the time index is
  assumed to be countably generated.
* `ProbabilityTheory.IsLocalMartingale.isLocallySquareIntegrable_of_hasNoJumps`: a local martingale
  whose paths almost surely have no jumps, for example a continuous local martingale indexed by
  `ℝ≥0`. The filtration is arbitrary, and the measure is finite.
* `ProbabilityTheory.IsLocalMartingale.isLocallySquareIntegrable_of_jump_le_memLp`: for a
  right-continuous filtration, which need not be complete, and a finite measure, a local martingale
  whose jumps are bounded by a random variable in `L²`. The case of a constant is
  `ProbabilityTheory.IsLocalMartingale.isLocallySquareIntegrable_of_jump_le`.

For the last three criteria, on the jumps, the time index is a second-countable conditionally
complete linear order with a least element and the order topology.

The jump of `X` at a time `t` is `X t - leftLimProcess X t`. If `t` has an immediate predecessor `s`
(`s ⋖ t`), this is the increment from `s` to `t`. At the other times it is the difference with the
left limit of the path if this limit exists, and zero if not. It is zero at the time `⊥`.

For the criteria with bounded jumps, let `X` be a martingale with càdlàg paths whose jumps are
bounded by `ξ`, and let `σ n` be the infimum of the times at which the norm of `X` is greater than
`n`, or `⊤` if there are none. The norm need not be greater than `n` at the time `σ n` itself. Then
`1_{σ n > ⊥} X^{σ n}` is a martingale bounded by `n + ξ`, since `X` is bounded by `n` strictly
before `σ n`. The case of a local martingale follows, because a localizing sequence preserves the
bound on the jumps.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982,
  §§16–17 and 23–24.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VII.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0:

* file `BrownianMotion/StochasticIntegral/SquareIntegrable.lean`, Copyright (c) 2025 Rémy Degenne,
  by Rémy Degenne with code by Etienne Marion and Yongxi Lin: the definition of
  `IsLocallySquareIntegrable`;
* file `BrownianMotion/SquareIntegrable/Stopping.lean`, Copyright (c) 2026 Rémy Degenne, by Rémy
  Degenne: the statements of `StronglyMeasurable.isLocallySquareIntegrable_const_fun` and
  `IsLocallySquareIntegrable.stoppedProcess`.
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

/-- Unfolding the definition of a locally square-integrable martingale. -/
theorem isLocallySquareIntegrable_iff :
    IsLocallySquareIntegrable X ℱ μ ↔ Locally (IsSquareIntegrable · ℱ μ) ℱ X μ := Iff.rfl

/-- A square-integrable martingale is a locally square-integrable martingale. -/
theorem IsSquareIntegrable.isLocallySquareIntegrable (hX : IsSquareIntegrable X ℱ μ) :
    IsLocallySquareIntegrable X ℱ μ :=
  Locally.of_prop hX

/-- The zero process is a locally square-integrable martingale. -/
@[simp]
theorem _root_.MeasureTheory.Filtration.isLocallySquareIntegrable_zero (ℱ : Filtration ι mΩ)
    (μ : Measure Ω) : IsLocallySquareIntegrable (0 : ι → Ω → E) ℱ μ :=
  (ℱ.isSquareIntegrable_zero μ).isLocallySquareIntegrable

/-- For a measure which is σ-finite on the filtration, a process constant in time whose value is
strongly measurable for the initial σ-algebra `ℱ ⊥` is a locally square-integrable martingale. The
value need not be integrable. -/
theorem _root_.MeasureTheory.StronglyMeasurable.isLocallySquareIntegrable_const_fun
    [SigmaFiniteFiltration μ ℱ] {ξ : Ω → E} (hξ : StronglyMeasurable[ℱ ⊥] ξ) :
    IsLocallySquareIntegrable (fun _ : ι ↦ ξ) ℱ μ := by
  -- Restrict `ξ` to increasing initial events of finite measure on which it is bounded.
  obtain ⟨s, hs, hs_univ⟩ := hξ.exists_spanning_measurableSet_norm_le (ℱ.le ⊥) μ
  have hA (n : ℕ) : MeasurableSet[ℱ ⊥] (accumulate s n) :=
    .biUnion (to_countable _) fun i _ ↦ (hs i).1
  have hL (n : ℕ) (p) := memLp_indicator_of_forall_norm_le (c := (n : ℝ))
    (hξ.mono (ℱ.le ⊥)).aestronglyMeasurable (ℱ.le ⊥ _ (hA n))
    (measure_biUnion_lt_top (finite_Iic n) fun i _ ↦ (hs i).2.1).ne (fun ω hω ↦ by
      obtain ⟨i, hi, hωi⟩ := mem_accumulate.1 hω
      exact ((hs i).2.2 ω hωi).trans (Nat.cast_le.2 hi)) p
  refine (isLocalizingSequence_const_top ℱ μ).locally_of_indicator hA monotone_accumulate
    (ae_of_all _ fun ω ↦ ?_) fun n ↦ ?_
  · obtain ⟨n, hn⟩ := mem_iUnion.1 (hs_univ ▸ mem_univ ω)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact monotone_accumulate hm (subset_accumulate hn)
  · simpa using (hξ.indicator (hA n)).isSquareIntegrable_const_fun
      (memLp_one_iff_integrable.1 (hL n 1)) (hL n 2)

/-- A martingale with càdlàg paths whose values are all in `L²` is a locally square-integrable
martingale. It need not be bounded in `L²`. The filter `atTop` on the time index is countably
generated: some sequence of times is cofinal. -/
theorem _root_.MeasureTheory.Martingale.isLocallySquareIntegrable_of_memLp_two [CompleteSpace E]
    [(atTop : Filter ι).IsCountablyGenerated] (hX : Martingale X ℱ μ)
    (hc : ∀ ω, IsCadlag (X · ω)) (h2 : ∀ t, MemLp (X t) 2 μ) : IsLocallySquareIntegrable X ℱ μ :=
  locally_of_forall_min fun w ↦ hX.isSquareIntegrable_const_min hc (h2 w)

namespace IsLocallySquareIntegrable

/-- A locally square-integrable martingale is a local martingale. -/
theorem isLocalMartingale (hX : IsLocallySquareIntegrable X ℱ μ) : IsLocalMartingale X ℱ μ :=
  isLocalMartingale_iff.2 <| Locally.mono (fun _ hY ↦ ⟨hY.martingale, hY.isCadlag⟩) hX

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

end Algebra

section Stable

variable [CompleteSpace E] [SecondCountableTopology ι]

/-- A strongly adapted process with càdlàg paths which is indistinguishable from a locally
square-integrable martingale is a locally square-integrable martingale. -/
theorem congr (hX : IsLocallySquareIntegrable X ℱ μ) (hY : StronglyAdapted ℱ Y)
    (hc : ∀ ω, IsCadlag (Y · ω)) (h : X ≡ᵐ[μ] Y) : IsLocallySquareIntegrable Y ℱ μ := by
  refine locally_iff_stopIndicator.2 ⟨hX.localSeq, hX.isLocalizingSequence_localSeq, fun n ↦ ?_⟩
  have hτ := hX.isLocalizingSequence_localSeq.isStoppingTime n
  exact IsSquareIntegrable.congr (hX.stopIndicator_localSeq n)
    (hY.stopIndicator (fun ω ↦ (hc ω).isRightContinuous) hτ)
    (isStable_iff_stopIndicator.1 ℱ.isStable_isCadlag Y hc _ hτ)
    (h.stopIndicator _).ae_eq_eval

variable [SigmaFiniteFiltration μ ℱ] {τ : Ω → WithTop ι}

/-- For a measure which is σ-finite on the filtration, the sum of two locally square-integrable
martingales is a locally square-integrable martingale. -/
protected theorem add (hX : IsLocallySquareIntegrable X ℱ μ)
    (hY : IsLocallySquareIntegrable Y ℱ μ) : IsLocallySquareIntegrable (X + Y) ℱ μ :=
  Locally.map₂ (ℱ.isStable_isSquareIntegrable μ) (ℱ.isStable_isSquareIntegrable μ) hX hY (· + ·)
    (add_zero 0) fun _ _ h h' ↦ h.add h'

/-- For a measure which is σ-finite on the filtration, the difference of two locally
square-integrable martingales is a locally square-integrable martingale. -/
protected theorem sub (hX : IsLocallySquareIntegrable X ℱ μ)
    (hY : IsLocallySquareIntegrable Y ℱ μ) : IsLocallySquareIntegrable (X - Y) ℱ μ := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- The process obtained from a locally square-integrable martingale by stopping it at `τ` and
replacing it by zero where `τ = ⊥` is a locally square-integrable martingale, for a measure which is
σ-finite on the filtration. -/
protected theorem stopIndicator (hX : IsLocallySquareIntegrable X ℱ μ) (hτ : IsStoppingTime ℱ τ) :
    IsLocallySquareIntegrable (stopIndicator τ X) ℱ μ :=
  isStable_iff_stopIndicator.1 (ℱ.isStable_isSquareIntegrable μ).locally X hX τ hτ

/-- A locally square-integrable martingale stopped at a stopping time is a locally square-integrable
martingale, for a measure which is σ-finite on the filtration. -/
protected theorem stoppedProcess (hX : IsLocallySquareIntegrable X ℱ μ)
    (hτ : IsStoppingTime ℱ τ) : IsLocallySquareIntegrable (stoppedProcess X τ) ℱ μ :=
  locally_iff_stopIndicator.2 ⟨hX.localSeq, hX.isLocalizingSequence_localSeq, fun n ↦ by
    simpa only [stopIndicator_eq_indicator', stoppedProcess_indicator_comm',
      stoppedProcess_stoppedProcess, inf_comm] using
      IsSquareIntegrable.stoppedProcess_of_sigmaFiniteFiltration (hX.stopIndicator_localSeq n) hτ⟩

end Stable

end IsLocallySquareIntegrable

/-- A process is a locally square-integrable martingale iff its negation is. -/
@[simp]
theorem isLocallySquareIntegrable_neg_iff [CompleteSpace E] :
    IsLocallySquareIntegrable (-X) ℱ μ ↔ IsLocallySquareIntegrable X ℱ μ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, .neg⟩

/-- **Gluing square-integrable martingales** (Métivier 24.4 (4°)). On a complete filtration, let `σ`
be a localizing sequence and `S` a process, null at `⊥` almost surely, such that each
`1_{σ n > ⊥} S^{σ n}` is indistinguishable from a square-integrable martingale `M n`. Then `S` is
indistinguishable from a locally square-integrable martingale `Y` which is strongly adapted, has
càdlàg paths and vanishes at `⊥`. No measurability or path regularity of `S` is assumed, and the
measure need not be finite. -/
theorem exists_isLocallySquareIntegrable_of_indist_stopIndicator [CompleteSpace E]
    [SecondCountableTopology ι] [ℱ.IsComplete μ] {S : ι → Ω → E} {σ : ℕ → Ω → WithTop ι}
    (hσ : IsLocalizingSequence ℱ σ μ) {M : ℕ → ι → Ω → E}
    (hM : ∀ n, IsSquareIntegrable (M n) ℱ μ) (hS : ∀ n, stopIndicator (σ n) S ≡ᵐ[μ] M n)
    (h0 : S ⊥ =ᵐ[μ] 0) :
    ∃ Y : ι → Ω → E, StronglyAdapted ℱ Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧ Y ⊥ = 0 ∧
      IsLocallySquareIntegrable Y ℱ μ ∧ S ≡ᵐ[μ] Y := by
  -- as `σ` is nondecreasing, every later `M m` stopped at `σ n` is `M n`
  have hcompat (n m : ℕ) (hnm : n ≤ m) : stopIndicator (σ n) (M m) ≡ᵐ[μ] M n := by
    filter_upwards [hS n, hS m, hσ.mono] with ω hn hm hmono t
    rw [← hn t, ← stopIndicator_stopIndicator_apply_of_le (hmono hnm) S t]
    exact stopIndicator_apply_congr rfl fun s _ ↦ (hm s).symm
  obtain ⟨X, hX, hXc, -, hXM⟩ := exists_stronglyAdapted_patch_stopIndicator (ℱ := ℱ) hσ.tendsto_top
    (fun n ↦ (hM n).martingale.stronglyAdapted) (fun n ↦ (hM n).isCadlag) hcompat
  have hSX : S ≡ᵐ[μ] X :=
    indist_of_stopIndicator hσ.tendsto_top fun n ↦ (hS n).trans (hXM n).symm
  -- subtract the initial value, which is almost surely zero, to vanish at `⊥` everywhere
  let Y : ι → Ω → E := fun t ω ↦ X t ω - X ⊥ ω
  have hY : StronglyAdapted ℱ Y := fun t ↦ (hX t).sub ((hX ⊥).mono (ℱ.mono bot_le))
  have hYc (ω : Ω) : IsCadlag (Y · ω) := (hXc ω).sub .const
  have hSY : S ≡ᵐ[μ] Y := by
    filter_upwards [hSX, h0] with ω hω hω0 t
    simp [Y, ← hω, hω0]
  refine ⟨Y, hY, hYc, funext fun ω ↦ sub_self _, locally_iff_stopIndicator.2 ⟨σ, hσ, fun n ↦ ?_⟩,
    hSY⟩
  have hστ := hσ.isStoppingTime n
  exact (hM n).congr (hY.stopIndicator (fun ω ↦ (hYc ω).isRightContinuous) hστ)
    (isStable_iff_stopIndicator.1 ℱ.isStable_isCadlag Y hYc _ hστ)
    ((hS n).symm.trans (hSY.stopIndicator _)).ae_eq_eval

end TauCeti

/-! ### Local martingales with controlled jumps -/

namespace ProbabilityTheory.IsLocalMartingale

open TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι mΩ} {X : ι → Ω → E}

/-- For a finite measure, a local martingale whose paths almost surely have no jumps is a locally
square-integrable martingale. Time is a second-countable conditionally complete linear order with a
least element and the order topology; when it is densely ordered, `TauCeti.HasNoJumps` is continuity
of the path. The filtration need be neither right-continuous nor complete. -/
theorem isLocallySquareIntegrable_of_hasNoJumps (hX : IsLocalMartingale X ℱ μ)
    (h : ∀ᵐ ω ∂μ, HasNoJumps (X · ω)) : IsLocallySquareIntegrable X ℱ μ := by
  -- Combine the localizations of the càdlàg martingale property and of boundedness.
  have hbdd : Locally (fun Y ↦ ∃ C : ℝ, ∀ᵐ ω ∂μ, ∀ t, ‖Y t ω‖ ≤ C) ℱ X μ := by
    obtain ⟨ρ, hρ, -, hle⟩ :=
      (isLocalMartingale_iff.1 hX).left.exists_isLocalizingSequence_bounded_martingale
        (h.mono fun _ hω ↦ hω.continuous) (h.mono fun _ hω ↦ hω.eq_of_covBy)
    exact locally_iff_stopIndicator.2 ⟨ρ, hρ, fun n ↦ ⟨_, hle.mono fun _ hω t ↦ (hω n t).2⟩⟩
  have hq := ℱ.isStable_exists_ae_norm_le (E := E) μ
  refine Locally.mono ?_ ((ℱ.isStable_martingale_isCadlag.locally_and_iff hq).2
    ⟨isLocalMartingale_iff.1 hX, hbdd⟩)
  rintro Y ⟨⟨hY, hc⟩, C, hC⟩
  exact hY.isSquareIntegrable_of_eLpNorm_le hc (memLp_const C).eLpNorm_ne_top fun t ↦
    eLpNorm_mono_ae_real (hY.integrable t).aestronglyMeasurable
      (forall_eventually_of_eventually_forall hC t)

variable [ℱ.IsRightContinuous]

/-- For a finite measure and a right-continuous filtration, a local martingale whose jumps are
almost surely bounded in norm by a random variable in `L²` is a locally square-integrable
martingale. Time is a second-countable conditionally complete linear order with a least element and
the order topology. The filtration need not be complete. -/
theorem isLocallySquareIntegrable_of_jump_le_memLp (hX : IsLocalMartingale X ℱ μ) {ξ : Ω → ℝ}
    (hξ : MemLp ξ 2 μ) (hjump : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω - leftLimProcess X t ω‖ ≤ ξ ω) :
    IsLocallySquareIntegrable X ℱ μ := by
  refine (ℱ.isStable_isSquareIntegrable μ).locally_induction' ?_
    (((ℱ.isStable_ae_norm_jump_le μ ξ).locally_and_iff_of_prop hjump).2
      (isLocalMartingale_iff.1 hX))
  rintro Y ⟨⟨hY, hc⟩, hYξ⟩
  -- `Y` is a càdlàg martingale: stop it at the infimum of the times where its norm exceeds `n`.
  have hσ : IsLocalizingSequence ℱ
      (fun (n : ℕ) ω ↦ Function.hittingAfter (fun t ↦ ‖Y t ω‖) (Ioi (n : ℝ)) ⊥) μ :=
    { isStoppingTime _ := Adapted.isStoppingTime_hittingAfter_of_isOpen_of_isRightContinuous
        (fun t ↦ (hY.stronglyMeasurable t).norm.measurable)
        (fun ω t ↦ ((hc ω).isRightContinuous t).norm) isOpen_Ioi ⊥
      tendsto_top := ae_of_all _ fun ω ↦ tendsto_nhds_top_mono'
        (((hc ω).continuous_comp continuous_norm).tendsto_hittingAfter_Ici
          tendsto_natCast_atTop_atTop ⊥)
        fun _ ↦ Function.hittingAfter_set_antitone _ ⊥ Ioi_subset_Ici_self
      mono := ae_of_all _ fun _ _ _ hij ↦
        Function.hittingAfter_set_antitone _ ⊥ (Ioi_subset_Ioi (Nat.cast_le.2 hij)) }
  refine locally_iff_stopIndicator.2 ⟨_, hσ, fun n ↦ ?_⟩
  obtain ⟨hM, hMc⟩ := isStable_iff_stopIndicator.1 ℱ.isStable_martingale_isCadlag Y ⟨hY, hc⟩ _
    (hσ.isStoppingTime n)
  refine hM.isSquareIntegrable_of_eLpNorm_le hMc ((memLp_const (n : ℝ)).add hξ).eLpNorm_ne_top
    fun t ↦ eLpNorm_mono_ae_real (hM.integrable t).aestronglyMeasurable ?_
  filter_upwards [hYξ] with ω hω
  exact norm_stopIndicator_le_add_norm_jump (fun r _ ↦ (hc ω).tendsto_nhdsLT r) n.cast_nonneg
    (fun s hs ↦ not_lt.1 (Function.notMem_of_lt_hittingAfter bot_le hs)) t |>.trans <|
      add_le_add_right (hω _) _

/-- For a finite measure and a right-continuous filtration, a local martingale whose jumps are
almost surely bounded in norm by a constant is a locally square-integrable martingale. Time is a
second-countable conditionally complete linear order with a least element and the order topology.
The filtration need not be complete. -/
theorem isLocallySquareIntegrable_of_jump_le (hX : IsLocalMartingale X ℱ μ) {C : ℝ}
    (hjump : ∀ᵐ ω ∂μ, ∀ t, ‖X t ω - leftLimProcess X t ω‖ ≤ C) :
    IsLocallySquareIntegrable X ℱ μ :=
  hX.isLocallySquareIntegrable_of_jump_le_memLp (memLp_const C) hjump

end ProbabilityTheory.IsLocalMartingale
