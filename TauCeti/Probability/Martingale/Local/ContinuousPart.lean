/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.SquareIntegrable
public import TauCeti.Probability.Martingale.SquareIntegrable.Continuous.Part
import TauCeti.Probability.Martingale.SquareIntegrable.Continuous.Stopping
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.LocalProperty.Path
import TauCeti.Probability.Process.Patching

/-!
# The continuous martingale part of a locally square-integrable martingale

Let `E` be a Hilbert space, `P` a finite measure and `𝓕` a filtration containing the null sets. A
square-integrable martingale has a continuous part `TauCeti.continuousPart`, an orthogonal
projection. A locally square-integrable martingale `M` need not be in `ℳ²(E)`, but its continuous
part is still defined, by localization: it is a strongly adapted càdlàg process `Y` such that, for
every stopping time `τ` for which `N = 1_{τ > ⊥} (M - M_⊥)^τ` is square integrable,
`1_{τ > ⊥} Y^τ` is indistinguishable from `1_{τ > ⊥} (Nᶜ)^τ`. It exists, is unique up to
indistinguishability, is itself locally square integrable, almost surely has no jumps and vanishes
at the initial time. It is the part `Mᶜ` that enters the quadratic variation of a semimartingale.

Existence uses that the continuous part commutes with stopping. Along a localizing sequence `τ n`
for `M - M_⊥`, the continuous parts of the stopped processes are therefore compatible, and they can
be glued into one process.

The time index is a second-countable linear order with a least element and the order topology, and
jumps are understood in the sense of `TauCeti.HasNoJumps`. In particular, in discrete time the
continuous part is `0`.

## Main definitions

* `TauCeti.IsLocalContinuousPart M Y 𝓕 P`: `Y` is a continuous martingale part of `M`.
* `TauCeti.localContinuousPart M 𝓕 P`: a chosen continuous martingale part of `M` if there is one,
  and `0` otherwise.

## Main statements

* `TauCeti.isLocalContinuousPart_of_forall_stopIndicator`: it suffices to check the defining
  property along stopping times tending to `⊤`.
* `TauCeti.IsLocallySquareIntegrable.exists_isLocalContinuousPart` and
  `TauCeti.IsLocalContinuousPart.indistinguishable`: existence and uniqueness.
* `TauCeti.IsLocalContinuousPart.isLocallySquareIntegrable`, `.ae_hasNoJumps`, `.ae_bot_eq_zero`,
  `.indist_zero`: properties of the continuous part.
* `TauCeti.IsLocalContinuousPart.stopIndicator`: compatibility with stopping.
* `TauCeti.IsAESquareIntegrable.isLocalContinuousPart_continuousPart_sub_bot`: for `M ∈ ℳ²(E)`,
  the orthogonal projection of `M - M_⊥` is a continuous martingale part of `M`, and so is `Mᶜ` if
  `M_⊥ = 0` (`TauCeti.IsAESquareIntegrable.isLocalContinuousPart_continuousPart`).

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §23.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VII.

## Provenance

The definitions of `IsLocalContinuousPart` and `localContinuousPart`, the statements about their
existence, uniqueness, properties and stopping, and the plan of the existence proof (gluing the
continuous parts along a localizing sequence) are those of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/LocalQuadVariation.lean` by Rémy Degenne. No code was copied.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology

namespace TauCeti

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure P]
  [𝓕.IsComplete P] {M Y Y' : ι → Ω → E} {σ : Ω → WithTop ι}

/-- `Y` is a **continuous martingale part** of `M`: a strongly adapted process with càdlàg paths
such that, for every stopping time `τ` for which `N = 1_{τ > ⊥} (M - M ⊥)^τ` is a square-integrable
martingale, `1_{τ > ⊥} Y^τ` is indistinguishable from `1_{τ > ⊥} (Nᶜ)^τ`, where `Nᶜ` is the
continuous part of `N`. For a locally square-integrable martingale `M` there are such stopping
times increasing to `⊤`, and then the condition determines `Y` up to indistinguishability. For other
processes `M` it may be satisfied by many `Y`. -/
structure IsLocalContinuousPart (M Y : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsComplete P] : Prop where
  /-- The continuous part is strongly adapted. -/
  stronglyAdapted : StronglyAdapted 𝓕 Y
  /-- Every path of the continuous part is right-continuous with left limits. -/
  isCadlag : ∀ ω, IsCadlag (Y · ω)
  /-- After stopping, the continuous part is the continuous part of the stopped martingale. -/
  stopIndicator_indist : ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ →
    IsSquareIntegrable (stopIndicator τ (M - fun _ ↦ M ⊥)) 𝓕 P →
    stopIndicator τ Y ≡ᵐ[P]
      stopIndicator τ (continuousPart (stopIndicator τ (M - fun _ ↦ M ⊥)) 𝓕 P)

/-- To show that `Y` is a continuous martingale part of `M`, it suffices to check the defining
property along stopping times `τ n` tending almost surely to `⊤`, for which the processes
`N n = 1_{τ n > ⊥} (M - M ⊥)^{τ n}` are square integrable:
`1_{τ n > ⊥} Y^{τ n}` is indistinguishable from the continuous part of `N n`. -/
theorem isLocalContinuousPart_of_forall_stopIndicator (hY : StronglyAdapted 𝓕 Y)
    (hc : ∀ ω, IsCadlag (Y · ω)) {τ : ℕ → Ω → WithTop ι} (hτ : ∀ n, IsStoppingTime 𝓕 (τ n))
    (htop : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    (hM : ∀ n, IsSquareIntegrable (stopIndicator (τ n) (M - fun _ ↦ M ⊥)) 𝓕 P)
    (h : ∀ n, stopIndicator (τ n) Y ≡ᵐ[P]
      continuousPart (stopIndicator (τ n) (M - fun _ ↦ M ⊥)) 𝓕 P) :
    IsLocalContinuousPart M Y 𝓕 P := by
  refine ⟨hY, hc, fun σ hσ hMσ ↦ ?_⟩
  have key : stopIndicator σ Y ≡ᵐ[P]
      continuousPart (stopIndicator σ (M - fun _ ↦ M ⊥)) 𝓕 P := by
    refine indist_of_stopIndicator htop fun n ↦ ?_
    rw [stopIndicator_comm]
    refine ((h n).stopIndicator σ).trans <|
      (continuousPart_stopIndicator (hM n).isAESquareIntegrable hσ).symm.trans ?_
    rw [stopIndicator_comm]
    exact continuousPart_stopIndicator hMσ.isAESquareIntegrable (hτ n)
  simpa only [stopIndicator_stopIndicator, inf_idem] using key.stopIndicator σ

namespace IsLocalContinuousPart

/-- The defining property of a continuous martingale part, without the redundant stopping of the
right-hand side. -/
theorem stopIndicator_indist_continuousPart (hY : IsLocalContinuousPart M Y 𝓕 P)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ)
    (hM : IsSquareIntegrable (stopIndicator τ (M - fun _ ↦ M ⊥)) 𝓕 P) :
    stopIndicator τ Y ≡ᵐ[P] continuousPart (stopIndicator τ (M - fun _ ↦ M ⊥)) 𝓕 P := by
  refine (hY.stopIndicator_indist τ hτ hM).trans <|
    (continuousPart_stopIndicator hM.isAESquareIntegrable hτ).symm.trans ?_
  rw [stopIndicator_stopIndicator, inf_idem]

/-- **Uniqueness of the continuous martingale part** of a locally square-integrable martingale. -/
theorem indistinguishable (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hY' : IsLocalContinuousPart M Y' 𝓕 P) (hM : IsLocallySquareIntegrable M 𝓕 P) :
    Y ≡ᵐ[P] Y' := by
  have hL := isLocallySquareIntegrable_iff.1 hM.sub_bot
  have h := hL.isLocalizingSequence_localSeq
  refine indist_of_stopIndicator h.tendsto_top fun n ↦ ?_
  have hn := hL.stopIndicator_localSeq n
  exact (hY.stopIndicator_indist_continuousPart (h.isStoppingTime n) hn).trans
    (hY'.stopIndicator_indist_continuousPart (h.isStoppingTime n) hn).symm

/-- A continuous martingale part of a locally square-integrable martingale is a locally
square-integrable martingale. -/
theorem isLocallySquareIntegrable (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hM : IsLocallySquareIntegrable M 𝓕 P) : IsLocallySquareIntegrable Y 𝓕 P := by
  have hL := isLocallySquareIntegrable_iff.1 hM.sub_bot
  have h := hL.isLocalizingSequence_localSeq
  refine isLocallySquareIntegrable_iff.2 <| locally_iff_stopIndicator.2 ⟨_, h, fun n ↦ ?_⟩
  have hn := hY.stopIndicator_indist_continuousPart (h.isStoppingTime n)
    (hL.stopIndicator_localSeq n)
  exact ((isSquareIntegrable_continuousPart _ 𝓕 P).isAESquareIntegrable.congr
    hn.symm).isSquareIntegrable
    (hY.stronglyAdapted.stopIndicator (fun ω ↦ (hY.isCadlag ω).isRightContinuous)
      (h.isStoppingTime n))
    (isStable_iff_stopIndicator.1 𝓕.isStable_isCadlag Y hY.isCadlag _ (h.isStoppingTime n))

/-- The paths of a continuous martingale part of a locally square-integrable martingale almost
surely have no jumps. -/
theorem ae_hasNoJumps (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hM : IsLocallySquareIntegrable M 𝓕 P) : ∀ᵐ ω ∂P, HasNoJumps (Y · ω) := by
  have hL := isLocallySquareIntegrable_iff.1 hM.sub_bot
  have h := hL.isLocalizingSequence_localSeq
  have hn : ∀ᵐ ω ∂P, ∀ n, HasNoJumps (stopIndicator (hL.localSeq n) Y · ω) := by
    refine ae_all_iff.2 fun n ↦ ?_
    filter_upwards [hY.stopIndicator_indist_continuousPart (h.isStoppingTime n)
      (hL.stopIndicator_localSeq n),
      ae_hasNoJumps_continuousPart (stopIndicator (hL.localSeq n) (M - fun _ ↦ M ⊥)) 𝓕 P]
      with ω heq hj
    simpa only [heq] using hj
  filter_upwards [hn, h.tendsto_top] with ω hj htop
  -- Near any time, the path of `Y` coincides with that of one of the stopped processes.
  have key (t : ι) : ∃ n, (t : WithTop ι) < hL.localSeq n ω :=
    (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  refine ⟨continuous_iff_continuousAt.2 fun t ↦ ?_, fun s t hst ↦ ?_⟩
  · obtain ⟨n, hn⟩ := key t
    refine (hj n).continuous.continuousAt.congr ?_
    filter_upwards [(isOpen_lt WithTop.continuous_coe continuous_const).mem_nhds hn] with s hs
    exact stopIndicator_apply_of_lt hs
  · obtain ⟨n, hn⟩ := key t
    rw [← stopIndicator_apply_of_lt (X := Y) hn,
      ← stopIndicator_apply_of_lt (X := Y) ((WithTop.coe_lt_coe.2 hst.lt).trans hn)]
    exact (hj n).eq_of_covBy hst

/-- A continuous martingale part of a locally square-integrable martingale vanishes at the initial
time, almost surely. -/
theorem ae_bot_eq_zero (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hM : IsLocallySquareIntegrable M 𝓕 P) : Y ⊥ =ᵐ[P] 0 := by
  have hL := isLocallySquareIntegrable_iff.1 hM.sub_bot
  have h := hL.isLocalizingSequence_localSeq
  have hn : ∀ᵐ ω ∂P, ∀ n, ⊥ < hL.localSeq n ω → Y ⊥ ω = 0 := by
    refine ae_all_iff.2 fun n ↦ ?_
    have hMn := hL.stopIndicator_localSeq n
    filter_upwards [hY.stopIndicator_indist_continuousPart (h.isStoppingTime n) hMn,
      hMn.isAESquareIntegrable.continuousPart_bot_ae_eq] with ω heq hbot hpos
    rw [← stopIndicator_apply_of_lt (X := Y) (t := ⊥) hpos, heq ⊥, hbot]
    simp
  filter_upwards [hn, h.tendsto_top] with ω hω htop
  obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top ⊥))).exists
  exact hω n hn

/-- On a time set in which every time is finitely many successors away from the initial time, such
as `ℕ`, a continuous martingale part of a locally square-integrable martingale is `0`. -/
theorem indist_zero [SuccOrder ι] [IsSuccArchimedean ι] (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hM : IsLocallySquareIntegrable M 𝓕 P) : Y ≡ᵐ[P] 0 := by
  filter_upwards [hY.ae_hasNoJumps hM, hY.ae_bot_eq_zero hM] with ω hj h0 t
  rw [hasNoJumps_iff_forall_eq.1 hj t ⊥, h0]
  rfl

/-- **Continuous martingale parts commute with stopping**: if `Y` is a continuous martingale part of
`M` and `σ` is a stopping time, then `1_{σ > ⊥} Y^σ` is a continuous martingale part of
`1_{σ > ⊥} M^σ`. -/
protected theorem stopIndicator (hY : IsLocalContinuousPart M Y 𝓕 P) (hσ : IsStoppingTime 𝓕 σ) :
    IsLocalContinuousPart (MeasureTheory.stopIndicator σ M) (MeasureTheory.stopIndicator σ Y)
      𝓕 P := by
  refine ⟨hY.stronglyAdapted.stopIndicator (fun ω ↦ (hY.isCadlag ω).isRightContinuous) hσ,
    isStable_iff_stopIndicator.1 𝓕.isStable_isCadlag Y hY.isCadlag _ hσ, fun τ hτ hN ↦ ?_⟩
  -- The defining property of `Y`, applied at the stopping time `τ ⊓ σ`.
  have hstop : MeasureTheory.stopIndicator τ (MeasureTheory.stopIndicator σ M -
        fun _ ↦ MeasureTheory.stopIndicator σ M ⊥) =
      MeasureTheory.stopIndicator (τ ⊓ σ) (M - fun _ ↦ M ⊥) := by
    rw [← stopIndicator_sub_bot, stopIndicator_stopIndicator]
  rw [hstop] at hN ⊢
  rw [stopIndicator_stopIndicator]
  have hC := continuousPart_stopIndicator hN.isAESquareIntegrable
    (show IsStoppingTime 𝓕 (τ ⊓ σ) from hτ.min hσ)
  rw [stopIndicator_stopIndicator, inf_idem] at hC
  have hC' := (hC.stopIndicator τ).symm
  rw [stopIndicator_stopIndicator, ← inf_assoc, inf_idem] at hC'
  exact (hY.stopIndicator_indist (τ ⊓ σ) (hτ.min hσ) hN).trans hC'

end IsLocalContinuousPart

/-- **Existence of the continuous martingale part** of a locally square-integrable martingale. -/
theorem IsLocallySquareIntegrable.exists_isLocalContinuousPart
    (hM : IsLocallySquareIntegrable M 𝓕 P) : ∃ Y, IsLocalContinuousPart M Y 𝓕 P := by
  have hL := isLocallySquareIntegrable_iff.1 hM.sub_bot
  have h := hL.isLocalizingSequence_localSeq
  set τ := hL.localSeq
  have hN (n : ℕ) : IsSquareIntegrable (stopIndicator (τ n) (M - fun _ ↦ M ⊥)) 𝓕 P :=
    hL.stopIndicator_localSeq n
  have hC (n : ℕ) := isSquareIntegrable_continuousPart
    (stopIndicator (τ n) (M - fun _ ↦ M ⊥)) 𝓕 P
  -- The continuous parts of the stopped processes are compatible along `τ`.
  have hcompat (n m : ℕ) (hnm : n ≤ m) :
      stopIndicator (τ n) (continuousPart (stopIndicator (τ m) (M - fun _ ↦ M ⊥)) 𝓕 P) ≡ᵐ[P]
        continuousPart (stopIndicator (τ n) (M - fun _ ↦ M ⊥)) 𝓕 P := by
    have heq : stopIndicator (τ n) (stopIndicator (τ m) (M - fun _ ↦ M ⊥)) ≡ᵐ[P]
        stopIndicator (τ n) (M - fun _ ↦ M ⊥) := by
      rw [stopIndicator_stopIndicator]
      filter_upwards [h.mono] with ω hω t
      exact stopIndicator_apply_congr (inf_eq_left.2 (hω hnm)) fun _ _ ↦ rfl
    rw [← continuousPart_congr heq]
    exact (continuousPart_stopIndicator (hN m).isAESquareIntegrable (h.isStoppingTime n)).symm
  obtain ⟨Y, hY, hc, -, hstop⟩ := exists_stronglyAdapted_patch_stopIndicator (ℱ := 𝓕) h.tendsto_top
    (fun n ↦ (hC n).martingale.stronglyAdapted) (fun n ↦ (hC n).isCadlag) hcompat
  exact ⟨Y, isLocalContinuousPart_of_forall_stopIndicator hY hc h.isStoppingTime h.tendsto_top
    hN hstop⟩

open scoped Classical in
/-- The continuous martingale part `Mᶜ` of `M`, for a finite measure and a filtration containing the
null sets: a process `Y` with `TauCeti.IsLocalContinuousPart M Y 𝓕 P` if there is one, and `0`
otherwise. For a locally square-integrable martingale `M` there is one, unique up to
indistinguishability. For other processes `M` the value carries no information. -/
def localContinuousPart (M : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    [𝓕.IsComplete P] : ι → Ω → E :=
  if h : ∃ Y, IsLocalContinuousPart M Y 𝓕 P then h.choose else 0

/-- The process `localContinuousPart M 𝓕 P` is a continuous martingale part of a locally
square-integrable martingale `M`. -/
theorem IsLocallySquareIntegrable.isLocalContinuousPart_localContinuousPart
    (hM : IsLocallySquareIntegrable M 𝓕 P) :
    IsLocalContinuousPart M (localContinuousPart M 𝓕 P) 𝓕 P := by
  have h := hM.exists_isLocalContinuousPart
  rw [localContinuousPart, dite_eq_left h]
  exact h.choose_spec

/-- A continuous martingale part of a locally square-integrable martingale `M` is indistinguishable
from `localContinuousPart M 𝓕 P`. -/
theorem IsLocalContinuousPart.indist_localContinuousPart (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hM : IsLocallySquareIntegrable M 𝓕 P) : Y ≡ᵐ[P] localContinuousPart M 𝓕 P :=
  hY.indistinguishable hM.isLocalContinuousPart_localContinuousPart hM

/-- The process `localContinuousPart M 𝓕 P` is strongly adapted, for every `M`. -/
theorem stronglyAdapted_localContinuousPart (M : ι → Ω → E) :
    StronglyAdapted 𝓕 (localContinuousPart M 𝓕 P) := by
  rw [localContinuousPart]
  split_ifs with h
  exacts [h.choose_spec.stronglyAdapted, fun _ ↦ stronglyMeasurable_zero]

/-- Every path of `localContinuousPart M 𝓕 P` is càdlàg, for every `M`. -/
theorem isCadlag_localContinuousPart (M : ι → Ω → E) (ω : Ω) :
    IsCadlag (localContinuousPart M 𝓕 P · ω) := by
  rw [localContinuousPart]
  split_ifs with h
  exacts [h.choose_spec.isCadlag ω, .const]

/-- For a square-integrable martingale `M`, the orthogonal projection of `M - M ⊥` onto the
martingales without jumps is a continuous martingale part of `M`. -/
theorem IsAESquareIntegrable.isLocalContinuousPart_continuousPart_sub_bot
    (hM : IsAESquareIntegrable M 𝓕 P) :
    IsLocalContinuousPart M (continuousPart (M - fun _ ↦ M ⊥) 𝓕 P) 𝓕 P := by
  have hC := isSquareIntegrable_continuousPart (M - fun _ ↦ M ⊥) 𝓕 P
  refine ⟨hC.martingale.stronglyAdapted, hC.isCadlag, fun τ hτ _ ↦ ?_⟩
  refine Indistinguishable.symm ?_
  simpa only [stopIndicator_stopIndicator, inf_idem] using
    (continuousPart_stopIndicator (hM.sub hM.const_bot) hτ).stopIndicator τ

/-- For a square-integrable martingale `M` which almost surely vanishes at the initial time, the
orthogonal projection `Mᶜ` of `M` onto the martingales without jumps is a continuous martingale part
of `M`. -/
theorem IsAESquareIntegrable.isLocalContinuousPart_continuousPart (hM : IsAESquareIntegrable M 𝓕 P)
    (h0 : M ⊥ =ᵐ[P] 0) : IsLocalContinuousPart M (continuousPart M 𝓕 P) 𝓕 P := by
  have heq : M - (fun _ ↦ M ⊥) ≡ᵐ[P] M := by
    filter_upwards [h0] with ω hω t
    simp [hω]
  exact continuousPart_congr (𝓕 := 𝓕) heq ▸ hM.isLocalContinuousPart_continuousPart_sub_bot

end TauCeti
