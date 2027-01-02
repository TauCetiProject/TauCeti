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
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Order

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
These results only need `M - M_⊥` to be a locally square-integrable martingale, which
`TauCeti.IsLocallySquareIntegrable.sub_bot` provides for `M ∈ ℳ²_loc(E)`.

Existence uses that the continuous part commutes with stopping. Along a localizing sequence `τ n`
for `M - M_⊥`, the continuous parts of the stopped processes are therefore compatible, and they can
be glued into one process.

The time index is a second-countable linear order with a least element and the order topology, and
jumps are understood in the sense of `TauCeti.HasNoJumps`. In particular, on `ℕ`, or more generally
when every time is finitely many successors away from `⊥`, the continuous part is
indistinguishable from `0`.

## Main definitions

* `TauCeti.IsLocalContinuousPart M Y 𝓕 P`: `Y` is a continuous martingale part of `M`.
* `TauCeti.localContinuousPart M 𝓕 P`: a chosen continuous martingale part of `M` if there is one,
  and `0` otherwise.

## Main statements

* `MeasureTheory.StronglyAdapted.isLocalContinuousPart_of_forall_stopIndicator`: for a strongly
  adapted process with càdlàg paths, it suffices to check the defining property along stopping
  times tending to `⊤` whose stages are indistinguishable from square-integrable martingales.
* `TauCeti.IsLocallySquareIntegrable.exists_isLocalContinuousPart` and
  `TauCeti.IsLocalContinuousPart.indistinguishable`: existence and uniqueness.
* `TauCeti.IsLocalContinuousPart.isLocallySquareIntegrable`, `.ae_hasNoJumps`, `.ae_bot_eq_zero`,
  `.indist_zero`: properties of the continuous part.
* `TauCeti.IsLocalContinuousPart.stopIndicator`: compatibility with stopping.
* `TauCeti.IsLocalContinuousPart.congr_left`, `.congr_right`,
  `TauCeti.isLocalContinuousPart_sub_bot_iff` and `TauCeti.localContinuousPart_congr`: invariance
  under indistinguishability and under subtracting the initial value.
* `TauCeti.IsLocalContinuousPart.add`, `.const_smul`, `.neg`, `.sub`: linearity.
* `MeasureTheory.StronglyAdapted.isLocalContinuousPart_self`: a process without jumps which
  vanishes at `⊥` is its own continuous martingale part.
* `TauCeti.IsAESquareIntegrable.isLocalContinuousPart_continuousPart_sub_bot`: for
  `M - M_⊥ ∈ ℳ²(E)`, the orthogonal projection of `M - M_⊥` is a continuous martingale part of `M`,
  and `Mᶜ` is one if `M ∈ ℳ²(E)` and `M_⊥ = 0`
  (`TauCeti.IsAESquareIntegrable.isLocalContinuousPart_continuousPart`).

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
  [𝓕.IsComplete P] {M M' Y Y' : ι → Ω → E} {σ : Ω → WithTop ι}

/-- `Y` is a **continuous martingale part** of `M`: a strongly adapted process with càdlàg paths
such that, for every stopping time `τ` for which `N = 1_{τ > ⊥} (M - M ⊥)^τ` is a square-integrable
martingale, `1_{τ > ⊥} Y^τ` is indistinguishable from `1_{τ > ⊥} (Nᶜ)^τ`, where `Nᶜ` is the
continuous part of `N`. If `M - M ⊥` is a locally square-integrable martingale, as for every locally
square-integrable martingale `M`, there are such stopping times increasing to `⊤`, and then the
condition determines `Y` up to indistinguishability. For other processes `M` it may be satisfied by
many `Y`. -/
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

/-- To show that a strongly adapted process `Y` with càdlàg paths is a continuous martingale part of
`M`, it suffices to check the defining property along stopping times `τ n` tending almost surely to
`⊤`, for which each process `N n = 1_{τ n > ⊥} (M - M ⊥)^{τ n}` is indistinguishable from a
square-integrable martingale: `1_{τ n > ⊥} Y^{τ n}` is indistinguishable from the continuous part of
`N n`. -/
theorem _root_.MeasureTheory.StronglyAdapted.isLocalContinuousPart_of_forall_stopIndicator
    (hY : StronglyAdapted 𝓕 Y)
    (hc : ∀ ω, IsCadlag (Y · ω)) {τ : ℕ → Ω → WithTop ι} (hτ : ∀ n, IsStoppingTime 𝓕 (τ n))
    (htop : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    (hM : ∀ n, IsAESquareIntegrable (stopIndicator (τ n) (M - fun _ ↦ M ⊥)) 𝓕 P)
    (h : ∀ n, stopIndicator (τ n) Y ≡ᵐ[P]
      continuousPart (stopIndicator (τ n) (M - fun _ ↦ M ⊥)) 𝓕 P) :
    IsLocalContinuousPart M Y 𝓕 P := by
  refine ⟨hY, hc, fun σ hσ hMσ ↦ ?_⟩
  have key : stopIndicator σ Y ≡ᵐ[P]
      continuousPart (stopIndicator σ (M - fun _ ↦ M ⊥)) 𝓕 P := by
    refine indist_of_stopIndicator htop fun n ↦ ?_
    rw [stopIndicator_comm]
    refine ((h n).stopIndicator σ).trans <|
      (continuousPart_stopIndicator (hM n) hσ).symm.trans ?_
    rw [stopIndicator_comm]
    exact continuousPart_stopIndicator hMσ.isAESquareIntegrable (hτ n)
  simpa only [stopIndicator_stopIndicator, inf_idem] using key.stopIndicator σ

/-- A strongly adapted process with càdlàg paths which almost surely has no jumps and vanishes at
the initial time is its own continuous martingale part. -/
theorem _root_.MeasureTheory.StronglyAdapted.isLocalContinuousPart_self
    (hM : StronglyAdapted 𝓕 M) (hc : ∀ ω, IsCadlag (M · ω))
    (hj : ∀ᵐ ω ∂P, HasNoJumps (M · ω)) (h0 : M ⊥ =ᵐ[P] 0) : IsLocalContinuousPart M M 𝓕 P := by
  refine ⟨hM, hc, fun τ _ hN ↦ ?_⟩
  have heq : M - (fun _ ↦ M ⊥) ≡ᵐ[P] M := by
    filter_upwards [h0] with ω hω t
    simp [hω]
  have hNj : ∀ᵐ ω ∂P, HasNoJumps (stopIndicator τ (M - fun _ ↦ M ⊥) · ω) := by
    refine (heq.stopIndicator τ).ae_hasNoJumps_congr.2 ?_
    filter_upwards [hj] with ω hω using hω.stopIndicator τ
  have h := (hN.isAESquareIntegrable.indist_continuousPart_self hNj).stopIndicator τ
  rw [stopIndicator_stopIndicator, inf_idem] at h
  exact (heq.stopIndicator τ).symm.trans h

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

/-- **Uniqueness of the continuous martingale part** of `M`, when `M - M ⊥` is a locally
square-integrable martingale. -/
theorem indistinguishable (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hY' : IsLocalContinuousPart M Y' 𝓕 P)
    (hM : IsLocallySquareIntegrable (M - fun _ ↦ M ⊥) 𝓕 P) : Y ≡ᵐ[P] Y' := by
  have hL := isLocallySquareIntegrable_iff.1 hM
  have h := hL.isLocalizingSequence_localSeq
  refine indist_of_stopIndicator h.tendsto_top fun n ↦ ?_
  have hn := hL.stopIndicator_localSeq n
  exact (hY.stopIndicator_indist_continuousPart (h.isStoppingTime n) hn).trans
    (hY'.stopIndicator_indist_continuousPart (h.isStoppingTime n) hn).symm

/-- If `M - M ⊥` is a locally square-integrable martingale, then so is every continuous martingale
part of `M`. -/
theorem isLocallySquareIntegrable (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hM : IsLocallySquareIntegrable (M - fun _ ↦ M ⊥) 𝓕 P) :
    IsLocallySquareIntegrable Y 𝓕 P := by
  have hL := isLocallySquareIntegrable_iff.1 hM
  have h := hL.isLocalizingSequence_localSeq
  refine isLocallySquareIntegrable_iff.2 <| locally_iff_stopIndicator.2 ⟨_, h, fun n ↦ ?_⟩
  have hn := hY.stopIndicator_indist_continuousPart (h.isStoppingTime n)
    (hL.stopIndicator_localSeq n)
  exact ((isSquareIntegrable_continuousPart _ 𝓕 P).isAESquareIntegrable.congr
    hn.symm).isSquareIntegrable
    (hY.stronglyAdapted.stopIndicator (fun ω ↦ (hY.isCadlag ω).isRightContinuous)
      (h.isStoppingTime n))
    (isStable_iff_stopIndicator.1 𝓕.isStable_isCadlag Y hY.isCadlag _ (h.isStoppingTime n))

/-- If `M - M ⊥` is a locally square-integrable martingale, the paths of a continuous martingale
part of `M` almost surely have no jumps. -/
theorem ae_hasNoJumps (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hM : IsLocallySquareIntegrable (M - fun _ ↦ M ⊥) 𝓕 P) : ∀ᵐ ω ∂P, HasNoJumps (Y · ω) := by
  have hL := isLocallySquareIntegrable_iff.1 hM
  have h := hL.isLocalizingSequence_localSeq
  have hn : ∀ᵐ ω ∂P, ∀ n, HasNoJumps (stopIndicator (hL.localSeq n) Y · ω) :=
    ae_all_iff.2 fun n ↦ (hY.stopIndicator_indist_continuousPart (h.isStoppingTime n)
      (hL.stopIndicator_localSeq n)).ae_hasNoJumps_congr.2 (ae_hasNoJumps_continuousPart _ 𝓕 P)
  filter_upwards [hn,
    h.toIsPreLocalizingSequence.ae_eventually_eqOn_stopIndicator (X := Y)] with ω hj heq
  -- The stopped paths are eventually equal to the path of `Y` on every `Iic T`.
  refine (tendstoLocallyUniformly_of_forall_tendstoUniformlyOn_Iic fun T u hu ↦
    (heq T).mono fun n hT t ht ↦ ?_).hasNoJumps (Frequently.of_forall hj)
  simpa only [hT ht] using refl_mem_uniformity hu

/-- If `M - M ⊥` is a locally square-integrable martingale, a continuous martingale part of `M`
vanishes at the initial time, almost surely. -/
theorem ae_bot_eq_zero (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hM : IsLocallySquareIntegrable (M - fun _ ↦ M ⊥) 𝓕 P) : Y ⊥ =ᵐ[P] 0 := by
  have hL := isLocallySquareIntegrable_iff.1 hM
  have h := hL.isLocalizingSequence_localSeq
  refine ((locally_ae_bot_eq_zero_and_iff (p := fun _ ↦ True)).1 <| locally_iff_stopIndicator.2
    ⟨_, h, fun n ↦ ⟨trivial, ?_⟩⟩).2
  have hMn := hL.stopIndicator_localSeq n
  filter_upwards [hY.stopIndicator_indist_continuousPart (h.isStoppingTime n) hMn,
    hMn.isAESquareIntegrable.continuousPart_bot_ae_eq] with ω heq hbot
  rw [heq ⊥, hbot]
  simp

/-- On a time set in which every time is finitely many successors away from the initial time, such
as `ℕ`, a continuous martingale part of `M` is indistinguishable from `0`, when `M - M ⊥` is a
locally square-integrable martingale. -/
theorem indist_zero [SuccOrder ι] [IsSuccArchimedean ι] (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hM : IsLocallySquareIntegrable (M - fun _ ↦ M ⊥) 𝓕 P) : Y ≡ᵐ[P] 0 := by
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
  have h := (hY.stopIndicator_indist_continuousPart (τ := τ ⊓ σ) (hτ.min hσ) hN).stopIndicator τ
  rwa [stopIndicator_stopIndicator, ← inf_assoc, inf_idem] at h

/-- A strongly adapted process with càdlàg paths which is indistinguishable from a continuous
martingale part of `M` is also one. -/
theorem congr_right (hY : IsLocalContinuousPart M Y 𝓕 P) (hY' : StronglyAdapted 𝓕 Y')
    (hc : ∀ ω, IsCadlag (Y' · ω)) (h : Y ≡ᵐ[P] Y') : IsLocalContinuousPart M Y' 𝓕 P :=
  ⟨hY', hc, fun τ hτ hN ↦ (h.symm.stopIndicator τ).trans (hY.stopIndicator_indist τ hτ hN)⟩

/-- A continuous martingale part of `M` is also one of every process indistinguishable from
`M`. -/
theorem congr_left (hY : IsLocalContinuousPart M Y 𝓕 P) (h : M ≡ᵐ[P] M') :
    IsLocalContinuousPart M' Y 𝓕 P := by
  classical
  refine ⟨hY.stronglyAdapted, hY.isCadlag, fun τ hτ hN ↦ ?_⟩
  -- Replace `τ` by `⊥` on the null event where the paths of `M` and `M'` differ.
  let G : Set Ω := {ω | ∀ t, M t ω = M' t ω}
  have hG : MeasurableSet[𝓕 ⊥] G :=
    Filtration.IsComplete.measurableSet_of_ae_eq MeasurableSet.univ (eventuallyEqSet_univ.2 h)
  let σ := G.piecewise τ fun _ ↦ ⊥
  have hστ : ∀ᵐ ω ∂P, σ ω = τ ω := h.mono fun ω hω ↦ Set.piecewise_eq_of_mem _ _ _ hω
  have hσ : IsStoppingTime 𝓕 σ := hτ.congr_ae hστ
  have hstop (X : ι → Ω → E) : stopIndicator σ X ≡ᵐ[P] stopIndicator τ X :=
    hστ.mono fun ω hω _ ↦ stopIndicator_apply_congr hω fun _ _ ↦ rfl
  have heq : stopIndicator σ (M - fun _ ↦ M ⊥) =
      fun t ↦ G.indicator (stopIndicator τ (M' - fun _ ↦ M' ⊥) t) := by
    ext t ω
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω]
      exact stopIndicator_apply_congr (Set.piecewise_eq_of_mem _ _ _ hω) fun s _ ↦ by
        simp [hω _]
    · have hbot : σ ω = ⊥ := Set.piecewise_eq_of_notMem _ _ _ hω
      rw [Set.indicator_of_notMem hω, stopIndicator_apply_of_eq_bot hbot]
  have hind : stopIndicator σ (M - fun _ ↦ M ⊥) ≡ᵐ[P] stopIndicator τ (M' - fun _ ↦ M' ⊥) := by
    filter_upwards [h, hστ] with ω hω hσω t
    exact stopIndicator_apply_congr hσω fun s _ ↦ by simp [hω]
  have hσN : IsSquareIntegrable (stopIndicator σ (M - fun _ ↦ M ⊥)) 𝓕 P := by
    refine hN.congr (fun t ↦ ?_) (fun ω ↦ ?_) hind.symm.ae_eq_eval
    · rw [heq]
      exact (hN.martingale.stronglyAdapted t).indicator (𝓕.mono bot_le _ hG)
    · rw [heq]
      by_cases hω : ω ∈ G
      · simpa only [Set.indicator_of_mem hω] using hN.isCadlag ω
      · simp only [Set.indicator_of_notMem hω, IsCadlag.const]
  refine (hstop Y).symm.trans <| (hY.stopIndicator_indist σ hσ hσN).trans ?_
  rw [continuousPart_congr hind]
  exact hstop _

/-- The sum of continuous martingale parts of `M` and `M'` is a continuous martingale part of
`M + M'`, when `M' - M' ⊥` is a locally square-integrable martingale. -/
protected theorem add (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hY' : IsLocalContinuousPart M' Y' 𝓕 P)
    (hM' : IsLocallySquareIntegrable (M' - fun _ ↦ M' ⊥) 𝓕 P) :
    IsLocalContinuousPart (M + M') (Y + Y') 𝓕 P := by
  have hL := isLocallySquareIntegrable_iff.1 hM'
  have hρ := hL.isLocalizingSequence_localSeq
  have heq : M + M' - (fun _ ↦ (M + M') ⊥) =
      (M - fun _ ↦ M ⊥) + (M' - fun _ ↦ M' ⊥) := by
    ext t ω
    simp [add_sub_add_comm]
  refine ⟨hY.stronglyAdapted.add hY'.stronglyAdapted,
    fun ω ↦ (hY.isCadlag ω).add (hY'.isCadlag ω), fun τ hτ hN ↦ ?_⟩
  -- The identity holds after stopping at each `ρ n`, where `ρ` localizes `M' - M' ⊥`.
  have key : stopIndicator τ (Y + Y') ≡ᵐ[P]
      continuousPart (stopIndicator τ (M + M' - fun _ ↦ (M + M') ⊥)) 𝓕 P := by
    refine indist_of_stopIndicator hρ.tendsto_top fun n ↦ ?_
    have hσ := hτ.min (hρ.isStoppingTime n)
    have hστ (X : ι → Ω → E) : stopIndicator (hL.localSeq n) (stopIndicator τ X) =
        stopIndicator (τ ⊓ hL.localSeq n) X := by
      rw [stopIndicator_stopIndicator, inf_comm]
    have hM'σ : IsSquareIntegrable (stopIndicator (τ ⊓ hL.localSeq n) (M' - fun _ ↦ M' ⊥)) 𝓕 P :=
      stopIndicator_stopIndicator τ (hL.localSeq n) (M' - fun _ ↦ M' ⊥) ▸
        (hL.stopIndicator_localSeq n).stopIndicator hτ
    have hMσ : IsSquareIntegrable (stopIndicator (τ ⊓ hL.localSeq n) (M - fun _ ↦ M ⊥)) 𝓕 P := by
      have h := (hN.stopIndicator (hρ.isStoppingTime n)).sub hM'σ
      rwa [hστ, heq, stopIndicator_add, add_sub_cancel_right] at h
    refine Indistinguishable.trans ?_
      (continuousPart_stopIndicator hN.isAESquareIntegrable (hρ.isStoppingTime n))
    rw [hστ, hστ, heq, stopIndicator_add, stopIndicator_add]
    exact ((hY.stopIndicator_indist_continuousPart hσ hMσ).add
      (hY'.stopIndicator_indist_continuousPart hσ hM'σ)).trans
      (continuousPart_add hMσ.isAESquareIntegrable hM'σ.isAESquareIntegrable).symm
  simpa only [stopIndicator_stopIndicator, inf_idem] using key.stopIndicator τ

/-- A real multiple of a continuous martingale part of `M` is a continuous martingale part of the
same multiple of `M`. -/
theorem const_smul (hY : IsLocalContinuousPart M Y 𝓕 P) (c : ℝ) :
    IsLocalContinuousPart (c • M) (c • Y) 𝓕 P := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul]
    exact StronglyAdapted.isLocalContinuousPart_self (fun _ ↦ stronglyMeasurable_zero)
      (fun _ ↦ .const) (ae_of_all _ fun _ ↦ hasNoJumps_const 0) .rfl
  refine ⟨fun t ↦ (hY.stronglyAdapted t).const_smul c, fun ω ↦ (hY.isCadlag ω).const_smul c,
    fun τ hτ hN ↦ ?_⟩
  have heq : c • M - (fun _ ↦ (c • M) ⊥) = c • (M - fun _ ↦ M ⊥) := by
    ext t ω
    simp [smul_sub]
  rw [heq, stopIndicator_const_smul] at hN ⊢
  have hMτ : IsSquareIntegrable (stopIndicator τ (M - fun _ ↦ M ⊥)) 𝓕 P := by
    simpa only [inv_smul_smul₀ hc] using hN.const_smul c⁻¹
  rw [stopIndicator_const_smul]
  exact ((hY.stopIndicator_indist τ hτ hMτ).const_smul (c := c)).trans
    (((continuousPart_const_smul hMτ.isAESquareIntegrable c).stopIndicator τ).trans
      (by rw [stopIndicator_const_smul])).symm

/-- The opposite of a continuous martingale part of `M` is a continuous martingale part of `-M`. -/
protected theorem neg (hY : IsLocalContinuousPart M Y 𝓕 P) :
    IsLocalContinuousPart (-M) (-Y) 𝓕 P := by
  simpa only [neg_one_smul] using hY.const_smul (-1)

/-- The difference of continuous martingale parts of `M` and `M'` is a continuous martingale part
of `M - M'`, when `M' - M' ⊥` is a locally square-integrable martingale. -/
protected theorem sub (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hY' : IsLocalContinuousPart M' Y' 𝓕 P)
    (hM' : IsLocallySquareIntegrable (M' - fun _ ↦ M' ⊥) 𝓕 P) :
    IsLocalContinuousPart (M - M') (Y - Y') 𝓕 P := by
  have heq : -M' - (fun _ ↦ (-M') ⊥) = -(M' - fun _ ↦ M' ⊥) := by
    ext t ω
    simp [neg_add_eq_sub]
  simpa only [sub_eq_add_neg] using hY.add hY'.neg (heq ▸ hM'.neg)

end IsLocalContinuousPart

/-- The continuous martingale parts of `M` are those of `M - M ⊥`. -/
theorem isLocalContinuousPart_sub_bot_iff :
    IsLocalContinuousPart (M - fun _ ↦ M ⊥) Y 𝓕 P ↔ IsLocalContinuousPart M Y 𝓕 P := by
  have h : (M - fun _ ↦ M ⊥) - (fun _ ↦ (M - fun _ ↦ M ⊥ : ι → Ω → E) ⊥) = M - fun _ ↦ M ⊥ := by
    ext t ω
    simp
  constructor <;> intro hY <;> refine ⟨hY.stronglyAdapted, hY.isCadlag, fun τ hτ hN ↦ ?_⟩
  · rw [← h] at hN ⊢
    exact hY.stopIndicator_indist τ hτ hN
  · rw [h] at hN ⊢
    exact hY.stopIndicator_indist τ hτ hN

/-- **Existence of the continuous martingale part** of `M`, when `M - M ⊥` is a locally
square-integrable martingale. -/
theorem IsLocallySquareIntegrable.exists_isLocalContinuousPart
    (hM : IsLocallySquareIntegrable (M - fun _ ↦ M ⊥) 𝓕 P) :
    ∃ Y, IsLocalContinuousPart M Y 𝓕 P := by
  have hL := isLocallySquareIntegrable_iff.1 hM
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
      filter_upwards [h.mono] with ω hω t
      exact stopIndicator_stopIndicator_apply_of_le (hω hnm) _ t
    rw [← continuousPart_congr heq]
    exact (continuousPart_stopIndicator (hN m).isAESquareIntegrable (h.isStoppingTime n)).symm
  obtain ⟨Y, hY, hc, -, hstop⟩ := exists_stronglyAdapted_patch_stopIndicator (ℱ := 𝓕) h.tendsto_top
    (fun n ↦ (hC n).martingale.stronglyAdapted) (fun n ↦ (hC n).isCadlag) hcompat
  exact ⟨Y, hY.isLocalContinuousPart_of_forall_stopIndicator hc h.isStoppingTime h.tendsto_top
    (fun n ↦ (hN n).isAESquareIntegrable) hstop⟩

open scoped Classical in
/-- The continuous martingale part `Mᶜ` of `M`, for a finite measure and a filtration containing the
null sets: a process `Y` with `TauCeti.IsLocalContinuousPart M Y 𝓕 P` if there is one, and `0`
otherwise. If `M - M ⊥` is a locally square-integrable martingale there is one, unique up to
indistinguishability. For other processes `M` the value carries no information. -/
def localContinuousPart (M : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    [𝓕.IsComplete P] : ι → Ω → E :=
  if h : ∃ Y, IsLocalContinuousPart M Y 𝓕 P then h.choose else 0

/-- If `M` has a continuous martingale part, then `localContinuousPart M 𝓕 P` is one. -/
theorem isLocalContinuousPart_localContinuousPart_of_exists
    (h : ∃ Y, IsLocalContinuousPart M Y 𝓕 P) :
    IsLocalContinuousPart M (localContinuousPart M 𝓕 P) 𝓕 P := by
  rw [localContinuousPart, dite_eq_left h]
  exact h.choose_spec

/-- If `M` has no continuous martingale part, then `localContinuousPart M 𝓕 P` is `0`. -/
theorem localContinuousPart_of_not_exists (h : ¬∃ Y, IsLocalContinuousPart M Y 𝓕 P) :
    localContinuousPart M 𝓕 P = 0 := by
  rw [localContinuousPart, dite_eq_right h]

/-- If `M - M ⊥` is a locally square-integrable martingale, then `localContinuousPart M 𝓕 P` is a
continuous martingale part of `M`. -/
theorem IsLocallySquareIntegrable.isLocalContinuousPart_localContinuousPart
    (hM : IsLocallySquareIntegrable (M - fun _ ↦ M ⊥) 𝓕 P) :
    IsLocalContinuousPart M (localContinuousPart M 𝓕 P) 𝓕 P :=
  isLocalContinuousPart_localContinuousPart_of_exists hM.exists_isLocalContinuousPart

/-- If `M - M ⊥` is a locally square-integrable martingale, a continuous martingale part of `M` is
indistinguishable from `localContinuousPart M 𝓕 P`. -/
theorem IsLocalContinuousPart.indist_localContinuousPart (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hM : IsLocallySquareIntegrable (M - fun _ ↦ M ⊥) 𝓕 P) : Y ≡ᵐ[P] localContinuousPart M 𝓕 P :=
  hY.indistinguishable hM.isLocalContinuousPart_localContinuousPart hM

/-- Indistinguishable processes have the same `localContinuousPart`. -/
theorem localContinuousPart_congr (h : M ≡ᵐ[P] M') :
    localContinuousPart M 𝓕 P = localContinuousPart M' 𝓕 P := by
  classical
  have heq : (IsLocalContinuousPart M · 𝓕 P) = (IsLocalContinuousPart M' · 𝓕 P) :=
    funext fun _ ↦ propext ⟨(·.congr_left h), (·.congr_left h.symm)⟩
  exact congrArg (fun p : (ι → Ω → E) → Prop ↦ if h : ∃ Y, p Y then h.choose else 0) heq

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

/-- If `M - M ⊥` is a square-integrable martingale, its orthogonal projection onto the martingales
without jumps is a continuous martingale part of `M`. -/
theorem IsAESquareIntegrable.isLocalContinuousPart_continuousPart_sub_bot
    (hM : IsAESquareIntegrable (M - fun _ ↦ M ⊥) 𝓕 P) :
    IsLocalContinuousPart M (continuousPart (M - fun _ ↦ M ⊥) 𝓕 P) 𝓕 P := by
  have hC := isSquareIntegrable_continuousPart (M - fun _ ↦ M ⊥) 𝓕 P
  refine ⟨hC.martingale.stronglyAdapted, hC.isCadlag, fun τ hτ _ ↦ ?_⟩
  refine Indistinguishable.symm ?_
  simpa only [stopIndicator_stopIndicator, inf_idem] using
    (continuousPart_stopIndicator hM hτ).stopIndicator τ

/-- For a square-integrable martingale `M` which almost surely vanishes at the initial time, the
orthogonal projection `Mᶜ` of `M` onto the martingales without jumps is a continuous martingale part
of `M`. -/
theorem IsAESquareIntegrable.isLocalContinuousPart_continuousPart (hM : IsAESquareIntegrable M 𝓕 P)
    (h0 : M ⊥ =ᵐ[P] 0) : IsLocalContinuousPart M (continuousPart M 𝓕 P) 𝓕 P := by
  have heq : M - (fun _ ↦ M ⊥) ≡ᵐ[P] M := by
    filter_upwards [h0] with ω hω t
    simp [hω]
  exact continuousPart_congr (𝓕 := 𝓕) heq ▸
    (hM.sub hM.const_bot).isLocalContinuousPart_continuousPart_sub_bot

end TauCeti
