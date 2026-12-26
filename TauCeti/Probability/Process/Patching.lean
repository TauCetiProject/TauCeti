/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.StopIndicator
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation.Domination
import TauCeti.Topology.Order.Cadlag

/-!
# Patching compatible local processes

Continuous integral processes constructed on successively larger stochastic intervals must be
patched without losing adaptation to the original filtration. This file constructs a strongly
progressive, almost surely continuous process from strongly progressive continuous stages which
agree up to their respective lifetimes. The process agrees with every stage throughout its
lifetime, including its right endpoint, outside one common null set. It is unique up to
indistinguishability. A stopped-process form gives the identities needed to patch stopped
stochastic integrals.

The construction uses the native measurable `Filter.limUnder` selection, not a modification on
a future-measurable exceptional event. Thus neither completion nor right continuity of the
filtration is needed. Lifetimes need only tend almost surely to infinity: their monotonicity
and stopping-time property are unnecessary here. In particular one can use the lifetimes of a
native pre-localizing or localizing sequence.

The second part treats stages stopped by `MeasureTheory.stopIndicator`, the operation through which
local properties are defined, on a time set with a least element. Processes with the same stopped
stages along times tending to infinity are indistinguishable (`TauCeti.indist_of_stopIndicator`).
Along nondecreasing times, stages compatible with their successors are compatible with all later
stages (`TauCeti.indist_stopIndicator_of_succ`). On a complete filtration, compatible stages glue to
one process (`TauCeti.exists_patch_stopIndicator`), which is strongly adapted with càdlàg paths when
all the stages are (`TauCeti.exists_stronglyAdapted_patch_stopIndicator`), strongly adapted with
right-continuous paths of locally bounded variation when all the stages are
(`TauCeti.exists_locallyBoundedVariationOn_patch_stopIndicator`), and strongly predictable when all
the stages are (`TauCeti.exists_isStronglyPredictable_patch_stopIndicator`). Here the paths
are those of the stages for every outcome of an event of full measure and zero for the others, so
regularity holds for every path and not only almost surely. This is how a decomposition obtained for
each stopped stage of a process, such as the Doob–Meyer decomposition, yields one for the process.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.D.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter 7.

## Provenance

The statements of `TauCeti.indist_of_stopIndicator`, `TauCeti.indist_stopIndicator_of_succ`,
`TauCeti.exists_patch_stopIndicator` and `TauCeti.exists_stronglyAdapted_patch_stopIndicator` follow
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file
`BrownianMotion/StochasticIntegral/Locally.lean` by Rémy Degenne and Kexing Ying. No code was
copied; the proofs are written from the mathematics.

`TauCeti.exists_locallyBoundedVariationOn_patch_stopIndicator` is adapted from the same commit of
brownian-motion, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Semimartingale/Stability.lean` by Rémy Degenne, declaration
`exists_hasFiniteVariation_stopIndicator_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology

namespace TauCeti

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {τ : ℕ → Ω → WithTop ι}
  {X Y : ι → Ω → E}

/-- Agreement strictly before lifetimes which tend to infinity implies indistinguishability.
No measurability or path regularity of the processes is required. -/
theorem indist_of_ae_eq_before_lifetimes
    (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    (hXY : ∀ n, ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ n ω → X t ω = Y t ω) :
    X ≡ᵐ[P] Y := by
  filter_upwards [hτ, ae_all_iff.2 hXY] with ω hτω hω t
  obtain ⟨n, hn⟩ := (hτω.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  exact hω n t hn

variable [MeasurableSpace ι] [TopologicalSpace E] [Nonempty E]
  [IsCompletelyMetrizableSpace E] {ℱ : Filtration ι mΩ} {U : ℕ → ι → Ω → E}

/-- Patch compatible strongly progressive continuous stages on lifetimes tending almost surely
to infinity. Agreement with all stages holds simultaneously in stage and time. Lifetimes need
not be monotone or stopping times, and path continuity is only an almost-sure hypothesis. -/
theorem exists_isStronglyProgressive_patch
    (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    (hU : ∀ n, IsStronglyProgressive ℱ (U n))
    (hcont : ∀ n, ∀ᵐ ω ∂P, Continuous (U n · ω))
    (hcompat : ∀ n m, n ≤ m → ∀ᵐ ω ∂P,
      ∀ t : ι, (t : WithTop ι) ≤ τ n ω → U m t ω = U n t ω) :
    ∃ X : ι → Ω → E, IsStronglyProgressive ℱ X ∧
      (∀ᵐ ω ∂P, Continuous (X · ω)) ∧
      (∀ᵐ ω ∂P, ∀ n (t : ι), (t : WithTop ι) ≤ τ n ω → X t ω = U n t ω) := by
  let X : ι → Ω → E := fun t ω ↦ limUnder atTop (fun n ↦ U n t ω)
  have hprog : IsStronglyProgressive ℱ X := by
    intro t
    let : MeasurableSpace (Iic t × Ω) := MeasurableSpace.prod inferInstance (ℱ t)
    exact StronglyMeasurable.limUnder (fun n ↦ hU n t)
  have hgood : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤) ∧
      (∀ n, Continuous (U n · ω)) ∧
      (∀ n m, n ≤ m → ∀ t : ι, (t : WithTop ι) ≤ τ n ω → U m t ω = U n t ω) := by
    have hc : ∀ᵐ ω ∂P, ∀ n m, n ≤ m →
        ∀ t : ι, (t : WithTop ι) ≤ τ n ω → U m t ω = U n t ω := by
      exact ae_all_iff.2 fun n ↦ ae_all_iff.2 fun m ↦ ae_all_iff.2 (hcompat n m)
    filter_upwards [hτ, ae_all_iff.2 hcont, hc] with ω hτω hcw hmw
    exact ⟨hτω, hcw, hmw⟩
  have hagree : ∀ᵐ ω ∂P, ∀ n (t : ι), (t : WithTop ι) ≤ τ n ω → X t ω = U n t ω := by
    filter_upwards [hgood] with ω hω n t ht
    exact (tendsto_const_nhds.congr' (eventually_atTop.2
      ⟨n, fun m hm ↦ (hω.2.2 n m hm t ht).symm⟩)).limUnder_eq
  refine ⟨X, hprog, ?_, hagree⟩
  filter_upwards [hgood, hagree] with ω hω ha
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨n, hn⟩ := (hω.1.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  have hneigh : ∀ᶠ s : ι in 𝓝 t, (s : WithTop ι) < τ n ω :=
    (WithTop.continuous_coe.tendsto t).eventually_lt_const hn
  refine (hω.2.1 n).continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [hneigh] with s hs
  exact ha n s hs.le

/-- Patch compatible stopped stages and recover their full stopped-process identities.
Each stage is already stopped at its own lifetime. Compatibility is required only when the
stage index increases, and all equalities are simultaneous in time. -/
theorem exists_isStronglyProgressive_patch_stoppedProcess [Nonempty ι]
    (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    (hU : ∀ n, IsStronglyProgressive ℱ (U n))
    (hcont : ∀ n, ∀ᵐ ω ∂P, Continuous (U n · ω))
    (hcompat : ∀ n m, n ≤ m → stoppedProcess (U m) (τ n) ≡ᵐ[P] U n) :
    ∃ X : ι → Ω → E, IsStronglyProgressive ℱ X ∧
      (∀ᵐ ω ∂P, Continuous (X · ω)) ∧
      ∀ n, stoppedProcess X (τ n) ≡ᵐ[P] U n := by
  have hc n m (hnm : n ≤ m) : ∀ᵐ ω ∂P,
      ∀ t : ι, (t : WithTop ι) ≤ τ n ω → U m t ω = U n t ω := by
    filter_upwards [hcompat n m hnm] with ω hω t ht
    simpa only [stoppedProcess_eq_of_le ht] using hω t
  obtain ⟨X, hp, hcc, ha⟩ := exists_isStronglyProgressive_patch hτ hU hcont hc
  refine ⟨X, hp, hcc, fun n ↦ ?_⟩
  filter_upwards [ha, hcompat n n le_rfl] with ω hω hs t
  rw [← hs t]
  rcases le_total (t : WithTop ι) (τ n ω) with ht | ht
  · rw [stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht]
    exact hω n t ht
  · rw [stoppedProcess_eq_of_ge ht, stoppedProcess_eq_of_ge ht]
    exact hω n _ (WithTop.coe_untopD_le _ _)

section StopIndicator

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [Zero E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {τ : ℕ → Ω → WithTop ι}

/-- Along almost surely nondecreasing random times, compatibility of consecutive stages implies
compatibility of all stages: if each `stopIndicator (τ n) (X (n + 1))` is indistinguishable from
`X n`, then so is `stopIndicator (τ n) (X m)` for every `m ≥ n`. The case `m = n` says that stopping
`X n` at `τ n` and killing it where `τ n = ⊥` changes it only up to indistinguishability. -/
theorem indist_stopIndicator_of_succ {X : ℕ → ι → Ω → E} (hτ : ∀ᵐ ω ∂P, Monotone (τ · ω))
    (h : ∀ n, stopIndicator (τ n) (X (n + 1)) ≡ᵐ[P] X n) {n m : ℕ} (hnm : n ≤ m) :
    stopIndicator (τ n) (X m) ≡ᵐ[P] X n := by
  induction m, hnm using Nat.le_induction with
  | base => simpa using ((h n).symm.stopIndicator (τ n)).trans (by simpa using h n)
  | succ m hnm ih =>
    -- Stopping at `τ n` is stopping at `τ m` and then at `τ n`.
    have hstop : stopIndicator (τ n) (X (m + 1)) ≡ᵐ[P]
        stopIndicator (τ n) (stopIndicator (τ m) (X (m + 1))) := by
      rw [stopIndicator_stopIndicator]
      filter_upwards [hτ] with ω hω t
      exact stopIndicator_apply_congr (inf_eq_left.mpr (hω hnm)).symm fun _ _ ↦ rfl
    exact (hstop.trans ((h m).stopIndicator (τ n))).trans ih

/-- If `Y t ω` is zero off `G` and eventually equal to `X n t ω` on `G`, then it is the limit of the
stages `X n` restricted to `G`. -/
private theorem tendsto_indicator_of_eventually_eq {ι Ω E : Type*} [Zero E] [TopologicalSpace E]
    {X : ℕ → ι → Ω → E} {Y : ι → Ω → E} {G : Set Ω} {t : ι} {ω : Ω}
    (h0 : ω ∉ G → Y t ω = 0) (hY : ω ∈ G → ∀ᶠ n in atTop, Y t ω = X n t ω) :
    Tendsto (fun n ↦ G.indicator (X n t) ω) atTop (𝓝 (Y t ω)) := by
  by_cases hω : ω ∈ G
  · exact tendsto_const_nhds.congr' ((hY hω).mono fun n hn ↦ by simpa [hω] using hn)
  · simpa [hω, h0 hω] using tendsto_const_nhds

variable [TopologicalSpace ι] [OrderTopology ι]

/-- **Separation.** Two processes with indistinguishable `stopIndicator (τ n)` for all `n`, along
random times tending almost surely to infinity, are indistinguishable. No measurability or path
regularity is required. -/
theorem indist_of_stopIndicator {X Y : ι → Ω → E}
    (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    (hXY : ∀ n, stopIndicator (τ n) X ≡ᵐ[P] stopIndicator (τ n) Y) : X ≡ᵐ[P] Y :=
  indist_of_ae_eq_before_lifetimes hτ fun n ↦ by
    filter_upwards [hXY n] with ω hω t ht
    simpa only [stopIndicator_apply_of_lt ht] using hω t

variable {ℱ : Filtration ι mΩ} {X : ℕ → ι → Ω → E}

/-- **Gluing.** Let `τ n` be random times tending almost surely to infinity and `X n` processes such
that every later stage `X m`, stopped at `τ n` and killed where `τ n = ⊥`, is indistinguishable from
`X n`. On a complete filtration there are an event `G` of full measure, known at the initial time,
and a process `Y` which vanishes off `G`, whose path on each `[⊥, t]` agrees on `G` with that of
`X n` for all large `n`, and whose stopped stages `stopIndicator (τ n) Y` are indistinguishable from
the `X n`. No measurability or path regularity of the stages is required, and `τ n` need not be a
stopping time. -/
theorem exists_patch_stopIndicator [ℱ.IsComplete P]
    (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    (hcompat : ∀ n m, n ≤ m → stopIndicator (τ n) (X m) ≡ᵐ[P] X n) :
    ∃ (G : Set Ω) (Y : ι → Ω → E), MeasurableSet[ℱ ⊥] G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧
      (∀ ω ∉ G, ∀ t, Y t ω = 0) ∧
      (∀ ω ∈ G, ∀ t, ∀ᶠ n in atTop, EqOn (Y · ω) (X n · ω) (Iic t)) ∧
      ∀ n, stopIndicator (τ n) Y ≡ᵐ[P] X n := by
  classical
  let G : Set Ω := {ω | Tendsto (τ · ω) atTop (𝓝 ⊤) ∧
    ∀ n m, n ≤ m → ∀ t, stopIndicator (τ n) (X m) t ω = X n t ω}
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := hτ.and <|
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun m ↦ ae_all_iff.2 (hcompat n m)
  have hG : MeasurableSet[ℱ ⊥] G := by
    simpa using (Filtration.IsComplete.measurableSet_of_null (𝓕 := ℱ) (μ := P)
      (mem_ae_iff.mp hGae) ⊥).compl
  -- On `G` the stages agree on `[⊥, t]` from the first index whose lifetime exceeds `t`.
  have hstage : ∀ ω ∈ G, ∀ t : ι, ∃ N, ∀ n ≥ N, EqOn (X n · ω) (X N · ω) (Iic t) := by
    intro ω hω t
    obtain ⟨N, hN⟩ := (hω.1.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
    refine ⟨N, fun n hn s hs ↦ ?_⟩
    have hsN : (s : WithTop ι) < τ N ω := (WithTop.coe_le_coe.mpr hs).trans_lt hN
    exact (stopIndicator_apply_of_lt hsN).symm.trans (hω.2 N n hn s)
  choose! N hN using hstage
  let Y : ι → Ω → E := fun t ω ↦ if ω ∈ G then X (N ω t) t ω else 0
  have hY : ∀ ω ∈ G, ∀ t, ∀ᶠ n in atTop, EqOn (Y · ω) (X n · ω) (Iic t) := by
    intro ω hω t
    filter_upwards [eventually_ge_atTop (N ω t)] with n hn s hs
    -- Compare both stages at a common later index.
    have h₁ := hN ω hω s (max n (N ω s)) (le_max_right _ _) self_mem_Iic
    have h₂ := hN ω hω t (max n (N ω s)) (hn.trans (le_max_left _ _)) hs
    simpa [Y, hω] using h₁.symm.trans (h₂.trans (hN ω hω t n hn hs).symm)
  refine ⟨G, Y, hG, hGae, fun ω hω t ↦ by simp [Y, hω], hY, fun n ↦ ?_⟩
  filter_upwards [hGae] with ω hω t
  obtain ⟨m, hYm, hnm⟩ := ((hY ω hω t).and (eventually_ge_atTop n)).exists
  rw [← hω.2 n m hnm t]
  exact stopIndicator_apply_congr rfl fun s hs ↦ hYm hs

variable [TopologicalSpace E]

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- A process `Y` which vanishes off an event `G` known at the initial time, and which agrees on `G`
at each time with the strongly adapted stages `X n` for all large `n`, is strongly adapted. -/
private theorem stronglyAdapted_of_eventually_eqOn [PseudoMetrizableSpace E]
    {Y : ι → Ω → E} {G : Set Ω} (hX : ∀ n, StronglyAdapted ℱ (X n)) (hG : MeasurableSet[ℱ ⊥] G)
    (h0 : ∀ ω ∉ G, ∀ t, Y t ω = 0)
    (hY : ∀ ω ∈ G, ∀ t, ∀ᶠ n in atTop, EqOn (Y · ω) (X n · ω) (Iic t)) :
    StronglyAdapted ℱ Y := fun t ↦
  stronglyMeasurable_of_tendsto atTop (fun n ↦ (hX n t).indicator (ℱ.mono bot_le _ hG))
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_indicator_of_eventually_eq
      (fun hω ↦ h0 ω hω t) fun hω ↦ (hY ω hω t).mono fun _ hn ↦ hn self_mem_Iic)

/-- Gluing of adapted càdlàg processes. On a complete filtration, strongly adapted processes `X n`
with càdlàg paths which are compatible along random times `τ n` tending almost surely to infinity
are, up to indistinguishability, the stopped stages of one strongly adapted process `Y` with càdlàg
paths. Every path of `Y` is either zero or agrees on each `[⊥, t]` with that of `X n` for all large
`n`, so it inherits path properties of the stages which hold for the zero path and are determined on
the intervals `[⊥, t]`, such as monotonicity. This process is unique up to indistinguishability, by
`TauCeti.indist_of_stopIndicator`. -/
theorem exists_stronglyAdapted_patch_stopIndicator [PseudoMetrizableSpace E] [ℱ.IsComplete P]
    (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤)) (hX : ∀ n, StronglyAdapted ℱ (X n))
    (hcadlag : ∀ n ω, IsCadlag (X n · ω))
    (hcompat : ∀ n m, n ≤ m → stopIndicator (τ n) (X m) ≡ᵐ[P] X n) :
    ∃ Y : ι → Ω → E, StronglyAdapted ℱ Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      (∀ ω, (∀ t, Y t ω = 0) ∨ ∀ t, ∀ᶠ n in atTop, EqOn (Y · ω) (X n · ω) (Iic t)) ∧
      ∀ n, stopIndicator (τ n) Y ≡ᵐ[P] X n := by
  obtain ⟨G, Y, hG, -, h0, hY, hstop⟩ := exists_patch_stopIndicator (ℱ := ℱ) hτ hcompat
  refine ⟨Y, stronglyAdapted_of_eventually_eqOn hX hG h0 hY, fun ω ↦ ?_, fun ω ↦ ?_, hstop⟩
  · by_cases hω : ω ∈ G
    · refine isCadlag_of_forall_exists_eqOn_Iic fun t ↦ ?_
      obtain ⟨n, hn⟩ := (hY ω hω t).exists
      exact ⟨_, hcadlag n ω, hn⟩
    · simp [h0 ω hω]
  · by_cases hω : ω ∈ G
    exacts [Or.inr (hY ω hω), Or.inl (h0 ω hω)]

/-- Gluing of adapted processes of finite variation. On a complete filtration, strongly adapted
processes `X n` whose paths are right-continuous and have locally bounded variation, which are
compatible along random times `τ n` tending almost surely to infinity are, up to
indistinguishability, the stopped stages of one strongly adapted process `Y` with right-continuous
paths of locally bounded variation. Every path of `Y` is either zero or agrees on each `[⊥, t]` with
that of `X n` for all large `n`; in particular `Y` vanishes at the initial time if all the `X n`
do. -/
theorem exists_locallyBoundedVariationOn_patch_stopIndicator {ι Ω E : Type*} [LinearOrder ι]
    [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [PseudoEMetricSpace E] [Zero E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ι mΩ} [ℱ.IsComplete P]
    {τ : ℕ → Ω → WithTop ι} {X : ℕ → ι → Ω → E}
    (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤)) (hX : ∀ n, StronglyAdapted ℱ (X n))
    (hc : ∀ n ω, _root_.IsRightContinuous (X n · ω))
    (hv : ∀ n ω, LocallyBoundedVariationOn (X n · ω) univ)
    (hcompat : ∀ n m, n ≤ m → stopIndicator (τ n) (X m) ≡ᵐ[P] X n) :
    ∃ Y : ι → Ω → E, StronglyAdapted ℱ Y ∧ (∀ ω, _root_.IsRightContinuous (Y · ω)) ∧
      (∀ ω, LocallyBoundedVariationOn (Y · ω) univ) ∧
      (∀ ω, (∀ t, Y t ω = 0) ∨ ∀ t, ∀ᶠ n in atTop, EqOn (Y · ω) (X n · ω) (Iic t)) ∧
      ∀ n, stopIndicator (τ n) Y ≡ᵐ[P] X n := by
  obtain ⟨G, Y, hG, -, h0, hY, hstop⟩ := exists_patch_stopIndicator (ℱ := ℱ) hτ hcompat
  have hYX (ω : Ω) : (∀ t, Y t ω = 0) ∨ ∀ t, ∀ᶠ n in atTop, EqOn (Y · ω) (X n · ω) (Iic t) := by
    by_cases hω : ω ∈ G
    exacts [Or.inr (hY ω hω), Or.inl (h0 ω hω)]
  refine ⟨Y, stronglyAdapted_of_eventually_eqOn hX hG h0 hY, fun ω ↦ ?_, fun ω ↦ ?_, hYX, hstop⟩
  · rcases hYX ω with h | h
    · simpa only [h] using continuous_const.isRightContinuous
    · exact isRightContinuous_of_forall_exists_eqOn_Iic fun t ↦
        have ⟨n, hn⟩ := (h t).exists
        ⟨_, hc n ω, hn⟩
  · rcases hYX ω with h | h
    · simpa only [h] using LocallyBoundedVariationOn.const (0 : E) univ
    · intro a b ha hb
      obtain ⟨n, hn⟩ := (h b).exists
      exact (hv n ω a b ha hb).congr fun t ht ↦ (hn ht.2.2).symm

/-- Gluing of predictable processes. On a complete filtration, strongly predictable processes `X n`
which are compatible along random times `τ n` tending almost surely to infinity are, up to
indistinguishability, the stopped stages of one strongly predictable process `Y`. Every path of `Y`
is either zero or agrees on each `[⊥, t]` with that of `X n` for all large `n`, so it inherits path
properties of the stages which hold for the zero path and are determined on the intervals `[⊥, t]`,
such as monotonicity or being càdlàg (through `TauCeti.isCadlag_of_forall_exists_eqOn_Iic`). -/
theorem exists_isStronglyPredictable_patch_stopIndicator [PseudoMetrizableSpace E]
    [ℱ.IsComplete P] (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    (hX : ∀ n, IsStronglyPredictable ℱ (X n))
    (hcompat : ∀ n m, n ≤ m → stopIndicator (τ n) (X m) ≡ᵐ[P] X n) :
    ∃ Y : ι → Ω → E, IsStronglyPredictable ℱ Y ∧
      (∀ ω, (∀ t, Y t ω = 0) ∨ ∀ t, ∀ᶠ n in atTop, EqOn (Y · ω) (X n · ω) (Iic t)) ∧
      ∀ n, stopIndicator (τ n) Y ≡ᵐ[P] X n := by
  obtain ⟨G, Y, hG, -, h0, hY, hstop⟩ := exists_patch_stopIndicator (ℱ := ℱ) hτ hcompat
  refine ⟨Y, ?_, fun ω ↦ ?_, hstop⟩
  · exact stronglyMeasurable_of_tendsto atTop (fun n ↦ (hX n).indicator_of_bot hG)
      (tendsto_pi_nhds.mpr fun ⟨t, ω⟩ ↦ tendsto_indicator_of_eventually_eq
        (fun hω ↦ h0 ω hω t) fun hω ↦ (hY ω hω t).mono fun n hn ↦ hn self_mem_Iic)
  · by_cases hω : ω ∈ G
    exacts [Or.inr (hY ω hω), Or.inl (h0 ω hω)]

end StopIndicator

end TauCeti
