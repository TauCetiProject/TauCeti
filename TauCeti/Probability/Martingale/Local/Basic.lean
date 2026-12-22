/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Continuity
import TauCeti.Probability.Martingale.Local.Centering
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StopIndicator
import TauCeti.Probability.Process.Stopping

/-!
# Local martingales and local submartingales

A process `X` is a *local martingale* if there are stopping times `τ_n` increasing to infinity
almost surely such that every `1_{τ_n > ⊥} X^{τ_n}` is a martingale all of whose paths are càdlàg.
The time index `ι` is any linear order with a least element and the order topology, so that
discrete time, `ℝ≥0` and compact intervals are treated together.

The path condition is part of the definition because martingales without path regularity are not
stable under stopping: if `U` is uniform on `[0, 1]`, then `X_t = 1_{t = U}` is a martingale for a
filtration for which `U` is a stopping time, but `X^U = 1_{U ≤ t}` is not. For a process whose
paths are càdlàg, the condition on the stopped processes is automatic, and one recovers
the property `Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 X P`
(`ProbabilityTheory.isLocalMartingale_iff_locally_martingale`).

No integrability is imposed on the initial value of a local martingale: a constant process whose
value is any `𝓕 ⊥`-measurable random variable, for example a Cauchy distributed one, is a local
martingale.

## Main definitions

* `ProbabilityTheory.IsLocalMartingale X 𝓕 P`: `X` is locally a martingale with càdlàg paths.
* `ProbabilityTheory.IsLocalSubmartingale X 𝓕 P`: `X` is locally a submartingale with càdlàg paths.

## Main statements

* `ProbabilityTheory.isLocalMartingale_const_of_stronglyMeasurable`: a constant process with
  `𝓕 ⊥`-measurable value is a local martingale.
* `ProbabilityTheory.IsLocalMartingale.congr`: an adapted process with càdlàg paths which is
  indistinguishable from a local martingale is a local martingale.
* `ProbabilityTheory.IsLocalMartingale.exists_modification`: for a complete filtration, a local
  martingale with values in a Banach space is indistinguishable from an adapted local martingale
  with càdlàg paths.
* `ProbabilityTheory.locally_martingale_uniformIntegrable_iff`: a process with càdlàg paths is a
  local martingale iff it is locally a uniformly integrable martingale.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: files
`BrownianMotion/StochasticIntegral/LocalMartingale.lean` (the two definitions,
`Martingale.IsLocalMartingale`, `Submartingale.IsLocalSubmartingale`, `sub_bot`,
`exists_modification`, `locally_isStronglyProgressive`,
`isLocalMartingale_const_of_stronglyMeasurable`, `continuousLinearMap_comp` and `congr`) and
`BrownianMotion/StochasticIntegral/ClassD.lean` (`locally_martingale_uniformIntegrable` and
`locally_martingale_uniformIntegrable_iff`, there for real processes and with another proof).

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Chapter 1, §5.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace ProbabilityTheory

variable {ι Ω E F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X Y : ι → Ω → E}

/-- A process is a local martingale if it is locally a martingale with càdlàg paths. -/
def IsLocalMartingale (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω := by volume_tac) :
    Prop :=
  Locally (fun Y ↦ Martingale Y 𝓕 P ∧ ∀ ω, IsCadlag (Y · ω)) 𝓕 X P

/-- A process is a local submartingale if it is locally a submartingale with càdlàg paths. -/
def IsLocalSubmartingale [LE E] (X : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω := by volume_tac) : Prop :=
  Locally (fun Y ↦ Submartingale Y 𝓕 P ∧ ∀ ω, IsCadlag (Y · ω)) 𝓕 X P

/-- Unfolding the definition of a local martingale. -/
theorem isLocalMartingale_iff :
    IsLocalMartingale X 𝓕 P ↔
      Locally (fun Y ↦ Martingale Y 𝓕 P ∧ ∀ ω, IsCadlag (Y · ω)) 𝓕 X P :=
  Iff.rfl

/-- Unfolding the definition of a local submartingale. -/
theorem isLocalSubmartingale_iff [LE E] :
    IsLocalSubmartingale X 𝓕 P ↔
      Locally (fun Y ↦ Submartingale Y 𝓕 P ∧ ∀ ω, IsCadlag (Y · ω)) 𝓕 X P :=
  Iff.rfl

/-- A martingale with càdlàg paths is a local martingale. -/
theorem _root_.MeasureTheory.Martingale.isLocalMartingale (hX : Martingale X 𝓕 P)
    (hc : ∀ ω, IsCadlag (X · ω)) : IsLocalMartingale X 𝓕 P :=
  Locally.of_prop ⟨hX, hc⟩

/-- A submartingale with càdlàg paths is a local submartingale. -/
theorem _root_.MeasureTheory.Submartingale.isLocalSubmartingale [LE E] (hX : Submartingale X 𝓕 P)
    (hc : ∀ ω, IsCadlag (X · ω)) : IsLocalSubmartingale X 𝓕 P :=
  Locally.of_prop ⟨hX, hc⟩

/-! ### The path condition -/

omit [NormedSpace ℝ E] in
/-- For a process with càdlàg paths, the path condition can be dropped from a local property. -/
private theorem locally_and_isCadlag_iff {p : (ι → Ω → E) → Prop} (hX : ∀ ω, IsCadlag (X · ω)) :
    Locally (fun Y ↦ p Y ∧ ∀ ω, IsCadlag (Y · ω)) 𝓕 X P ↔ Locally p 𝓕 X P := by
  -- Processes with càdlàg paths form a stable class.
  refine IsStable.locally_and_iff_of_prop (isStable_iff_stopIndicator.2 fun Y hY τ _ ω ↦ ?_) hX
  simp only [stopIndicator_eq_indicator]
  by_cases hω : ω ∈ {ω | ⊥ < τ ω}
  · simpa only [indicator_of_mem hω] using (hY ω).stoppedProcess
  · simpa only [indicator_of_notMem hω] using IsCadlag.const

/-- A process with càdlàg paths is a local martingale iff it is locally a martingale. In discrete
time every path is càdlàg, so there the two notions are the same. -/
theorem isLocalMartingale_iff_locally_martingale (hX : ∀ ω, IsCadlag (X · ω)) :
    IsLocalMartingale X 𝓕 P ↔ Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 X P :=
  locally_and_isCadlag_iff hX

/-- A process with càdlàg paths is a local submartingale iff it is locally a submartingale. -/
theorem isLocalSubmartingale_iff_locally_submartingale [LE E] (hX : ∀ ω, IsCadlag (X · ω)) :
    IsLocalSubmartingale X 𝓕 P ↔ Locally (fun Y ↦ Submartingale Y 𝓕 P) 𝓕 X P :=
  locally_and_isCadlag_iff hX

omit [NormedSpace ℝ E] in
/-- Almost every path of a process which has locally càdlàg paths is càdlàg. -/
private theorem ae_isCadlag_of_locally
    (hX : Locally (fun Y : ι → Ω → E ↦ ∀ ω, IsCadlag (Y · ω)) 𝓕 X P) :
    ∀ᵐ ω ∂P, IsCadlag (X · ω) := by
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hX
  filter_upwards [hτ.toIsPreLocalizingSequence.ae_eventually_eqOn_stopIndicator (X := X)] with ω hω
  -- Around each time `t`, the path agrees with the path of one of the stopped processes.
  have key (t : ι) : ∃ n, (stopIndicator (τ n) X · ω) =ᶠ[𝓝 t] (X · ω) := by
    by_cases ht : IsMax t
    · obtain ⟨n, hn⟩ := (hω t).exists
      exact ⟨n, .of_forall fun s ↦ hn (ht.isTop s)⟩
    · obtain ⟨u, hu⟩ := not_isMax_iff.1 ht
      obtain ⟨n, hn⟩ := (hω u).exists
      exact ⟨n, hn.eventuallyEq_of_mem (Iic_mem_nhds hu)⟩
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨n, hn⟩ := key t
    exact ((h n ω).isRightContinuous t).congr_of_eventuallyEq
      (hn.symm.filter_mono nhdsWithin_le_nhds) hn.symm.self_of_nhds
  · obtain ⟨n, hn⟩ := key t
    obtain ⟨l, hl⟩ := (h n ω).tendsto_nhdsLT t
    exact ⟨l, hl.congr' (hn.filter_mono nhdsWithin_le_nhds)⟩

/-- Almost every path of a local martingale is càdlàg. -/
theorem IsLocalMartingale.ae_isCadlag (hX : IsLocalMartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, IsCadlag (X · ω) :=
  ae_isCadlag_of_locally hX.right

/-- Almost every path of a local submartingale is càdlàg. -/
theorem IsLocalSubmartingale.ae_isCadlag [LE E] (hX : IsLocalSubmartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, IsCadlag (X · ω) :=
  ae_isCadlag_of_locally hX.right

/-! ### Constants, linear operations and initial value -/

/-- A process constant in time, whose value is strongly measurable at the initial time, is a local
martingale. The value need not be integrable. -/
theorem isLocalMartingale_const_of_stronglyMeasurable [CompleteSpace E]
    [SigmaFiniteFiltration P 𝓕] {ξ : Ω → E} (hξ : StronglyMeasurable[𝓕 ⊥] ξ) :
    IsLocalMartingale (fun _ ↦ ξ) 𝓕 P := by
  refine (isLocalMartingale_iff_locally_martingale (X := fun _ ↦ ξ) fun _ ↦ IsCadlag.const).2 ?_
  have h0 : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun _ _ ↦ (0 : E)) P :=
    .of_prop (martingale_zero E 𝓕 P)
  simpa only [zero_add] using h0.martingale_add_initial hξ

/-- The image of a local martingale by a continuous linear map between Banach spaces is a local
martingale. -/
theorem IsLocalMartingale.continuousLinearMap_comp [CompleteSpace E] [CompleteSpace F]
    (hX : IsLocalMartingale X 𝓕 P) (L : E →L[ℝ] F) :
    IsLocalMartingale (fun t ω ↦ L (X t ω)) 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hX
  refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩
  rw [stopIndicator_comp _ _ _ (map_zero L)]
  exact ⟨L.martingale_comp (h n).1, fun ω ↦ ((h n).2 ω).continuous_comp L.continuous⟩

/-- A real multiple of a Banach-valued local martingale is a local martingale. -/
theorem IsLocalMartingale.const_smul [CompleteSpace E] (hX : IsLocalMartingale X 𝓕 P) (c : ℝ) :
    IsLocalMartingale (c • X) 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hX
  refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩
  rw [stopIndicator_const_smul]
  exact ⟨(h n).1.smul c, fun ω ↦ ((h n).2 ω).const_smul c⟩

/-- The negation of a Banach-valued local martingale is a local martingale. -/
theorem IsLocalMartingale.neg [CompleteSpace E] (hX : IsLocalMartingale X 𝓕 P) :
    IsLocalMartingale (-X) 𝓕 P := by
  simpa only [neg_smul, one_smul] using hX.const_smul (-1)

/-- A process is a local martingale iff its negation is. -/
@[simp]
theorem isLocalMartingale_neg_iff [CompleteSpace E] :
    IsLocalMartingale (-X) 𝓕 P ↔ IsLocalMartingale X 𝓕 P :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, .neg⟩

/-- A local martingale minus its initial value is a local martingale. The initial value need not
be integrable. -/
theorem IsLocalMartingale.sub_bot [CompleteSpace E] [SigmaFiniteFiltration P 𝓕]
    (hX : IsLocalMartingale X 𝓕 P) : IsLocalMartingale (X - fun _ ↦ X ⊥) 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hX
  refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩
  rw [stopIndicator_sub, stopIndicator_const, ← stopIndicator_bot]
  exact ⟨(h n).1.sub (martingale_const_fun 𝓕 P ((h n).1.stronglyAdapted ⊥) ((h n).1.integrable ⊥)),
    fun ω ↦ ((h n).2 ω).sub IsCadlag.const⟩

/-! ### Progressive measurability and versions -/

section Progressive

variable [SecondCountableTopology ι]

/-- A local martingale is locally strongly progressive. -/
theorem IsLocalMartingale.locally_isStronglyProgressive [MeasurableSpace ι]
    [OpensMeasurableSpace ι] (hX : IsLocalMartingale X 𝓕 P) :
    Locally (IsStronglyProgressive 𝓕) 𝓕 X P :=
  Locally.mono (fun _ h ↦ h.1.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
    fun ω ↦ (h.2 ω).isRightContinuous) hX

/-- A local submartingale is locally strongly progressive. -/
theorem IsLocalSubmartingale.locally_isStronglyProgressive [LE E] [MeasurableSpace ι]
    [OpensMeasurableSpace ι] (hX : IsLocalSubmartingale X 𝓕 P) :
    Locally (IsStronglyProgressive 𝓕) 𝓕 X P :=
  Locally.mono (fun _ h ↦ h.1.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
    fun ω ↦ (h.2 ω).isRightContinuous) hX

/-- An adapted process with càdlàg paths which is indistinguishable from a local martingale is a
local martingale. -/
theorem IsLocalMartingale.congr [CompleteSpace E] (hX : IsLocalMartingale X 𝓕 P)
    (hY : StronglyAdapted 𝓕 Y) (hc : ∀ ω, IsCadlag (Y · ω)) (hXY : X ≡ᵐ[P] Y) :
    IsLocalMartingale Y 𝓕 P := by
  borelize ι
  have : MetrizableSpace ι := metrizableSpace_of_t3_secondCountable ι
  rw [isLocalMartingale_iff_locally_martingale hc]
  exact (hY.isStronglyProgressive_of_isRightContinuous
    fun ω ↦ (hc ω).isRightContinuous).locally_martingale_of_indist hX.left hXY

end Progressive

/-- For a complete filtration, a local martingale with values in a Banach space is
indistinguishable from an adapted process with càdlàg paths, which is itself a local martingale. -/
theorem IsLocalMartingale.exists_modification [CompleteSpace E] [𝓕.IsComplete P]
    (hX : IsLocalMartingale X 𝓕 P) :
    ∃ Y : ι → Ω → E, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      IsLocalMartingale Y 𝓕 P ∧ X ≡ᵐ[P] Y := by
  obtain ⟨Z, hZ, hZX⟩ := Locally.exists_stronglyAdapted_ae_eq hX fun _ h ↦ h.1.stronglyAdapted
  -- `X` is càdlàg and equal to its adapted version `Z` on an event `G` of the initial σ-algebra.
  let G : Set Ω := {ω | IsCadlag (X · ω) ∧ ∀ t, Z t ω = X t ω}
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := hX.ae_isCadlag.and hZX
  have hG : MeasurableSet[𝓕 ⊥] G :=
    Filtration.IsComplete.measurableSet_of_ae_eq MeasurableSet.univ (eventuallyEqSet_univ.2 hGae)
  refine ⟨fun t ↦ G.indicator (X t), fun t ↦ ?_, fun ω ↦ ?_, ?_, ?_⟩
  · have hXZ : G.indicator (X t) = G.indicator (Z t) :=
      indicator_congr fun ω hω ↦ (hω.2 t).symm
    simpa only [hXZ] using (hZ t).indicator (𝓕.mono bot_le _ hG)
  · by_cases hω : ω ∈ G
    · simpa only [indicator_of_mem hω] using hω.1
    · simpa only [indicator_of_notMem hω] using IsCadlag.const
  · obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hX
    refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩
    rw [stopIndicator_indicator]
    refine ⟨(h n).1.indicator fun t ↦ 𝓕.mono bot_le _ hG, fun ω ↦ ?_⟩
    by_cases hω : ω ∈ G
    · simpa only [indicator_of_mem hω] using (h n).2 ω
    · simpa only [indicator_of_notMem hω] using IsCadlag.const
  · filter_upwards [hGae] with ω hω t
    exact (indicator_of_mem hω _).symm

/-! ### Local uniform integrability -/

section UniformIntegrable

omit [OrderBot ι] in
/-- There are deterministic times `T n` increasing to `⊤` in `WithTop ι` such that stopping at
`T n` is stopping at an element of `ι`: if `ι` has a greatest element, `T n = ⊤` will do. -/
private theorem exists_monotone_tendsto_top_min_eq [Nonempty ι]
    [(atTop : Filter ι).IsCountablyGenerated] :
    ∃ T : ℕ → WithTop ι, Monotone T ∧ Tendsto T atTop (𝓝 ⊤) ∧
      ∀ n, ∃ w : ι, ∀ t : ι, min (t : WithTop ι) (T n) = (min w t : ι) := by
  by_cases hmax : ∃ m : ι, IsMax m
  · obtain ⟨m, hm⟩ := hmax
    exact ⟨fun _ ↦ ⊤, monotone_const, tendsto_const_nhds,
      fun _ ↦ ⟨m, fun t ↦ by rw [min_eq_left le_top, min_eq_right (hm.isTop t)]⟩⟩
  · have : NoMaxOrder ι := ⟨fun a ↦ not_isMax_iff.1 fun ha ↦ hmax ⟨a, ha⟩⟩
    obtain ⟨T, hT, hTtop⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
    exact ⟨fun n ↦ T n, WithTop.coe_mono.comp hT, WithTop.tendsto_coe_atTop.comp hTtop,
      fun n ↦ ⟨T n, fun t ↦ by rw [← WithTop.coe_min, min_comm]⟩⟩

variable [CompleteSpace E] [IsFiniteMeasure P] [(atTop : Filter ι).IsCountablyGenerated]

/-- A local martingale with values in a Banach space is locally a uniformly integrable
martingale. -/
theorem IsLocalMartingale.locally_martingale_uniformIntegrable (hX : IsLocalMartingale X 𝓕 P) :
    Locally (fun Y ↦ Martingale Y 𝓕 P ∧ UniformIntegrable Y 1 P) 𝓕 X P := by
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hX
  obtain ⟨T, hTmono, hTtop, hT⟩ := exists_monotone_tendsto_top_min_eq (ι := ι)
  have hTloc : IsLocalizingSequence 𝓕 (fun n _ ↦ T n) P :=
    { isStoppingTime n := by simp [IsStoppingTime]
      mono := ae_of_all _ fun _ ↦ hTmono
      tendsto_top := ae_of_all _ fun _ ↦ hTtop }
  refine locally_iff_stopIndicator.2 ⟨_, hTloc.min hτ, fun n ↦ ?_⟩
  obtain ⟨w, hw⟩ := hT n
  have hM : Martingale (stopIndicator (τ n) X) 𝓕 P := (h n).1
  have hstage : stopIndicator (min (fun n _ ↦ T n) τ n) X =
      stopIndicator (fun _ ↦ T n) (stopIndicator (τ n) X) :=
    (stopIndicator_stopIndicator _ _ _).symm
  rw [hstage]
  generalize stopIndicator (τ n) X = M at hM
  by_cases hbot : ⊥ < T n
  · have hstop : stopIndicator (fun _ ↦ T n) M = fun t ↦ M (min w t) := by
      ext t ω
      rw [stopIndicator_apply, ite_eq_left hbot, hw t, WithTop.untopA, WithTop.untopD_coe]
    rw [hstop]
    -- The martingale frozen at time `w` is closed by its value `M w`.
    exact ⟨hM.const_min w, (hM.uniformIntegrable_Iic le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 (hM.integrable w))).comp fun t ↦ ⟨min w t, min_le_left w t⟩⟩
  · have hstop : stopIndicator (fun _ ↦ T n) M = 0 := by
      ext t ω
      exact stopIndicator_apply_of_eq_bot (not_bot_lt_iff.1 hbot)
    rw [hstop]
    exact ⟨martingale_zero E 𝓕 P, uniformIntegrable_const le_rfl ENNReal.one_ne_top .zero⟩

/-- A process with càdlàg paths is a local martingale iff it is locally a uniformly integrable
martingale. -/
theorem locally_martingale_uniformIntegrable_iff (hX : ∀ ω, IsCadlag (X · ω)) :
    Locally (fun Y ↦ Martingale Y 𝓕 P ∧ UniformIntegrable Y 1 P) 𝓕 X P ↔
      IsLocalMartingale X 𝓕 P :=
  ⟨fun h ↦ (isLocalMartingale_iff_locally_martingale hX).2 h.left,
    fun h ↦ h.locally_martingale_uniformIntegrable⟩

end UniformIntegrable

end ProbabilityTheory
