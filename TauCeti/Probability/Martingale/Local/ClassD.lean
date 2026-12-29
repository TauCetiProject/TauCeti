/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.ClassD
public import TauCeti.Probability.Martingale.Local.Basic
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.ContinuousStopping.Submartingale
import TauCeti.Probability.Martingale.Local.Submartingale
import TauCeti.Probability.Process.HittingTime.LevelCrossing
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.LocalProperty.Path
import TauCeti.Probability.Process.MonotoneAE

/-!
# Processes which are locally of class D

On a finite measure space with a right-continuous filtration, an adapted process with càdlàg paths
is locally of class D as soon as its values at bounded stopping times are integrable
(`MeasureTheory.StronglyAdapted.locally_isClassD_of_integrable_stoppedValue`). The process is
stopped at the infimum `ρ` of the times at which its norm is strictly above `n`. Strictly before `ρ`
it is bounded by `n`, so up to a time `T` the stopped process is bounded by `n` plus the norm of `X`
at the bounded stopping time `min ρ T`. The filtration has to be right-continuous, so that `ρ` is a
stopping time, but need not be complete.

This applies to real submartingales, by optional sampling. A real submartingale need not be of class
DL: the negative of an adapted nonnegative continuous local martingale with integrable initial value
which is not a martingale is a submartingale, and is not of class DL. But, for a finite measure and
a right-continuous filtration, every real local submartingale is locally a submartingale of class D
with càdlàg paths. This reduces the Doob–Meyer decomposition of local submartingales to that of
submartingales of class D.

Local martingales with values in a Banach space, and nonnegative local submartingales with values in
a Banach lattice, are locally of class D as soon as the measure is σ-finite on the filtration, which
need not be right-continuous. Indeed martingales and nonnegative submartingales with
right-continuous paths are then of class DL.

## Main statements

For a finite measure and a right-continuous filtration:

* `MeasureTheory.StronglyAdapted.locally_isClassD_of_integrable_stoppedValue`: the criterion.
* `MeasureTheory.Submartingale.locally_isClassD`: a real submartingale with càdlàg paths is locally
  of class D.
* `ProbabilityTheory.isLocalSubmartingale_iff_locally_submartingale_isCadlag_isClassD`: a real
  process is a local submartingale iff it is locally a submartingale of class D with càdlàg paths.

For a filtration on which the measure is σ-finite:

* `ProbabilityTheory.IsLocalSubmartingale.locally_isClassD_of_nonneg`: a nonnegative local
  submartingale with values in a Banach lattice is locally of class D.
* `ProbabilityTheory.isLocalMartingale_iff_locally_martingale_isCadlag_isClassD`: a process
  with values in a Banach space is a local martingale iff it is locally a martingale of class D with
  càdlàg paths.

## Provenance

That local submartingales are locally of class D is also formalized in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file
`BrownianMotion/StochasticIntegral/ClassD.lean` by Rémy Degenne, with code by nick-kuhn, Yongxi Lin,
Etienne Marion, WojciechCzernous, The-Anh Vu-Le and Kexing Ying. There the filtration satisfies the
usual conditions and the proof goes through locally integrable suprema. No code was copied.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.4.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VII.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]

/-- For a right-continuous filtration and a finite measure, an adapted process with càdlàg paths
whose values at bounded stopping times are integrable is locally of class D. The filtration need not
be complete. -/
theorem StronglyAdapted.locally_isClassD_of_integrable_stoppedValue [NormedAddCommGroup E]
    {X : ι → Ω → E} (hX : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω))
    (hint : ∀ (τ : Ω → WithTop ι) (T : ι), IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
      Integrable (stoppedValue X τ) P) :
    Locally (TauCeti.IsClassD · 𝓕 P) 𝓕 X P := by
  borelize ι
  have : TopologicalSpace.MetrizableSpace ι :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable ι
  have hprog := hX.isStronglyProgressive_of_isRightContinuous fun ω ↦ (hc ω).isRightContinuous
  have hρ := hX.isLocalizingSequence_hittingAfter_norm_Ioi (P := P) hc Nat.mono_cast
    tendsto_natCast_atTop_atTop
  refine TauCeti.locally_isClassD_iff_locally_isClassDL.2
    (locally_iff_stopIndicator.2 ⟨_, hρ, fun n ↦ TauCeti.isClassDL_iff.2 fun T ↦ ?_⟩)
  have hρn := hρ.isStoppingTime n
  have hprog' := isStable_iff_stopIndicator.1 𝓕.isStable_isStronglyProgressive X hprog _ hρn
  -- Up to time `T`, the stopped process is bounded by `n` plus the norm of `X` at a bounded time.
  have hbound := (integrable_const (n : ℝ)).add
    (hint _ T (hρn.min_const T) fun _ ↦ min_le_right _ _).norm
  refine TauCeti.uniformIntegrable_of_eNorm_le_of_integrable hbound.eNorm
    (fun σ ↦ ((stronglyMeasurable_stoppedValue_of_le hprog' σ.property.1
      σ.property.2).mono (𝓕.le T)).aestronglyMeasurable) fun σ ↦ ae_of_all _ fun ω ↦ ?_
  refine eNorm_le_iff_norm_le.2 (le_trans ?_ (le_abs_self _))
  exact norm_stopIndicator_le_add_norm_stoppedValue_min n.cast_nonneg
    (fun t ht ↦ not_lt.1 (Function.notMem_of_lt_hittingAfter bot_le ht))
    (WithTop.untopA_le (σ.property.2 ω))

/-- For a right-continuous filtration, which need not be complete, a real submartingale with càdlàg
paths is locally of class D. It need not be of class DL. -/
theorem Submartingale.locally_isClassD {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hc : ∀ ω, IsCadlag (X · ω)) : Locally (TauCeti.IsClassD · 𝓕 P) 𝓕 X P :=
  hX.stronglyAdapted.locally_isClassD_of_integrable_stoppedValue hc fun _ _ hτ hτT ↦
    hX.integrable_stoppedValue_of_ae_isRightContinuous
      (ae_of_all _ fun ω ↦ (hc ω).isRightContinuous) hτ (ae_of_all _ fun _ ↦ bot_le)
      (ae_of_all _ hτT)

end MeasureTheory

namespace ProbabilityTheory

section RightContinuous

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] {X : ι → Ω → ℝ}

/-- For a right-continuous filtration, which need not be complete, a real process is a local
submartingale if and only if it is locally a submartingale of class D with càdlàg paths. -/
theorem isLocalSubmartingale_iff_locally_submartingale_isCadlag_isClassD :
    IsLocalSubmartingale X 𝓕 P ↔ Locally (fun Y ↦ (Submartingale Y 𝓕 P ∧ ∀ ω, IsCadlag (Y · ω)) ∧
      TauCeti.IsClassD Y 𝓕 P) 𝓕 X P := by
  refine ⟨fun hX ↦ ?_, fun h ↦ isLocalSubmartingale_iff.2 h.left⟩
  have hs := 𝓕.isStable_submartingale_isCadlag (P := P)
  have hD := 𝓕.isStable_isClassD (E := ℝ) P
  exact (hs.and hD).locally_induction' (fun Y hY ↦ (hs.locally_and_iff hD).2
    ⟨.of_prop hY, hY.1.locally_isClassD hY.2⟩) (isLocalSubmartingale_iff.1 hX)

/-- For a right-continuous filtration, which need not be complete, a real local submartingale is
locally of class D. -/
theorem IsLocalSubmartingale.locally_isClassD (hX : IsLocalSubmartingale X 𝓕 P) :
    Locally (TauCeti.IsClassD · 𝓕 P) 𝓕 X P :=
  (isLocalSubmartingale_iff_locally_submartingale_isCadlag_isClassD.1 hX).right

end RightContinuous

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [SigmaFiniteFiltration P 𝓕] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : ι → Ω → E}

/-- A local submartingale with values in a Banach lattice, almost surely nonnegative at each time,
is locally of class D. Nothing is assumed of the filtration, except that `P` is σ-finite on it. -/
theorem IsLocalSubmartingale.locally_isClassD_of_nonneg [Lattice E] [HasSolidNorm E]
    [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] (hX : IsLocalSubmartingale X 𝓕 P)
    (h0 : ∀ t, 0 ≤ᵐ[P] X t) :
    Locally (TauCeti.IsClassD · 𝓕 P) 𝓕 X P := by
  -- As almost every path is right-continuous, almost every path is nonnegative at all times.
  have h0' : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω :=
    TauCeti.Probability.ae_forall_mem_of_isClosed_of_isRightContinuous isClosed_Ici h0
      (hX.ae_isCadlag.mono fun _ h ↦ h.isRightContinuous)
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 (isLocalSubmartingale_iff.1 hX)
  refine TauCeti.locally_isClassD_iff_locally_isClassDL.2
    (locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩)
  exact (h n).1.isClassDL_of_ae_isRightContinuous
    (ae_of_all _ fun ω ↦ ((h n).2 ω).isRightContinuous) (Z := 0)
    (fun _ ↦ integrable_zero _ _ _) fun _ t _ ↦ ae_nonneg_stopIndicator h0' (τ n) t

/-- A process with values in a Banach space is a local martingale if and only if it is locally a
martingale of class D with càdlàg paths. Nothing is assumed of the filtration, except that `P` is
σ-finite on it. -/
theorem isLocalMartingale_iff_locally_martingale_isCadlag_isClassD :
    IsLocalMartingale X 𝓕 P ↔ Locally (fun Y ↦ (Martingale Y 𝓕 P ∧ ∀ ω, IsCadlag (Y · ω)) ∧
      TauCeti.IsClassD Y 𝓕 P) 𝓕 X P := by
  -- Martingales with càdlàg paths are preserved by stopping at a deterministic time `v`.
  have hstop (Y : ι → Ω → E) (hY : Martingale Y 𝓕 P ∧ ∀ ω, IsCadlag (Y · ω)) (v : ι) :
      Martingale (stopIndicator (fun _ ↦ v) Y) 𝓕 P ∧
        ∀ ω, IsCadlag (stopIndicator (fun _ ↦ v) Y · ω) := by
    refine ⟨?_, isStable_iff_stopIndicator.1 𝓕.isStable_isCadlag Y hY.2 _
      (isStoppingTime_const 𝓕 v)⟩
    rcases eq_bot_or_bot_lt v with rfl | hv
    · simpa using martingale_zero E 𝓕 P
    · rw [stopIndicator_eq_stoppedProcess fun _ ↦ WithTop.coe_lt_coe.2 hv]
      convert hY.1.const_min v using 1
      ext t ω
      simp only [stoppedProcess, min_comm v, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
  exact ⟨fun hX ↦ (TauCeti.locally_and_isClassD_iff_locally_and_isClassDL hstop).2
    ((isLocalMartingale_iff.1 hX).mono fun Y hY ↦ ⟨hY, hY.1.isClassDL_of_ae_isRightContinuous
      (ae_of_all _ fun ω ↦ (hY.2 ω).isRightContinuous)⟩), fun h ↦ isLocalMartingale_iff.2 h.left⟩

end ProbabilityTheory
