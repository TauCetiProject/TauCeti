/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import TauCeti.Probability.Martingale.ClassD
public import TauCeti.Probability.Process.StopIndicator
import TauCeti.Data.Set.Countable
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Martingale.Local.Dominated
import TauCeti.Probability.Martingale.LpLimit
import TauCeti.Probability.Process.CountableLevelLocalizer
import TauCeti.Probability.Process.LocalProperty

/-!
# Uniformly integrable localizations of martingales

A strongly adapted process whose native stopped stages are martingales is a true
martingale if, at each deterministic time, those stages are uniformly integrable in
`Lᵖ`, for `1 ≤ p < ∞`. Its values then belong to `Lᵖ` as well. The criterion is useful
when moment estimates for localized stochastic integrals or stochastic exponentials
must be passed to the unstopped process.

The stopped stages retain Mathlib's indicator of the event that the stopping time
is positive. No path regularity or usual filtration conditions are needed, and the
stopping times need only tend to infinity almost surely, not be monotone. Strong
adaptation of the original process remains an explicit hypothesis: almost-sure
limits alone do not imply literal adaptation on a raw filtration.

Uniform integrability is required separately at every fixed time, not uniformly
over the entire time axis. The conclusion does not assert class D or a terminal
value at infinite time.

For a process with almost surely continuous paths there is a version on a finite horizon `[0, T]`:
an adapted local martingale whose values at the countable-range stopping times bounded by `T` are
uniformly integrable is a martingale up to time `T`.

## Main results

* `MeasureTheory.StronglyAdapted.martingale_of_uniformIntegrable_stopIndicator`: the criterion in
  terms of the stopped stages.
* `MeasureTheory.StronglyAdapted.martingale_stoppedProcess_of_uniformIntegrable_stoppedValue`: the
  criterion in terms of the values at stopping times bounded by `T`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second
  edition, Chapter 1, §5 (local martingales).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ι mΩ} {X : ι → Ω → E} {τ : ℕ → Ω → WithTop ι} {p : ℝ≥0∞}

namespace ProbabilityTheory.IsPreLocalizingSequence

/-- Uniform `Lᵖ` integrability of native stopped stages at a fixed time gives an `Lᵖ` value
of the original process, for a nonzero exponent. No adaptation or martingale hypothesis is
required. -/
theorem memLp_of_uniformIntegrable_stopIndicator [NormedAddCommGroup E]
    (hτ : IsPreLocalizingSequence ℱ τ P) (hp : p ≠ 0) {t : ι}
    (hUI : UniformIntegrable (fun n ↦ stopIndicator (τ n) X t) p P) :
    MemLp (X t) p P :=
  hUI.memLp_of_ae_tendsto (hτ.ae_tendsto_stopIndicator X t) hp

end ProbabilityTheory.IsPreLocalizingSequence

namespace MeasureTheory.StronglyAdapted

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure P]

/-- Uniform `Lᵖ` integrability of the native stopped martingale stages at every fixed
 time upgrades a strongly adapted local process to a martingale.
 The stages include the positive-stopping-time indicator, so no initial-value
 integrability assumption is hidden in the localization convention. -/
theorem martingale_of_uniformIntegrable_stopIndicator
    (hX : StronglyAdapted ℱ X) (hτ : IsPreLocalizingSequence ℱ τ P)
    (hM : ∀ n, Martingale (stopIndicator (τ n) X) ℱ P)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hUI : ∀ t, UniformIntegrable (fun n ↦ stopIndicator (τ n) X t) p P) :
    Martingale X ℱ P := by
  let Y := fun n ↦ stopIndicator (τ n) X
  have hLp (t : ι) : MemLp (X t) p P :=
    hτ.memLp_of_uniformIntegrable_stopIndicator (zero_lt_one.trans_le hp).ne' (hUI t)
  have hconv (t : ι) :
      Tendsto (fun n ↦ eLpNorm (Y n t - X t) p P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae hp hp_top (fun n ↦ (hUI t).aestronglyMeasurable n)
      (hLp t) (hUI t).unifIntegrable (hτ.ae_tendsto_stopIndicator X t)
  -- On a finite measure space, Lᵖ convergence with p ≥ 1 implies L¹ convergence.
  have hconv₁ (t : ι) :
      Tendsto (fun n ↦ eLpNorm (Y n t - X t) 1 P) atTop (𝓝 0) :=
    MeasureTheory.tendsto_eLpNorm_zero_of_exponent_le hp (hconv t)
  exact martingale_of_tendsto_eLpNorm_one hM hX hconv₁

/-- Let `X` be an adapted local martingale with almost surely continuous paths. If its values at the
countable-range stopping times bounded by `T` are uniformly integrable in `Lᵖ`, for some
`1 ≤ p < ∞`, then `X` stopped at `T` is a martingale. In particular this holds for `X` of class DL.
On a densely ordered index, the condition `hcov` on covering pairs is void. -/
theorem martingale_stoppedProcess_of_uniformIntegrable_stoppedValue {ι Ω E : Type*}
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : ι → Ω → E} {p : ℝ≥0∞} {T : ι}
    (hX : StronglyAdapted ℱ X) (hc : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hcov : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → X t ω = X s ω)
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ X P) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hUI : UniformIntegrable (fun τ : {τ : TauCeti.BoundedStoppingTime ℱ T //
      (range τ.val).Countable} ↦ stoppedValue X τ.val.val) p P) :
    Martingale (MeasureTheory.stoppedProcess X fun _ ↦ T) ℱ P := by
  obtain ⟨ρ, hρ, hcount, hb⟩ :=
    hX.exists_isLocalizingSequence_countable_range_norm_stopIndicator_le hc hcov
  have hTc : (range fun _ : Ω ↦ (T : WithTop ι)).Countable :=
    (countable_singleton _).mono range_const_subset
  have hcomm (n : ℕ) : stopIndicator (ρ n) (MeasureTheory.stoppedProcess X fun _ ↦ T) =
      MeasureTheory.stoppedProcess (stopIndicator (ρ n) X) fun _ ↦ T := by
    rw [stopIndicator_eq_indicator', stopIndicator_eq_indicator', stoppedProcess_indicator_comm',
      stoppedProcess_stoppedProcess, stoppedProcess_stoppedProcess, inf_comm]
  refine martingale_of_uniformIntegrable_stopIndicator (p := p)
    (hX.stoppedProcess_of_countable_range (isStoppingTime_const ℱ T) hTc)
    hρ.toIsPreLocalizingSequence (fun n ↦ ?_) hp hp_top fun t ↦ ?_
  · -- the stages of `X` are bounded local martingales
    have hτ := hρ.isStoppingTime n
    rw [hcomm]
    exact ((hX.stopIndicator_of_countable_range hτ
      (hcount n)).martingale_of_locally_martingale_of_bounded
        (hM.martingale_stopIndicator_of_countable_range hτ (hcount n)) fun t ↦
          ⟨_, hb.mono fun ω h s _ ↦ (h n s).2⟩).stoppedProcess_of_countable_range
            (isStoppingTime_const ℱ T) hTc
  · -- the stage at time `t` is dominated by the value of `X` at the time `t ∧ T ∧ ρ n`
    let σ (n : ℕ) : {τ : TauCeti.BoundedStoppingTime ℱ T // (range τ.val).Countable} :=
      ⟨⟨fun ω ↦ min (min (t : WithTop ι) T) (ρ n ω),
        ((isStoppingTime_const ℱ t).min (isStoppingTime_const ℱ T)).min (hρ.isStoppingTime n),
        fun ω ↦ (min_le_left _ _).trans (min_le_right _ _)⟩,
        ((countable_singleton (min (t : WithTop ι) T)).mono
          range_const_subset).range_comp₂ (hcount n) min⟩
    have hval (n : ℕ) (ω : Ω) : stopIndicator (ρ n) (MeasureTheory.stoppedProcess X fun _ ↦ T) t ω =
        if ⊥ < ρ n ω then stoppedValue X (σ n).val.val ω else 0 := by
      rw [hcomm, stoppedProcess_stopIndicator_apply]
      rfl
    refine (hUI.comp σ).ae_mono (fun n ↦ ?_) fun n ↦ .of_forall fun ω ↦ ?_
    · rw [hcomm]
      exact (((hX.stopIndicator_of_countable_range (hρ.isStoppingTime n)
        (hcount n)).stoppedProcess_of_countable_range (isStoppingTime_const ℱ T) hTc t).mono
          (ℱ.le t)).aestronglyMeasurable
    · rw [hval]
      split_ifs
      · exact le_rfl
      · simp

end MeasureTheory.StronglyAdapted
