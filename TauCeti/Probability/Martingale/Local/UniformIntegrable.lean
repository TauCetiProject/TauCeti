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
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Martingale.LpLimit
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

There is also a version on a finite horizon: an adapted local martingale whose values at the
stopping times bounded by `T` are uniformly integrable is a martingale up to time `T`. In particular
an adapted local martingale of class DL is a martingale. No path regularity is needed here either.
If the paths are almost surely right-continuous, it is enough to consider stopping times with
countable range.

## Main results

* `MeasureTheory.StronglyAdapted.martingale_of_uniformIntegrable_stopIndicator`: the criterion in
  terms of the stopped stages.
* `MeasureTheory.StronglyAdapted.martingale_stoppedProcess_of_uniformIntegrable_stoppedValue`: the
  criterion in terms of the values at stopping times bounded by `T`.
* `martingale_stoppedProcess_of_uniformIntegrable_stoppedValue_of_countable_range`, in the namespace
  `MeasureTheory.StronglyAdapted`: for right-continuous paths, the criterion in terms of the values
  at countable-range stopping times bounded by `T`.
* `TauCeti.IsClassDL.martingale_of_locally_martingale`: an adapted local martingale of class DL is a
  martingale.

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

/-- Let `X` be an adapted local martingale. If its values at the stopping times bounded by `T` are
uniformly integrable in `Lᵖ`, for some `1 ≤ p < ∞`, then `X` stopped at `T` is a martingale. The
paths need not be regular. -/
theorem martingale_stoppedProcess_of_uniformIntegrable_stoppedValue {T : ι}
    (hX : StronglyAdapted ℱ X) (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ X P)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hUI : UniformIntegrable (fun τ : TauCeti.BoundedStoppingTime ℱ T ↦ stoppedValue X τ.val) p P) :
    Martingale (MeasureTheory.stoppedProcess X fun _ ↦ T) ℱ P := by
  obtain ⟨ρ, hρ, hρM⟩ := locally_iff_stopIndicator.1 hM
  have hTc : (range fun _ : Ω ↦ (T : WithTop ι)).Countable :=
    (countable_singleton _).mono range_const_subset
  have hstage (n : ℕ) :
      Martingale (stopIndicator (ρ n) (MeasureTheory.stoppedProcess X fun _ ↦ T)) ℱ P := by
    rw [stopIndicator_stoppedProcess]
    exact (hρM n).stoppedProcess_of_countable_range (isStoppingTime_const ℱ T) hTc
  refine martingale_of_uniformIntegrable_stopIndicator
    (hX.stoppedProcess_of_countable_range (isStoppingTime_const ℱ T) hTc)
    hρ.toIsPreLocalizingSequence hstage hp hp_top fun t ↦ ?_
  -- the stage at time `t` is dominated by the value of `X` at the time `t ∧ T ∧ ρ n`
  let σ (n : ℕ) : TauCeti.BoundedStoppingTime ℱ T :=
    ⟨fun ω ↦ min (min (t : WithTop ι) T) (ρ n ω),
      ((isStoppingTime_const ℱ t).min (isStoppingTime_const ℱ T)).min (hρ.isStoppingTime n),
      fun ω ↦ (min_le_left _ _).trans (min_le_right _ _)⟩
  refine (hUI.comp σ).ae_mono (fun n ↦ ((hstage n).integrable t).aestronglyMeasurable)
    fun n ↦ .of_forall fun ω ↦ ?_
  rw [stopIndicator_stoppedProcess, stoppedProcess_stopIndicator_apply]
  split_ifs
  · simp only [Function.comp_apply, stoppedValue, σ, le_refl]
  · simp

/-- Let `X` be an adapted local martingale with almost surely right-continuous paths. If its values
at the countable-range stopping times bounded by `T` are uniformly integrable in `Lᵖ`, for some
`1 ≤ p < ∞`, then `X` stopped at `T` is a martingale. -/
theorem martingale_stoppedProcess_of_uniformIntegrable_stoppedValue_of_countable_range
    [SecondCountableTopology ι] {T : ι} (hX : StronglyAdapted ℱ X)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ X P)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hUI : UniformIntegrable (fun τ : {τ : TauCeti.BoundedStoppingTime ℱ T //
      (range τ.val).Countable} ↦ stoppedValue X τ.val.val) p P) :
    Martingale (MeasureTheory.stoppedProcess X fun _ ↦ T) ℱ P :=
  hX.martingale_stoppedProcess_of_uniformIntegrable_stoppedValue hM hp hp_top
    (TauCeti.uniformIntegrable_stoppedValue_of_countable_range hc hUI)

/-- An adapted local martingale of class DL is a martingale. The paths need not be regular. -/
theorem _root_.TauCeti.IsClassDL.martingale_of_locally_martingale (hD : TauCeti.IsClassDL X ℱ P)
    (hX : StronglyAdapted ℱ X) (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ X P) :
    Martingale X ℱ P :=
  ⟨hX, fun {_ t} hst ↦ (hX.martingale_stoppedProcess_of_uniformIntegrable_stoppedValue hM le_rfl
    ENNReal.one_ne_top (hD.uniformIntegrable t)).condExp_ae_eq_of_stoppedProcess_const_coe hst⟩

end MeasureTheory.StronglyAdapted
