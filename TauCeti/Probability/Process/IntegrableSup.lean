/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Probability.Process.LocalProperty
import TauCeti.Algebra.Notation.Indicator
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.StopIndicator
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.Stopping

/-!
# Processes with integrable running supremum

For a process `X` indexed by a linear order, the running supremum is the process
`(t, ω) ↦ ⨆ s ≤ t, ‖X s ω‖ₑ`, with values in `[0, ∞]`. It is a supremum over an uncountable set of
times in general, so its measurability is a condition on `X`. This file defines

* `TauCeti.HasStronglyMeasurableSupProcess X`: the running supremum is jointly strongly measurable;
* `TauCeti.HasIntegrableSup X P`: moreover the running supremum at each time has finite integral;
* `TauCeti.HasLocallyIntegrableSup X ℱ P`: `X` has integrable supremum locally, that is, along a
  localizing sequence of stopping times.

An integrable supremum dominates the values of `X` at all stopping times bounded by a given time,
which makes a progressive process `X` a process of class DL
(`TauCeti.HasIntegrableSup.isClassDL`). The local version is the integrability condition put on the
increasing process of the Doob–Meyer decomposition of a local submartingale.

## Main results

* `TauCeti.HasIntegrableSup.of_monotone`: a jointly measurable nonnegative real process with
  nondecreasing paths and integrable values has integrable supremum.
* `MeasureTheory.StronglyMeasurable.hasLocallyIntegrableSup_iff_locally_integrable_of_monotone`: a
  jointly measurable nonnegative real process with nondecreasing paths has locally integrable
  supremum iff it is locally integrable at every time. More generally this holds for the processes
  in a normed group whose norm is nondecreasing in time
  (`StronglyMeasurable.hasLocallyIntegrableSup_iff_locally_integrable_of_monotone_norm`).
* `TauCeti.HasIntegrableSup.integrable`: a process with integrable supremum and almost everywhere
  strongly measurable values is integrable at each time.
* `TauCeti.HasIntegrableSup.neg`, `TauCeti.HasIntegrableSup.const_smul`, and the same for the two
  other conditions: they are preserved by negation and by scalar multiplication.
* `MeasureTheory.Filtration.isStable_hasStronglyMeasurableSupProcess`,
  `MeasureTheory.Filtration.isStable_hasIntegrableSup`,
  `MeasureTheory.Filtration.isStable_hasLocallyIntegrableSup`: these properties are stable under
  stopping.
* `ProbabilityTheory.IsLocalizingSequence.hasLocallyIntegrableSup_of_eNorm_le`: let `P` be σ-finite
  on the initial σ-algebra, and let `(ρ n)` be a localizing sequence such that almost surely, for
  every `n`, the norm of `X` is at most a finite constant (depending on `n`) before `ρ n`. If
  the running supremum of `X` is jointly measurable and the norm of `X` at `min (ρ n) t` has finite
  integral for all `n` and `t`, then `X` has locally integrable supremum.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.4, for the classes D and DL that an integrable supremum controls.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne:
file `BrownianMotion/StochasticIntegral/ClassD.lean` by Rémy Degenne, with code by nick-kuhn,
Yongxi Lin, Etienne Marion, WojciechCzernous, The-Anh Vu-Le and Kexing Ying, declarations
`HasStronglyMeasurableSupProcess`, `HasIntegrableSup`, `HasLocallyIntegrableSup`,
`hasIntegrableSup_of_monotone` and the stability of the three classes.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [LinearOrder ι]
  [NormedAddCommGroup E] {X : ι → Ω → E}
  {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]

variable [MeasurableSpace ι]

/-- The running supremum `(t, ω) ↦ ⨆ s ≤ t, ‖X s ω‖ₑ` of the process `X` is strongly measurable on
`ι × Ω`. -/
def HasStronglyMeasurableSupProcess [MeasurableSpace Ω] (X : ι → Ω → E) : Prop :=
  StronglyMeasurable fun p : ι × Ω ↦ ⨆ s ≤ p.1, ‖X s p.2‖ₑ

/-- Unfolding the strong measurability of the running supremum. -/
theorem hasStronglyMeasurableSupProcess_iff : HasStronglyMeasurableSupProcess X ↔
    StronglyMeasurable fun p : ι × Ω ↦ ⨆ s ≤ p.1, ‖X s p.2‖ₑ :=
  Iff.rfl

/-- A process `X` has **integrable supremum** when its running supremum is jointly strongly
measurable and, at every time `t`, the random variable `ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ` is integrable. -/
structure HasIntegrableSup (X : ι → Ω → E) (P : Measure Ω) : Prop where
  /-- The running supremum is jointly strongly measurable. -/
  hasStronglyMeasurableSupProcess : HasStronglyMeasurableSupProcess X
  /-- The running supremum at each time is integrable. -/
  integrable_biSup (t : ι) : Integrable (fun ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ) P

/-- A process `X` has **locally integrable supremum** when the processes `1_{τₙ > ⊥} X^{τₙ}` have
integrable supremum, for some localizing sequence `(τₙ)`. -/
def HasLocallyIntegrableSup [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    (X : ι → Ω → E) (ℱ : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  Locally (HasIntegrableSup · P) ℱ X P

/-- Unfolding the local integrability of the supremum. -/
theorem hasLocallyIntegrableSup_iff [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    {ℱ : Filtration ι mΩ} :
    HasLocallyIntegrableSup X ℱ P ↔ Locally (HasIntegrableSup · P) ℱ X P :=
  Iff.rfl

namespace HasStronglyMeasurableSupProcess

/-- A process which does not depend on time and is strongly measurable has a strongly measurable
running supremum. -/
theorem const {ξ : Ω → E} (hξ : StronglyMeasurable ξ) :
    HasStronglyMeasurableSupProcess fun _ : ι ↦ ξ := by
  have h (t : ι) (ω : Ω) : ⨆ s ≤ t, ‖ξ ω‖ₑ = ‖ξ ω‖ₑ := biSup_const (s := Set.Iic t) ⟨t, le_rfl⟩
  simp only [hasStronglyMeasurableSupProcess_iff, h]
  exact (hξ.eNorm.comp measurable_snd).stronglyMeasurable

/-- The running supremum at a fixed time is measurable. -/
theorem measurable_biSup (hX : HasStronglyMeasurableSupProcess X) (t : ι) :
    Measurable fun ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ :=
  StronglyMeasurable.measurable hX |>.comp measurable_prodMk_left

/-- The opposite of a process with strongly measurable running supremum has strongly measurable
running supremum. -/
protected theorem neg (hX : HasStronglyMeasurableSupProcess X) :
    HasStronglyMeasurableSupProcess (-X) := by
  simpa only [hasStronglyMeasurableSupProcess_iff, Pi.neg_apply, eNorm_neg] using hX

/-- A scalar multiple of a process with strongly measurable running supremum has strongly
measurable running supremum. -/
protected theorem const_smul (hX : HasStronglyMeasurableSupProcess X) (c : 𝕜) :
    HasStronglyMeasurableSupProcess (c • X) := by
  simp only [hasStronglyMeasurableSupProcess_iff, Pi.smul_apply, eNorm_smul, ← ENNReal.mul_iSup]
  exact (StronglyMeasurable.measurable hX |>.const_mul _).stronglyMeasurable

/-- Restricting a process to a measurable set of sample points preserves the strong measurability
of its running supremum. -/
theorem indicator (hX : HasStronglyMeasurableSupProcess X) {A : Set Ω} (hA : MeasurableSet A) :
    HasStronglyMeasurableSupProcess fun t ↦ A.indicator (X t) := by
  have h : (fun p : ι × Ω ↦ ⨆ s ≤ p.1, ‖A.indicator (X s) p.2‖ₑ) =
      Function.uncurry fun t ↦ A.indicator fun ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ := by
    ext ⟨t, ω⟩
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [hasStronglyMeasurableSupProcess_iff, h, Set.uncurry_indicator, Function.uncurry_def]
  exact StronglyMeasurable.indicator hX (measurable_snd hA)

/-- Stopping a process at a measurable random time preserves the strong measurability of its running
supremum. -/
theorem stoppedProcess [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [BorelSpace ι] (hX : HasStronglyMeasurableSupProcess X)
    {τ : Ω → WithTop ι} (hτ : Measurable τ) :
    HasStronglyMeasurableSupProcess (stoppedProcess X τ) := by
  have h : (fun p : ι × Ω ↦ ⨆ s ≤ p.1, ‖MeasureTheory.stoppedProcess X τ s p.2‖ₑ) =
      Function.uncurry
        (MeasureTheory.stoppedProcess (fun t ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ) τ) := by
    ext ⟨t, ω⟩
    rw [biSup_eNorm_stoppedProcess, Function.uncurry_apply_pair, stoppedProcess_apply]
  rw [hasStronglyMeasurableSupProcess_iff, h]
  refine StronglyMeasurable.uncurry_stoppedProcess ?_ hτ
  simpa only [Function.uncurry_def] using hasStronglyMeasurableSupProcess_iff.1 hX

end HasStronglyMeasurableSupProcess

namespace HasIntegrableSup

/-- The running supremum of a process with integrable supremum has finite integral at each time. -/
theorem lintegral_biSup_lt_top (hX : HasIntegrableSup X P) (t : ι) :
    ∫⁻ ω, ⨆ s ≤ t, ‖X s ω‖ₑ ∂P < ∞ := by
  simpa only [hasFiniteIntegral_def, eNorm_eq_self] using (hX.integrable_biSup t).hasFiniteIntegral

/-- A process with strongly measurable running supremum has integrable supremum as soon as the
running supremum has finite integral at each time. -/
theorem of_lintegral_biSup_lt_top (hX : HasStronglyMeasurableSupProcess X)
    (h : ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖X s ω‖ₑ ∂P < ∞) : HasIntegrableSup X P :=
  ⟨hX, fun t ↦ ⟨(hX.measurable_biSup t).aestronglyMeasurable, by
    simpa only [hasFiniteIntegral_def, eNorm_eq_self] using h t⟩⟩

/-- A process with integrable supremum and almost everywhere strongly measurable values is
integrable at each time. -/
theorem integrable (hX : HasIntegrableSup X P) {t : ι} (ht : AEStronglyMeasurable (X t) P) :
    Integrable (X t) P :=
  (hX.integrable_biSup t).mono_eNorm ht (.of_forall fun ω ↦ by
    simpa only [eNorm_eq_self] using le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖X s ω‖ₑ) t le_rfl)

/-- A jointly strongly measurable process whose norm is nondecreasing in time and whose values are
integrable has integrable supremum. -/
theorem of_monotone_norm (hX : StronglyMeasurable (Function.uncurry X))
    (hX_mono : ∀ ω, Monotone fun t ↦ ‖X t ω‖) (hX_int : ∀ t, Integrable (X t) P) :
    HasIntegrableSup X P := by
  have h (t : ι) (ω : Ω) : ⨆ s ≤ t, ‖X s ω‖ₑ = ‖X t ω‖ₑ :=
    biSup_le_eq_of_monotone (fun _ _ hst ↦ eNorm_le_iff_norm_le.2 (hX_mono ω hst)) t
  refine ⟨?_, fun t ↦ ?_⟩
  · simp only [hasStronglyMeasurableSupProcess_iff, h]
    exact hX.eNorm.stronglyMeasurable
  · simpa only [h] using (hX_int t).eNorm

/-- A jointly strongly measurable nonnegative real process with nondecreasing paths and integrable
values has integrable supremum. -/
theorem of_monotone {A : ι → Ω → ℝ} (hA : StronglyMeasurable (Function.uncurry A))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_nonneg : 0 ≤ A) (hA_int : ∀ t, Integrable (A t) P) :
    HasIntegrableSup A P :=
  of_monotone_norm hA (fun ω ↦ by
    simpa only [Real.norm_of_nonneg (hA_nonneg _ ω)] using hA_mono ω) hA_int

/-- The opposite of a process with integrable supremum has integrable supremum. -/
protected theorem neg (hX : HasIntegrableSup X P) : HasIntegrableSup (-X) P :=
  ⟨hX.hasStronglyMeasurableSupProcess.neg, fun t ↦ by
    simpa only [Pi.neg_apply, eNorm_neg] using hX.integrable_biSup t⟩

/-- A scalar multiple of a process with integrable supremum has integrable supremum. -/
protected theorem const_smul (hX : HasIntegrableSup X P) (c : 𝕜) : HasIntegrableSup (c • X) P :=
  .of_lintegral_biSup_lt_top (hX.hasStronglyMeasurableSupProcess.const_smul c) fun t ↦ by
    simp only [Pi.smul_apply, eNorm_smul, ← ENNReal.mul_iSup]
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    exact ENNReal.mul_lt_top eNorm_lt_top (hX.lintegral_biSup_lt_top t)

/-- Restricting a process with integrable supremum to a measurable set of sample points gives a
process with integrable supremum. -/
theorem indicator (hX : HasIntegrableSup X P) {A : Set Ω} (hA : MeasurableSet A) :
    HasIntegrableSup (fun t ↦ A.indicator (X t)) P :=
  .of_lintegral_biSup_lt_top (hX.hasStronglyMeasurableSupProcess.indicator hA) fun t ↦
    (lintegral_mono fun ω ↦ iSup₂_mono fun s _ ↦ eNorm_indicator_le_eNorm_self (X s) ω).trans_lt
      (hX.lintegral_biSup_lt_top t)

/-- Stopping a process with integrable supremum at a measurable random time gives a process with
integrable supremum. -/
theorem stoppedProcess [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [BorelSpace ι] (hX : HasIntegrableSup X P)
    {τ : Ω → WithTop ι} (hτ : Measurable τ) : HasIntegrableSup (stoppedProcess X τ) P := by
  refine .of_lintegral_biSup_lt_top (hX.hasStronglyMeasurableSupProcess.stoppedProcess hτ)
    fun t ↦ (lintegral_mono fun ω ↦ ?_).trans_lt (hX.lintegral_biSup_lt_top t)
  rw [biSup_eNorm_stoppedProcess]
  exact biSup_mono fun s hs ↦ hs.trans (WithTop.untopA_le (min_le_left _ _))

/-- A process with integrable supremum has locally integrable supremum. -/
theorem hasLocallyIntegrableSup [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    (hX : HasIntegrableSup X P) (ℱ : Filtration ι mΩ) : HasLocallyIntegrableSup X ℱ P :=
  Locally.of_prop hX

end HasIntegrableSup

namespace HasLocallyIntegrableSup

variable [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] {ℱ : Filtration ι mΩ}

/-- The opposite of a process with locally integrable supremum has locally integrable supremum. -/
protected theorem neg (hX : HasLocallyIntegrableSup X ℱ P) :
    HasLocallyIntegrableSup (-X) ℱ P := by
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 (hasLocallyIntegrableSup_iff.1 hX)
  refine hasLocallyIntegrableSup_iff.2 (locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩)
  simpa only [stopIndicator_neg] using (h n).neg

/-- A scalar multiple of a process with locally integrable supremum has locally integrable
supremum. -/
protected theorem const_smul (hX : HasLocallyIntegrableSup X ℱ P) (c : 𝕜) :
    HasLocallyIntegrableSup (c • X) ℱ P := by
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 (hasLocallyIntegrableSup_iff.1 hX)
  refine hasLocallyIntegrableSup_iff.2 (locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩)
  simpa only [stopIndicator_const_smul] using (h n).const_smul c

end HasLocallyIntegrableSup

end TauCeti

namespace MeasureTheory.StronglyMeasurable

open TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] [NormedAddCommGroup E] {X : ι → Ω → E} {ℱ : Filtration ι mΩ}

/-- A jointly strongly measurable process whose norm is nondecreasing in time has locally integrable
supremum iff it is locally integrable at every time. -/
theorem hasLocallyIntegrableSup_iff_locally_integrable_of_monotone_norm
    (hX : StronglyMeasurable (Function.uncurry X))
    (hX_mono : ∀ ω, Monotone fun t ↦ ‖X t ω‖) :
    HasLocallyIntegrableSup X ℱ P ↔ Locally (fun Y ↦ ∀ t, Integrable (Y t) P) ℱ X P := by
  rw [hasLocallyIntegrableSup_iff, locally_iff_stopIndicator, locally_iff_stopIndicator]
  refine exists_congr fun τ ↦ and_congr_right fun hτ ↦ forall_congr' fun n ↦ ?_
  have hm : StronglyMeasurable (Function.uncurry (stopIndicator (τ n) X)) :=
    isStable_iff_stopIndicator.1 ℱ.isStable_stronglyMeasurable_uncurry X hX _ (hτ.isStoppingTime n)
  refine ⟨fun h t ↦ h.integrable (hm.comp_measurable measurable_prodMk_left).aestronglyMeasurable,
    .of_monotone_norm hm fun ω ↦ ?_⟩
  simpa only [stopIndicator_comp _ X _ norm_zero] using
    Monotone.stopIndicator (X := fun t ω ↦ ‖X t ω‖) (τ := τ n) (hX_mono ω)

/-- A jointly strongly measurable nonnegative real process with nondecreasing paths has locally
integrable supremum iff it is locally integrable at every time. -/
theorem hasLocallyIntegrableSup_iff_locally_integrable_of_monotone
    {A : ι → Ω → ℝ} (hA : StronglyMeasurable (Function.uncurry A))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_nonneg : 0 ≤ A) :
    HasLocallyIntegrableSup A ℱ P ↔ Locally (fun B ↦ ∀ t, Integrable (B t) P) ℱ A P :=
  hA.hasLocallyIntegrableSup_iff_locally_integrable_of_monotone_norm fun ω ↦ by
    simpa only [Real.norm_of_nonneg (hA_nonneg _ ω)] using hA_mono ω

end MeasureTheory.StronglyMeasurable

namespace MeasureTheory.Filtration

open TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] [NormedAddCommGroup E] (ℱ : Filtration ι mΩ)

/-- The processes with strongly measurable running supremum are stable under stopping. -/
theorem isStable_hasStronglyMeasurableSupProcess :
    IsStable ℱ fun X : ι → Ω → E ↦ HasStronglyMeasurableSupProcess X := fun _ hX _ hτ ↦
  (hX.indicator (measurableSet_lt measurable_const hτ.measurable')).stoppedProcess hτ.measurable'

/-- The processes with integrable supremum are stable under stopping. -/
theorem isStable_hasIntegrableSup (P : Measure Ω) :
    IsStable ℱ fun X : ι → Ω → E ↦ HasIntegrableSup X P := fun _ hX _ hτ ↦
  (hX.indicator (measurableSet_lt measurable_const hτ.measurable')).stoppedProcess hτ.measurable'

/-- The processes with locally integrable supremum are stable under stopping. -/
theorem isStable_hasLocallyIntegrableSup (P : Measure Ω) :
    IsStable ℱ fun X : ι → Ω → E ↦ HasLocallyIntegrableSup X ℱ P :=
  (ℱ.isStable_hasIntegrableSup P).locally

end MeasureTheory.Filtration

/-- Let `(ρ n)` be a localizing sequence such that almost surely the norm of `X` is at most a finite
constant `a n` before `ρ n`, and let `P` be σ-finite on the initial σ-algebra. If the running
supremum of `X` is jointly measurable and, for all `n` and `t`, the norm of the value of `X` at the
time `min (ρ n) t` has finite integral, then `X` has locally integrable supremum. The constants need
not be integrable, and the values of `X` need not be measurable. -/
theorem ProbabilityTheory.IsLocalizingSequence.hasLocallyIntegrableSup_of_eNorm_le
    {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {P : Measure Ω} [SigmaFinite (P.trim (ℱ.le ⊥))] [NormedAddCommGroup E]
    {X : ι → Ω → E} {ρ : ℕ → Ω → WithTop ι} (hρ : IsLocalizingSequence ℱ ρ P)
    (hX : TauCeti.HasStronglyMeasurableSupProcess X) {a : ℕ → ℝ≥0∞} (ha : ∀ n, a n ≠ ∞)
    (hle : ∀ n, ∀ᵐ ω ∂P, ∀ s : ι, s < ρ n ω → ‖X s ω‖ₑ ≤ a n)
    (hint : ∀ n (t : ι), HasFiniteIntegral (stoppedValue X fun ω ↦ min (ρ n ω) t) P) :
    TauCeti.HasLocallyIntegrableSup X ℱ P := by
  -- Localize on events of the initial σ-algebra of finite measure.
  set S := spanningSets (P.trim (ℱ.le ⊥))
  have hS (n : ℕ) : MeasurableSet[ℱ ⊥] (S n) := measurableSet_spanningSets _ n
  refine TauCeti.hasLocallyIntegrableSup_iff.2 (hρ.locally_of_indicator hS
    (monotone_spanningSets _) (.of_forall (eventually_mem_spanningSets _)) fun n ↦
      .of_lintegral_biSup_lt_top (.indicator (isStable_iff_stopIndicator.1
        ℱ.isStable_hasStronglyMeasurableSupProcess X hX _ (hρ.isStoppingTime n))
          (ℱ.le ⊥ _ (hS n))) fun t ↦ ?_)
  -- only the value at `ρ n` is not controlled by `a n`
  have hbound : ∀ᵐ ω ∂P, ⨆ s ≤ t, ‖(S n).indicator (stopIndicator (ρ n) X s) ω‖ₑ ≤
      (S n).indicator (fun _ ↦ a n) ω + ‖stoppedValue X (fun ω ↦ min (ρ n ω) t) ω‖ₑ := by
    filter_upwards [hle n] with ω hω
    by_cases hωS : ω ∈ S n
    · simp only [Set.indicator_of_mem hωS]
      refine (iSup₂_mono fun s _ ↦ ?_).trans (iSup_eNorm_stoppedProcess_le_add hω)
      rw [stopIndicator_eq_indicator]
      exact eNorm_indicator_le_eNorm_self _ _
    · simp [Set.indicator_of_notMem hωS]
  refine (lintegral_mono_ae hbound).trans_lt ?_
  rw [lintegral_add_left (measurable_const.indicator (ℱ.le ⊥ _ (hS n))),
    lintegral_indicator_const (ℱ.le ⊥ _ (hS n))]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ha n).lt_top
    (measure_spanningSets_trim_lt_top (ℱ.le ⊥) P n), hint n t⟩
