/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Probability.Process.LocalProperty
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import TauCeti.Algebra.Notation.Indicator
import TauCeti.Analysis.Normed.Group.ENorm
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.LocalProperty.Path
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StopIndicator
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.Process.SupremumProcess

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
* `TauCeti.HasIntegrableSup.add`, `TauCeti.HasIntegrableSup.sub`,
  `TauCeti.HasLocallyIntegrableSup.add`, `TauCeti.HasLocallyIntegrableSup.sub`: sums and differences
  of processes with (locally) integrable supremum have (locally) integrable supremum, as soon as
  their running supremum is (locally) strongly measurable. This holds if the sum or difference is
  strongly progressive, the filtration is complete, the measure is s-finite and the time index is
  standard Borel and second-countable, by
  `MeasureTheory.IsStronglyProgressive.stronglyMeasurable_uncurry_biSup_eNorm_le`. It is not
  automatic: if `Y t ω` is `1` for `ω` in a non-measurable set `N` and `-1` otherwise, then `Y` has
  the constant running supremum `1`, but that of `1 + Y` is `2 * 1_N`.
* `TauCeti.SigmaIntegrable.hasLocallyIntegrableSup_const`: a process constant in time, whose running
  supremum is locally strongly measurable and whose value is σ-integrable with respect to the
  initial σ-algebra, has locally integrable supremum. If the measure is σ-finite on the initial
  σ-algebra, this applies to every value which is strongly measurable at the initial time
  (`MeasureTheory.StronglyMeasurable.hasLocallyIntegrableSup_const`).
* `TauCeti.HasIntegrableSup.sub_bot`, `TauCeti.HasLocallyIntegrableSup.sub_bot`: if `X` has
  (locally) integrable supremum, so does `X - X ⊥`, as soon as the running supremum of `X - X ⊥` is
  (locally) strongly measurable. This holds if `X` is (locally) strongly progressive, the filtration
  is complete, the measure is s-finite and the time index is standard Borel and second-countable
  (`MeasureTheory.IsStronglyProgressive.hasStronglyMeasurableSupProcess_sub_bot`,
  `ProbabilityTheory.Locally.locally_hasStronglyMeasurableSupProcess_sub_bot`).
* `TauCeti.HasLocallyIntegrableSup.of_sub_bot`: conversely, if `X - X ⊥` has locally integrable
  supremum, so does `X`, as soon as its running supremum is locally strongly measurable and `X ⊥` is
  σ-integrable with respect to the initial σ-algebra.
* `ProbabilityTheory.Locally.hasLocallyIntegrableSup_sub_bot_iff_of_sigmaIntegrable`: under the
  assumptions above on the filtration, the measure and the time index, a locally strongly
  progressive process `X`, with `X ⊥` σ-integrable with respect to the initial σ-algebra, has
  locally integrable supremum if and only if `X - X ⊥` does. If the measure is σ-finite on the
  initial σ-algebra, there is no condition on `X ⊥`
  (`ProbabilityTheory.Locally.hasLocallyIntegrableSup_sub_bot_iff`).
* For a locally strongly adapted process with right-continuous paths, locally integrable supremum
  is a condition on the lower integrals of the running supremum alone, so it does not depend on the
  σ-algebra on time, which need only contain the open sets.
* `ProbabilityTheory.Locally.hasLocallyIntegrableSup_iff_locally_lintegral_iSup_lt_top`: a process
  whose running supremum is locally strongly measurable has locally integrable supremum if and only
  if, locally, its supremum over all times has finite lower integral.
* `ProbabilityTheory.Locally.locally_ae_monotone_and_lintegral_iSup_lt_top_iff`: a process whose
  running supremum is locally strongly measurable has locally both almost surely nondecreasing paths
  and a supremum over all times with finite lower integral, if and only if it has almost surely
  nondecreasing paths and locally integrable supremum.
* `MeasureTheory.Filtration.isStable_hasStronglyMeasurableSupProcess`,
  `MeasureTheory.Filtration.isStable_hasIntegrableSup`,
  `MeasureTheory.Filtration.isStable_hasLocallyIntegrableSup`: these properties are stable under
  stopping.

The time index is a linear order. The stability under stopping, the closure of locally integrable
suprema under sums and differences, the local results on `X - X ⊥` and the two equivalences for
locally strongly measurable running suprema assume moreover that it has a bottom element and is
second-countable, with its order topology and Borel σ-algebra. The result on locally adapted
right-continuous processes asks instead only that the σ-algebra on time contain the open sets.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.4, for the classes D and DL that an integrable supremum controls.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne:
file `BrownianMotion/StochasticIntegral/ClassD.lean` by Rémy Degenne, with code by nick-kuhn,
Yongxi Lin, Etienne Marion, WojciechCzernous, The-Anh Vu-Le and Kexing Ying, declarations
`HasStronglyMeasurableSupProcess`, `HasIntegrableSup`, `HasLocallyIntegrableSup`,
`hasIntegrableSup_of_monotone`, `hasIntegrableSup_of_lintegral_iSup_lt_top`, `HasIntegrableSup.add`,
`HasLocallyIntegrableSup.sub_bot`, `locally_monotone_lintegral_iff` and the stability of the three
classes.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [LinearOrder ι]
  [NormedAddCommGroup E] {X Y : ι → Ω → E}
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

/-- If a process has a strongly measurable running supremum, so does the process constant in time
equal to its initial value. -/
theorem const_bot [OrderBot ι] (hX : HasStronglyMeasurableSupProcess X) :
    HasStronglyMeasurableSupProcess fun _ : ι ↦ X ⊥ := by
  have h (t : ι) (ω : Ω) : ⨆ s ≤ t, ‖X ⊥ ω‖ₑ = ⨆ s ≤ (⊥ : ι), ‖X s ω‖ₑ :=
    (biSup_const (s := Set.Iic t) ⟨t, le_rfl⟩).trans (by simp)
  simp only [hasStronglyMeasurableSupProcess_iff, h]
  exact ((StronglyMeasurable.measurable hX).comp
    (measurable_prodMk_left.comp measurable_snd)).stronglyMeasurable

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

/-- A process with strongly measurable running supremum has integrable supremum as soon as its
supremum over all times has finite integral. -/
theorem of_lintegral_iSup_lt_top (hX : HasStronglyMeasurableSupProcess X)
    (h : ∫⁻ ω, ⨆ t, ‖X t ω‖ₑ ∂P < ∞) : HasIntegrableSup X P :=
  .of_lintegral_biSup_lt_top hX fun _ ↦
    (lintegral_mono fun ω ↦ iSup₂_le_iSup (· ≤ _) (‖X · ω‖ₑ)).trans_lt h

/-- A process which does not depend on time and whose value is strongly measurable and integrable
has integrable supremum. -/
theorem _root_.MeasureTheory.StronglyMeasurable.hasIntegrableSup_const {ξ : Ω → E}
    (hξ : StronglyMeasurable ξ) (hξ_int : Integrable ξ P) : HasIntegrableSup (fun _ : ι ↦ ξ) P :=
  .of_lintegral_iSup_lt_top (.const hξ) <|
    (lintegral_mono fun _ ↦ iSup_const_le).trans_lt <| by
      simpa only [hasFiniteIntegral_def] using hξ_int.hasFiniteIntegral

/-- If a process has integrable supremum, so does the process constant in time equal to its initial
value. -/
theorem const_bot [OrderBot ι] (hX : HasIntegrableSup X P) :
    HasIntegrableSup (fun _ : ι ↦ X ⊥) P :=
  .of_lintegral_iSup_lt_top hX.hasStronglyMeasurableSupProcess.const_bot <|
    (lintegral_mono fun ω ↦ iSup_le fun _ ↦
      le_iSup₂ (f := fun s (_ : s ≤ ⊥) ↦ ‖X s ω‖ₑ) ⊥ le_rfl).trans_lt (hX.lintegral_biSup_lt_top ⊥)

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

/-- The running supremum of the sum of two processes with integrable supremum has finite integral at
each time, whether or not it is measurable. -/
theorem lintegral_biSup_add_lt_top (hX : HasIntegrableSup X P) (hY : HasIntegrableSup Y P)
    (t : ι) : ∫⁻ ω, ⨆ s ≤ t, ‖X s ω + Y s ω‖ₑ ∂P < ∞ := by
  have h : ∫⁻ ω, (⨆ s ≤ t, ‖X s ω‖ₑ) + ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P < ∞ := by
    simpa only [hasFiniteIntegral_def, Pi.add_apply, eNorm_eq_self] using
      (hX.integrable_biSup t).add' (hY.integrable_biSup t)
  refine (lintegral_mono fun ω ↦ ?_).trans_lt h
  simpa only [iSup_subtype, sub_neg_eq_add, eNorm_neg] using
    iSup_eNorm_sub_le (fun s : {s // s ≤ t} ↦ X s ω) fun s ↦ -Y s ω

/-- The sum of two processes with integrable supremum has integrable supremum, provided its running
supremum is strongly measurable. For a strongly progressive sum, on a complete filtration with an
s-finite measure and a standard Borel second-countable time index, this proviso holds by
`MeasureTheory.IsStronglyProgressive.stronglyMeasurable_uncurry_biSup_eNorm_le`. -/
protected theorem add (hX : HasIntegrableSup X P) (hY : HasIntegrableSup Y P)
    (hXY : HasStronglyMeasurableSupProcess (X + Y)) : HasIntegrableSup (X + Y) P :=
  .of_lintegral_biSup_lt_top hXY (hX.lintegral_biSup_add_lt_top hY)

/-- The difference of two processes with integrable supremum has integrable supremum, provided its
running supremum is strongly measurable. -/
protected theorem sub (hX : HasIntegrableSup X P) (hY : HasIntegrableSup Y P)
    (hXY : HasStronglyMeasurableSupProcess (X - Y)) : HasIntegrableSup (X - Y) P := by
  rw [sub_eq_add_neg] at hXY ⊢
  exact hX.add hY.neg hXY

/-- If a process has integrable supremum, so does its difference with its initial value, provided
the running supremum of this difference is strongly measurable. For a strongly progressive process,
this proviso holds under the assumptions of
`MeasureTheory.IsStronglyProgressive.hasStronglyMeasurableSupProcess_sub_bot`. -/
theorem sub_bot [OrderBot ι] (hX : HasIntegrableSup X P)
    (hX_sup : HasStronglyMeasurableSupProcess (X - fun _ ↦ X ⊥)) :
    HasIntegrableSup (X - fun _ ↦ X ⊥) P :=
  hX.sub hX.const_bot hX_sup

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

/-- A process constant in time, whose running supremum is locally strongly measurable, has locally
integrable supremum if its value is σ-integrable with respect to the initial σ-algebra. The value
need not be integrable. -/
theorem _root_.TauCeti.SigmaIntegrable.hasLocallyIntegrableSup_const {ξ : Ω → E}
    (hξ : SigmaIntegrable (ℱ ⊥) ξ P)
    (hξ_sup : Locally HasStronglyMeasurableSupProcess ℱ (fun _ : ι ↦ ξ) P) :
    HasLocallyIntegrableSup (fun _ : ι ↦ ξ) ℱ P := by
  obtain ⟨A, hA, hA_univ, hξA⟩ := sigmaIntegrable_def.1 hξ
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hξ_sup
  have hB (n : ℕ) : MeasurableSet[ℱ ⊥] (accumulate A n) :=
    MeasurableSet.biUnion (to_countable _) fun i _ ↦ hA i
  refine hτ.locally_of_indicator hB monotone_accumulate (ae_of_all _ fun ω ↦ ?_) fun n ↦ ?_
  · obtain ⟨n, hn⟩ := mem_iUnion.1 (hA_univ.symm ▸ mem_univ ω)
    exact (eventually_ge_atTop n).mono fun m hm ↦ mem_accumulate.2 ⟨n, hm, hn⟩
  refine .of_lintegral_iSup_lt_top ((h n).indicator (ℱ.le ⊥ _ (hB n))) ?_
  have hint : Integrable ((accumulate A n).indicator ξ) P :=
    (integrable_indicator_iff (ℱ.le ⊥ _ (hB n))).2 <|
      (integrableOn_finite_biUnion (finite_Iic n)).2 fun i _ ↦ hξA i
  refine (lintegral_mono fun ω ↦ iSup_le fun t ↦ ?_).trans_lt hint.hasFiniteIntegral
  simp only [stopIndicator_const, indicator_indicator, inter_comm (accumulate A n)]
  rw [← indicator_indicator]
  exact eNorm_indicator_le_eNorm_self _ ω

/-- If the measure is σ-finite on the initial σ-algebra, a process constant in time, whose value is
strongly measurable at the initial time, has locally integrable supremum. The value need not be
integrable. -/
theorem _root_.MeasureTheory.StronglyMeasurable.hasLocallyIntegrableSup_const
    [SigmaFinite (P.trim (ℱ.le ⊥))] {ξ : Ω → E} (hξ : StronglyMeasurable[ℱ ⊥] ξ) :
    HasLocallyIntegrableSup (fun _ : ι ↦ ξ) ℱ P :=
  (hξ.aestronglyMeasurable.sigmaIntegrable (ℱ.le ⊥)).hasLocallyIntegrableSup_const
    (.of_prop (.const (hξ.mono (ℱ.le ⊥))))

/-- If a process has locally integrable supremum, so does the process constant in time equal to its
initial value. -/
theorem const_bot (hX : HasLocallyIntegrableSup X ℱ P) :
    HasLocallyIntegrableSup (fun _ : ι ↦ X ⊥) ℱ P :=
  Locally.const_bot hX fun _ h ↦ h.const_bot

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

/-! ### The σ-algebra on time -/

namespace TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [LinearOrder ι] [OrderBot ι]
  [NormedAddCommGroup E] {ℱ : Filtration ι mΩ}

/-- The processes whose running supremum has finite lower integral at each time are stable under
stopping. No measurability is needed. -/
private theorem isStable_lintegral_biSup_lt_top :
    IsStable ℱ fun Z : ι → Ω → E ↦ ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖Z s ω‖ₑ ∂P < ∞ :=
  isStable_iff_stopIndicator.2 fun Z hZ τ _ t ↦ (lintegral_mono fun ω ↦ iSup₂_le fun s hs ↦
    (eNorm_stopIndicator_le_biSup τ Z s ω).trans <| iSup₂_le fun r hr ↦ iSup_le fun _ ↦
      le_iSup₂ (f := fun r (_ : r ≤ t) ↦ ‖Z r ω‖ₑ) r (hr.trans hs)).trans_lt (hZ t)

end TauCeti

namespace ProbabilityTheory.Locally

open TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  [OpensMeasurableSpace ι] [NormedAddCommGroup E] {X : ι → Ω → E} {ℱ : Filtration ι mΩ}

/-- A process which is locally strongly adapted with right-continuous paths has locally integrable
supremum if and only if, locally, its running supremum has finite lower integral at each time. The
σ-algebra on time need only contain the open sets. The second condition does not involve it, so
neither does the local integrability of the supremum of such a process. -/
theorem hasLocallyIntegrableSup_iff_locally_lintegral_biSup_lt_top_of_isRightContinuous
    (hX : Locally (fun Y ↦ StronglyAdapted ℱ Y ∧ ∀ ω, IsRightContinuous (Y · ω)) ℱ X P) :
    HasLocallyIntegrableSup X ℱ P ↔
      Locally (fun Z ↦ ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖Z s ω‖ₑ ∂P < ∞) ℱ X P := by
  have hstable : IsStable ℱ fun Y : ι → Ω → E ↦
      StronglyAdapted ℱ Y ∧ ∀ ω, IsRightContinuous (Y · ω) :=
    isStable_iff_stopIndicator.2 fun _ hY _ hτ ↦
      ⟨hY.1.stopIndicator hY.2 hτ, fun ω ↦ (hY.2 ω).stopIndicator⟩
  refine ⟨Locally.mono fun _ h ↦ h.lintegral_biSup_lt_top, fun h ↦ ?_⟩
  exact ((hstable.locally_and_iff isStable_lintegral_biSup_lt_top).2 ⟨hX, h⟩).mono fun _ h ↦
    .of_lintegral_biSup_lt_top (hasStronglyMeasurableSupProcess_iff.2 <|
      h.1.1.stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous h.1.2) h.2

end ProbabilityTheory.Locally

/-! ### Operations on processes with locally integrable supremum

In this section the time index is a second-countable linear order with a bottom element, with its
order topology and Borel σ-algebra. The results on `X - X ⊥` for strongly progressive processes
assume moreover that it is standard Borel. -/

namespace TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] [NormedAddCommGroup E] {X Y : ι → Ω → E} {ℱ : Filtration ι mΩ}

/-- A process whose running supremum is locally strongly measurable has locally integrable supremum
if and only if, locally, its running supremum has finite lower integral at each time. -/
theorem _root_.ProbabilityTheory.Locally.hasLocallyIntegrableSup_iff_locally_lintegral_biSup_lt_top
    (hX : Locally HasStronglyMeasurableSupProcess ℱ X P) :
    HasLocallyIntegrableSup X ℱ P ↔
      Locally (fun Z ↦ ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖Z s ω‖ₑ ∂P < ∞) ℱ X P := by
  refine ⟨Locally.mono fun _ h ↦ h.lintegral_biSup_lt_top, fun h ↦ ?_⟩
  exact ((ℱ.isStable_hasStronglyMeasurableSupProcess.locally_and_iff
    isStable_lintegral_biSup_lt_top).2 ⟨hX, h⟩).mono fun _ h ↦ .of_lintegral_biSup_lt_top h.1 h.2

/-- A process whose running supremum is locally strongly measurable has locally integrable supremum
if and only if, locally, its supremum over all times has finite lower integral. -/
theorem _root_.ProbabilityTheory.Locally.hasLocallyIntegrableSup_iff_locally_lintegral_iSup_lt_top
    (hX : Locally HasStronglyMeasurableSupProcess ℱ X P) :
    HasLocallyIntegrableSup X ℱ P ↔
      Locally (fun Z ↦ ∫⁻ ω, ⨆ t, ‖Z t ω‖ₑ ∂P < ∞) ℱ X P := by
  refine ⟨fun h ↦ (hasLocallyIntegrableSup_iff.1 h).mono_of_comp_min fun Z hZ w ↦ ?_,
    fun h ↦ hX.hasLocallyIntegrableSup_iff_locally_lintegral_biSup_lt_top.2 <| h.mono fun Z hZ t ↦
      (lintegral_mono fun ω ↦ iSup₂_le_iSup (· ≤ t) (‖Z · ω‖ₑ)).trans_lt hZ⟩
  exact (lintegral_mono fun ω ↦ iSup_le fun t ↦
    le_iSup₂ (f := fun s (_ : s ≤ w) ↦ ‖Z s ω‖ₑ) _ (min_le_left w t)).trans_lt
      (hZ.lintegral_biSup_lt_top w)

/-- Let `X` be a process whose running supremum is locally strongly measurable. Locally, `X` has
almost surely nondecreasing paths and a supremum over all times with finite lower integral, if and
only if `X` has almost surely nondecreasing paths and locally integrable supremum. -/
theorem _root_.ProbabilityTheory.Locally.locally_ae_monotone_and_lintegral_iSup_lt_top_iff
    [Preorder E] (hX : Locally HasStronglyMeasurableSupProcess ℱ X P) :
    Locally (fun Z ↦ (∀ᵐ ω ∂P, Monotone (Z · ω)) ∧ ∫⁻ ω, ⨆ t, ‖Z t ω‖ₑ ∂P < ∞) ℱ X P ↔
      (∀ᵐ ω ∂P, Monotone (X · ω)) ∧ HasLocallyIntegrableSup X ℱ P := by
  have hstable : IsStable ℱ fun Z : ι → Ω → E ↦ ∫⁻ ω, ⨆ t, ‖Z t ω‖ₑ ∂P < ∞ :=
    isStable_iff_stopIndicator.2 fun Z hZ τ _ ↦ (lintegral_mono fun ω ↦ iSup_le fun t ↦
      eNorm_stopIndicator_le_iSup τ Z t ω).trans_lt hZ
  rw [hX.hasLocallyIntegrableSup_iff_locally_lintegral_iSup_lt_top, ← locally_ae_monotone_iff,
    (ℱ.isStable_ae_monotone P).locally_and_iff hstable]

namespace HasLocallyIntegrableSup

/-- The running supremum of the sum of two processes with locally integrable supremum has locally
finite lower integral at each time, whether or not it is measurable. -/
theorem locally_lintegral_biSup_add_lt_top (hX : HasLocallyIntegrableSup X ℱ P)
    (hY : HasLocallyIntegrableSup Y ℱ P) :
    Locally (fun Z ↦ ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖Z s ω‖ₑ ∂P < ∞) ℱ (X + Y) P :=
  Locally.map₂ (ℱ.isStable_hasIntegrableSup P) (ℱ.isStable_hasIntegrableSup P) hX hY (· + ·)
    (add_zero 0) fun _ _ h h' ↦ h.lintegral_biSup_add_lt_top h'

/-- The sum of two processes with locally integrable supremum has locally integrable supremum,
provided its running supremum is locally strongly measurable. For a strongly progressive sum, on a
complete filtration with an s-finite measure and a standard Borel second-countable time index, this
proviso holds, even without localization, by
`MeasureTheory.IsStronglyProgressive.stronglyMeasurable_uncurry_biSup_eNorm_le`. -/
protected theorem add (hX : HasLocallyIntegrableSup X ℱ P) (hY : HasLocallyIntegrableSup Y ℱ P)
    (hXY : Locally HasStronglyMeasurableSupProcess ℱ (X + Y) P) :
    HasLocallyIntegrableSup (X + Y) ℱ P :=
  hXY.hasLocallyIntegrableSup_iff_locally_lintegral_biSup_lt_top.2 <|
    hX.locally_lintegral_biSup_add_lt_top hY

/-- The difference of two processes with locally integrable supremum has locally integrable
supremum, provided its running supremum is locally strongly measurable. -/
protected theorem sub (hX : HasLocallyIntegrableSup X ℱ P) (hY : HasLocallyIntegrableSup Y ℱ P)
    (hXY : Locally HasStronglyMeasurableSupProcess ℱ (X - Y) P) :
    HasLocallyIntegrableSup (X - Y) ℱ P := by
  rw [sub_eq_add_neg] at hXY ⊢
  exact hX.add hY.neg hXY

/-- If a process has locally integrable supremum, so does its difference with its initial value,
provided the running supremum of this difference is locally strongly measurable. For a process which
is locally strongly progressive, this proviso holds under the assumptions of
`ProbabilityTheory.Locally.locally_hasStronglyMeasurableSupProcess_sub_bot`. -/
theorem sub_bot (hX : HasLocallyIntegrableSup X ℱ P)
    (hX_sup : Locally HasStronglyMeasurableSupProcess ℱ (X - fun _ ↦ X ⊥) P) :
    HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) ℱ P :=
  hX.sub hX.const_bot hX_sup

/-- Let `X` be a process whose running supremum is locally strongly measurable and whose initial
value is σ-integrable with respect to the initial σ-algebra. If `X - X ⊥` has locally integrable
supremum, so does `X`. The initial value need not be integrable. -/
theorem of_sub_bot (hX : HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) ℱ P)
    (hX_sup : Locally HasStronglyMeasurableSupProcess ℱ X P)
    (hX_bot : SigmaIntegrable (ℱ ⊥) (X ⊥) P) : HasLocallyIntegrableSup X ℱ P := by
  simpa only [sub_add_cancel] using
    hX.add (hX_bot.hasLocallyIntegrableSup_const (hX_sup.const_bot fun _ h ↦ h.const_bot))
      (by simpa only [sub_add_cancel] using hX_sup)

end HasLocallyIntegrableSup

section SubBot

variable [StandardBorelSpace ι] [∀ t, (P.trim (ℱ.le t)).IsComplete]

/-- On a complete filtration, for an s-finite measure and a standard Borel second-countable time
index, the difference of a strongly progressive process with its initial value has a strongly
measurable running supremum. -/
theorem _root_.MeasureTheory.IsStronglyProgressive.hasStronglyMeasurableSupProcess_sub_bot
    [SFinite P] (hX : IsStronglyProgressive ℱ X) :
    HasStronglyMeasurableSupProcess (X - fun _ ↦ X ⊥) :=
  (hX.sub (isStronglyPredictable_const_bot (hX.stronglyAdapted ⊥)).isStronglyProgressive)
    |>.stronglyMeasurable_uncurry_biSup_eNorm_le P

/-- On a complete filtration, for an s-finite measure and a standard Borel second-countable time
index, the difference with its initial value of a process which is locally strongly progressive has
locally a strongly measurable running supremum. -/
theorem _root_.ProbabilityTheory.Locally.locally_hasStronglyMeasurableSupProcess_sub_bot [SFinite P]
    (hX : Locally (IsStronglyProgressive ℱ) ℱ X P) :
    Locally HasStronglyMeasurableSupProcess ℱ (X - fun _ ↦ X ⊥) P := by
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hX
  refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩
  simpa only [stopIndicator_sub, stopIndicator_const, stopIndicator_bot] using
    (h n).hasStronglyMeasurableSupProcess_sub_bot (P := P)

/-- Let `X` be a process which is locally strongly progressive for a complete filtration, for a
standard Borel second-countable time index and an s-finite measure, and whose initial value is
σ-integrable with respect to the initial σ-algebra. Then `X` has locally integrable supremum if and
only if `X - X ⊥` does. The initial value need not be integrable. -/
theorem _root_.ProbabilityTheory.Locally.hasLocallyIntegrableSup_sub_bot_iff_of_sigmaIntegrable
    [SFinite P] (hX : Locally (IsStronglyProgressive ℱ) ℱ X P)
    (hX_bot : SigmaIntegrable (ℱ ⊥) (X ⊥) P) :
    HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) ℱ P ↔ HasLocallyIntegrableSup X ℱ P :=
  ⟨fun h ↦ h.of_sub_bot (hX.mono fun _ hY ↦ hY.stronglyMeasurable_uncurry_biSup_eNorm_le P) hX_bot,
    fun h ↦ h.sub_bot hX.locally_hasStronglyMeasurableSupProcess_sub_bot⟩

/-- Let `X` be a process which is locally strongly progressive for a complete filtration, for a
standard Borel second-countable time index and a measure which is σ-finite on the initial σ-algebra
`ℱ ⊥`. Then `X` has locally integrable supremum if and only if `X - X ⊥` does: the initial value
plays no role, and need not be integrable. -/
theorem _root_.ProbabilityTheory.Locally.hasLocallyIntegrableSup_sub_bot_iff
    [SigmaFinite (P.trim (ℱ.le ⊥))] (hX : Locally (IsStronglyProgressive ℱ) ℱ X P) :
    HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) ℱ P ↔ HasLocallyIntegrableSup X ℱ P :=
  have : SigmaFinite P := .of_trim (ℱ.le ⊥)
  hX.hasLocallyIntegrableSup_sub_bot_iff_of_sigmaIntegrable <|
    (hX.aestronglyMeasurable (fun _ hY ↦ hY.stronglyAdapted) ⊥).sigmaIntegrable (ℱ.le ⊥)

end SubBot

end TauCeti
