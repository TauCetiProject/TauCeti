/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.Process.Debut
import TauCeti.Probability.Process.StochasticInterval

/-!
# The supremum process of a progressive process

For a process `f` with values in a complete linear order, consider the running suprema
`⨆ s < t, f s ω` strictly before `t` and `⨆ s ≤ t, f s ω` up to `t`. On an uncountable time set
these are uncountable suprema, and without path regularity they cannot be reduced to countable
ones. They are nevertheless measurable when `f` is progressive and the filtration satisfies the
usual conditions, because their superlevel sets are described by debuts: if `ρ` is the debut of
`{(s, ω) | a < f s ω}`, then `a < ⨆ s < t, f s ω` if and only if `ρ ω < t`.

By the debut theorem `ρ` is a stopping time, and the open stochastic ray `{(t, ω) | ρ ω < t}` of a
stopping time is predictable. So the supremum strictly before `t` is a *predictable* process, even
if `f` is only progressive. The supremum up to `t` is the larger of this process and of `f` itself,
so it is progressive.

At a fixed time only the completeness of the filtration is used. The right continuity serves to
make `ρ` a stopping time.

The main application is to the extended norm `‖X t ω‖ₑ` of a process `X`: the supremum process
`⨆ s ≤ t, ‖X s ω‖ₑ` is then jointly measurable in `(t, ω)`. This is what makes sense of its local
integrability, the condition which, for `X` minus its initial value, characterizes the special
semimartingales among the semimartingales.

## Main statements

* `TauCeti.lt_biSup_lt_iff_debut_lt`: the superlevel sets of the supremum before a time, as strict
  sublevel sets of a debut.

In the namespace `MeasureTheory.IsProgressive`, for a process with values in a complete linear order
with a second-countable order topology:

* `measurable_biSup_lt`, `measurable_biSup_le`: for a complete filtration, the running suprema at
  time `t` are `𝓕 t`-measurable.
* `measurable_biSup_lt_stoppingTime`: under the usual conditions, the supremum strictly before a
  stopping time `τ` is measurable for the σ-algebra of the past of `τ`.
* `measurable_predictable_biSup_lt`: under the usual conditions, the supremum strictly before `t`
  is a predictable process.
* `isProgressive_biSup_le`, `measurable_uncurry_biSup_le`: under the usual conditions, the supremum
  up to `t` is a progressive process, and is jointly measurable in `(t, ω)`.

In the namespace `MeasureTheory.IsStronglyProgressive`, the same for the extended norm of a process:
`isStronglyPredictable_biSup_eNorm_lt`, `isStronglyProgressive_biSup_eNorm_le` and
`stronglyMeasurable_biSup_eNorm_le`.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*, North-Holland, 1978, Chapter IV.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.4.

## Provenance

The joint measurability of the supremum process of the norm was formalized before in
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/ClassD.lean` by Rémy Degenne, declaration
`IsStronglyProgressive.hasStronglyMeasurableSupProcess`. The description of the superlevel sets by
a stopping time follows that proof. The predictability of the supremum strictly before `t`, and the
statements at fixed times and at stopping times, are not in that file.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti

/-- The supremum of the path of `f` over the times strictly before `τ` exceeds `a` if and only if
the debut of `{(s, ω) | a < f s ω}` is strictly before `τ`. -/
theorem lt_biSup_lt_iff_debut_lt {ι Ω β : Type*} [ConditionallyCompleteLinearOrderBot ι]
    [CompleteLinearOrder β] {f : ι → Ω → β} {a : β} {τ : WithTop ι} {ω : Ω} :
    a < ⨆ (s : ι) (_ : (s : WithTop ι) < τ), f s ω ↔
      debut {p : ι × Ω | a < f p.1 p.2} ω < τ := by
  simp only [lt_iSup_iff, debut_lt_iff, mem_ofPred_eq, exists_prop]

end TauCeti

namespace MeasureTheory

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι] [StandardBorelSpace ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

namespace IsProgressive

variable {β : Type*} [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
  [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β] {f : ι → Ω → β}

omit [TopologicalSpace ι] [OpensMeasurableSpace ι] [StandardBorelSpace ι]
  [SecondCountableTopology β] in
/-- The superlevel sets of a progressive process are progressive. -/
private theorem measurableSet_progressive_lt (hf : IsProgressive 𝓕 f) (a : β) :
    MeasurableSet[𝓕.progressive] {p : ι × Ω | a < f p.1 p.2} :=
  (𝓕.measurable_progressive_iff (f := Function.uncurry f)).2 hf measurableSet_Ioi

section FixedTime

variable [OrderClosedTopology ι]

/-- For a complete filtration, the supremum of a progressive process strictly before time `t` is
`𝓕 t`-measurable. -/
theorem measurable_biSup_lt (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P] (t : ι)
    [(P.trim (𝓕.le t)).IsComplete] : Measurable[𝓕 t] fun ω ↦ ⨆ s < t, f s ω := by
  refine measurable_of_Ioi (mδ := 𝓕 t) fun a ↦ ?_
  convert (hf.measurableSet_progressive_lt a).measurableSet_debut_lt P t using 1
  ext ω
  simpa only [WithTop.coe_lt_coe, mem_preimage, mem_Ioi, mem_ofPred_eq] using
    TauCeti.lt_biSup_lt_iff_debut_lt (f := f) (a := a) (τ := t) (ω := ω)

/-- For a complete filtration, the supremum of a progressive process up to time `t` is
`𝓕 t`-measurable. -/
theorem measurable_biSup_le (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P] (t : ι)
    [(P.trim (𝓕.le t)).IsComplete] : Measurable[𝓕 t] fun ω ↦ ⨆ s ≤ t, f s ω := by
  simp only [biSup_le_eq_sup]
  exact (hf.measurable_biSup_lt P t).sup (hf.adapted t)

end FixedTime

variable [OrderTopology ι] [SecondCountableTopology ι]

/-- Under the usual conditions, the supremum of a progressive process strictly before a stopping
time `τ` is measurable for the σ-algebra of the past of `τ`. Where `τ = ⊤` this is the supremum over
all times. -/
theorem measurable_biSup_lt_stoppingTime (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P]
    [𝓕.IsRightContinuous] [∀ t, (P.trim (𝓕.le t)).IsComplete] {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) :
    Measurable[hτ.measurableSpace] fun ω ↦ ⨆ (s : ι) (_ : (s : WithTop ι) < τ ω), f s ω := by
  refine measurable_of_Ioi (mδ := hτ.measurableSpace) fun a ↦ ?_
  have hρ := (hf.measurableSet_progressive_lt a).isStoppingTime_debut P
  convert (hτ.measurableSet_le_stopping_time hρ).compl using 1
  ext ω
  simp [TauCeti.lt_biSup_lt_iff_debut_lt]

/-- Under the usual conditions, the supremum over all times of a progressive process is
measurable. -/
theorem measurable_iSup (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P]
    [𝓕.IsRightContinuous] [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    Measurable fun ω ↦ ⨆ t, f t ω := by
  have hτ : IsStoppingTime 𝓕 fun _ ↦ ⊤ := fun t ↦ by simp
  simpa using (hf.measurable_biSup_lt_stoppingTime P hτ).mono hτ.measurableSpace_le le_rfl

/-- Under the usual conditions, the supremum `⨆ s < t, f s ω` of a progressive process strictly
before `t` is a predictable process. -/
theorem measurable_predictable_biSup_lt (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P]
    [𝓕.IsRightContinuous] [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    Measurable[𝓕.predictable] fun p : ι × Ω ↦ ⨆ s < p.1, f s p.2 := by
  refine measurable_of_Ioi (mδ := 𝓕.predictable) fun a ↦ ?_
  have hρ := (hf.measurableSet_progressive_lt a).isStoppingTime_debut P
  convert hρ.measurableSet_predictable_lt using 1
  ext p
  simpa only [WithTop.coe_lt_coe, mem_preimage, mem_Ioi, mem_ofPred_eq] using
    TauCeti.lt_biSup_lt_iff_debut_lt (f := f) (a := a) (τ := p.1) (ω := p.2)

/-- Under the usual conditions, the supremum process `⨆ s ≤ t, f s ω` of a progressive process is
progressive. -/
theorem isProgressive_biSup_le (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P]
    [𝓕.IsRightContinuous] [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    IsProgressive 𝓕 fun t ω ↦ ⨆ s ≤ t, f s ω := by
  simp only [biSup_le_eq_sup]
  refine (𝓕.measurable_progressive_iff
    (f := fun p : ι × Ω ↦ (⨆ s < p.1, f s p.2) ⊔ f p.1 p.2)).1 ?_
  exact ((hf.measurable_predictable_biSup_lt P).mono 𝓕.predictable_le_progressive le_rfl).sup
    ((𝓕.measurable_progressive_iff (f := Function.uncurry f)).2 hf)

/-- Under the usual conditions, the supremum process `(t, ω) ↦ ⨆ s ≤ t, f s ω` of a progressive
process is jointly measurable. -/
theorem measurable_uncurry_biSup_le (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P]
    [𝓕.IsRightContinuous] [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    Measurable fun p : ι × Ω ↦ ⨆ s ≤ p.1, f s p.2 := by
  obtain ⟨a, -, ha⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have hle := 𝓕.progressive_le_prod_of_cover a (fun _ ↦ measurableSet_Iic) fun t ↦
    (ha.eventually_ge_atTop t).exists
  exact ((𝓕.measurable_progressive_iff (f := fun p : ι × Ω ↦ ⨆ s ≤ p.1, f s p.2)).2
    (hf.isProgressive_biSup_le P)).mono hle le_rfl

end IsProgressive

namespace IsStronglyProgressive

variable {E : Type*} [TopologicalSpace E] [ContinuousENorm E] {X : ι → Ω → E}

omit [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OpensMeasurableSpace ι]
  [StandardBorelSpace ι] in
/-- The extended norm of a strongly progressive process is progressive. -/
theorem isProgressive_eNorm [Preorder ι] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E}
    (hX : IsStronglyProgressive 𝓕 X) : IsProgressive 𝓕 fun t ω ↦ ‖X t ω‖ₑ :=
  fun t ↦ (hX t).eNorm

variable [OrderTopology ι] [SecondCountableTopology ι]

/-- Under the usual conditions, the supremum `⨆ s < t, ‖X s ω‖ₑ` of the norm of a strongly
progressive process strictly before `t` is predictable. -/
theorem isStronglyPredictable_biSup_eNorm_lt (hX : IsStronglyProgressive 𝓕 X) (P : Measure Ω)
    [SFinite P] [𝓕.IsRightContinuous] [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    IsStronglyPredictable 𝓕 fun t ω ↦ ⨆ s < t, ‖X s ω‖ₑ :=
  (hX.isProgressive_eNorm.measurable_predictable_biSup_lt P).stronglyMeasurable

/-- Under the usual conditions, the supremum process `⨆ s ≤ t, ‖X s ω‖ₑ` of the norm of a strongly
progressive process is strongly progressive. -/
theorem isStronglyProgressive_biSup_eNorm_le (hX : IsStronglyProgressive 𝓕 X) (P : Measure Ω)
    [SFinite P] [𝓕.IsRightContinuous] [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    IsStronglyProgressive 𝓕 fun t ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ :=
  (hX.isProgressive_eNorm.isProgressive_biSup_le P).isStronglyProgressive

/-- Under the usual conditions, the supremum process `(t, ω) ↦ ⨆ s ≤ t, ‖X s ω‖ₑ` of the norm of a
strongly progressive process is jointly strongly measurable. -/
theorem stronglyMeasurable_biSup_eNorm_le (hX : IsStronglyProgressive 𝓕 X) (P : Measure Ω)
    [SFinite P] [𝓕.IsRightContinuous] [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    StronglyMeasurable fun p : ι × Ω ↦ ⨆ s ≤ p.1, ‖X s p.2‖ₑ :=
  (hX.isProgressive_eNorm.measurable_uncurry_biSup_le P).stronglyMeasurable

end IsStronglyProgressive

end MeasureTheory
