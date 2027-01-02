/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Filtration.Progressive
public import TauCeti.Probability.Process.Stopping
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.Order.CompleteLattice.Basic
import TauCeti.Probability.Process.Debut
import TauCeti.Probability.Process.Progressive
import TauCeti.Topology.Order.LeftRight
import TauCeti.Topology.Order.WithTop

/-!
# The supremum process of a progressive process

For a process `f` with values in a complete linear order, consider the running suprema
`⨆ s < t, f s ω` strictly before `t` and `⨆ s ≤ t, f s ω` up to `t`. On an uncountable time set
these are uncountable suprema, and without path regularity they cannot be reduced to countable
ones. They are nevertheless measurable when `f` is progressive, under the following assumptions.

* The time set is a partial order, or only a preorder for the supremum strictly before `t`. It has
  a σ-algebra which is standard Borel, and a topology with closed order whose open sets are
  measurable.
* The values are in a complete linear order with a second-countable order topology and its Borel
  σ-algebra.
* The filtration is complete at the times considered, for an s-finite measure `P`: the trim of `P`
  to `𝓕 t` is complete.

These suffice at a fixed time `t`: the event `a < ⨆ s < t, f s ω` is the projection of a measurable
subset of `(-∞, t] × Ω`, hence belongs to `𝓕 t` by the measurable projection theorem.

For the suprema as processes, the time set is moreover linearly ordered and second-countable, with
the order topology, and the filtration is complete at all times. Then there is a countable set `S`
of times such that `s < t` implies `s ≤ q < t` for some `q ∈ S`, and so
`{(t, ω) | a < ⨆ s < t, f s ω} = ⋃ q ∈ S, (q, ∞) × {ω | a < ⨆ s ≤ q, f s ω}`. By the result at the
fixed times `q`, this set is predictable. So the supremum strictly before `t` is a *predictable*
process, even if `f` is only progressive. The supremum up to `t` is the larger of this process and
of `f` itself, so it is progressive. The filtration need not be right-continuous.

If the paths of `f` are right-continuous, the supremum up to a fixed time is one over countably many
times. Then an adapted process on an arbitrary filtration suffices for the progressivity of the
supremum up to `t`, and the σ-algebra on time need not be standard Borel.

The main application is to the extended norm `‖X t ω‖ₑ` of a process `X`: the supremum process
`⨆ s ≤ t, ‖X s ω‖ₑ` is then jointly measurable in `(t, ω)`. This is what makes sense of its local
integrability, the condition which, for `X` minus its initial value, characterizes the special
semimartingales among the semimartingales.

## Main statements

In the namespace `MeasureTheory.IsProgressive`, under the assumptions above:

* `measurable_biSup_lt`, `measurable_biSup_le`: the running suprema at a fixed time `t` are
  `𝓕 t`-measurable.
* `measurable_biSup_lt_stoppingTime`: the supremum strictly before a stopping time `τ` is measurable
  for the σ-algebra of the past of `τ`.
* `measurable_iSup`: the supremum over all times is measurable.
* `measurable_predictable_biSup_lt`: if time has a least element, the supremum strictly before `t`
  is a predictable process.
* `isProgressive_biSup_lt`, `isProgressive_biSup_le`: the suprema strictly before `t` and up to `t`
  are progressive processes.
* `measurable_uncurry_biSup_le`: the supremum up to `t` is jointly measurable in `(t, ω)`.

In the namespace `MeasureTheory.IsStronglyProgressive`, the same for the extended norm of a process:
`isStronglyPredictable_biSup_eNorm_lt`, `isStronglyProgressive_biSup_eNorm_le` and
`stronglyMeasurable_uncurry_biSup_eNorm_le`.

Without completeness of the filtration:

* `MeasureTheory.isProgressive_biSup_lt_of_measurable_biSup_le`: if the supremum up to every fixed
  time `q` is `𝓕 q`-measurable, then the supremum strictly before `t` is progressive.

From bounds on the values at stopping times, for any measure and any filtration:

* `MeasureTheory.StronglyAdapted.mul_measure_exists_le_eNorm_le`: a weak maximal inequality on
  finitely many times.
* `MeasureTheory.StronglyAdapted.ae_biSup_eNorm_lt_top_of_lintegral_stoppedValue_le`: if the values
  at the stopping times with finite range bounded by each time are bounded in `L¹`, then the running
  suprema of a process with almost surely right-continuous paths are almost surely finite, for a
  second-countable linear order with its order topology.

For right-continuous paths, also without completeness of the filtration:

* `MeasureTheory.Adapted.isProgressive_biSup_le_of_isRightContinuous`: the supremum up to `t` of an
  adapted process is progressive.
* `MeasureTheory.StronglyAdapted.stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous`:
  the supremum up to `t` of the norm of a strongly adapted process is jointly strongly measurable.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*, North-Holland, 1978, Chapter IV.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.4.

## Provenance

The joint measurability of the supremum process of the norm was formalized before in
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/ClassD.lean` by Rémy Degenne, with code by nick-kuhn, Yongxi Lin,
Etienne Marion, WojciechCzernous, The-Anh Vu-Le and Kexing Ying, declaration
`IsStronglyProgressive.hasStronglyMeasurableSupProcess`. That proof describes the superlevel sets by
a stopping time and uses the right continuity of the filtration; the proof here cuts at countably
many times instead. The predictability of the supremum strictly before `t`, and the statements at
fixed times and at stopping times, are not in that file.
-/

public section

open Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-- If the running supremum `⨆ s ≤ q, f s ω` is `𝓕 q`-measurable at every fixed time `q`, then the
supremum strictly before `t` is a progressive process. Nothing else is asked of `f` or `𝓕`. -/
theorem isProgressive_biSup_lt_of_measurable_biSup_le {ι Ω β : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
    [OpensMeasurableSpace ι] {mΩ : MeasurableSpace Ω} [CompleteLinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {𝓕 : Filtration ι mΩ} {f : ι → Ω → β}
    (hf : ∀ q, Measurable[𝓕 q] fun ω ↦ ⨆ s ≤ q, f s ω) :
    IsProgressive 𝓕 fun t ω ↦ ⨆ s < t, f s ω := by
  intro T
  obtain ⟨S, hSc, hS⟩ := WithTop.exists_countable_forall_lt_exists_mem ι
  let : MeasurableSpace Ω := 𝓕 T
  refine measurable_of_Ioi fun a ↦ ?_
  have he : (fun p : Iic T × Ω ↦ ⨆ s < (p.1 : ι), f s p.2) ⁻¹' Ioi a =
      ⋃ q ∈ S ∩ Iic T, (Subtype.val ⁻¹' Ioi q) ×ˢ {ω | a < ⨆ s ≤ q, f s ω} := by
    ext p
    have h := WithTop.biSup_lt_eq_biSup_biSup_le (hS · (p.1 : ι)) (f · p.2)
    simp only [WithTop.coe_lt_coe] at h
    simp only [mem_preimage, mem_Ioi, h, lt_iSup_iff, mem_iUnion, mem_inter_iff, mem_Iic,
      mem_prod, mem_ofPred_eq, exists_prop]
    exact exists_congr fun q ↦ ⟨fun ⟨hq, hqp, ha⟩ ↦ ⟨⟨hq, hqp.le.trans p.1.property⟩, hqp, ha⟩,
      fun ⟨⟨hq, _⟩, hqp, ha⟩ ↦ ⟨hq, hqp, ha⟩⟩
  rw [he]
  exact MeasurableSet.biUnion (hSc.mono inter_subset_left) fun q hq ↦
    (measurableSet_Ioi.preimage measurable_subtypeVal).prod
      (𝓕.mono hq.2 _ (hf q measurableSet_Ioi))

variable {ι Ω : Type*} [TopologicalSpace ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  [StandardBorelSpace ι] {mΩ : MeasurableSpace Ω}

namespace IsProgressive

variable {β : Type*} [CompleteLinearOrder β] {f : ι → Ω → β}

variable [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β]
  [BorelSpace β]

/-- If the filtration is complete at time `t`, the supremum of a progressive process strictly before
`t` is `𝓕 t`-measurable. Time may be any preorder. -/
theorem measurable_biSup_lt [Preorder ι] [OrderClosedTopology ι] {𝓕 : Filtration ι mΩ}
    (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P] (t : ι) [(P.trim (𝓕.le t)).IsComplete] :
    Measurable[𝓕 t] fun ω ↦ ⨆ s < t, f s ω := by
  refine measurable_of_Ioi (mδ := 𝓕 t) fun a ↦ ?_
  have hs := hf.measurableSet_progressive_preimage (measurableSet_Ioi (a := a))
  convert hs.measurableSet_exists_lt P t using 1
  ext ω
  simp [lt_iSup_iff]

/-- If the filtration is complete at time `t`, the supremum of a progressive process up to `t` is
`𝓕 t`-measurable. -/
theorem measurable_biSup_le [PartialOrder ι] [OrderClosedTopology ι] {𝓕 : Filtration ι mΩ}
    (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P] (t : ι) [(P.trim (𝓕.le t)).IsComplete] :
    Measurable[𝓕 t] fun ω ↦ ⨆ s ≤ t, f s ω := by
  simp only [biSup_le_eq_sup]
  exact (hf.measurable_biSup_lt P t).sup (hf.adapted t)

variable [LinearOrder ι] [OrderTopology ι] [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}

/-- For a complete filtration, the supremum of a progressive process strictly before a stopping
time `τ` is measurable for the σ-algebra of the past of `τ`. Where `τ = ⊤` this is the supremum over
all times. -/
theorem measurable_biSup_lt_stoppingTime (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P]
    [∀ t, (P.trim (𝓕.le t)).IsComplete] {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable[hτ.measurableSpace] fun ω ↦ ⨆ (s : ι) (_ : (s : WithTop ι) < τ ω), f s ω := by
  refine measurable_of_Ioi (mδ := hτ.measurableSpace) fun a ↦ ?_
  obtain ⟨S, hSc, hS⟩ := WithTop.exists_countable_forall_lt_exists_mem ι
  have he : (fun ω ↦ ⨆ (s : ι) (_ : (s : WithTop ι) < τ ω), f s ω) ⁻¹' Ioi a =
      ⋃ q ∈ S, {ω | a < ⨆ s ≤ q, f s ω} ∩ {ω | (q : WithTop ι) < τ ω} := by
    ext ω
    simp only [mem_preimage, mem_Ioi, WithTop.biSup_lt_eq_biSup_biSup_le (hS · (τ ω)),
      lt_iSup_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop, and_comm]
  rw [he]
  refine MeasurableSet.biUnion hSc fun q _ ↦ ?_
  have hA : MeasurableSet[𝓕 q] {ω | a < ⨆ s ≤ q, f s ω} :=
    hf.measurable_biSup_le P q measurableSet_Ioi
  -- An event known at time `q`, intersected with `{q < τ}`, belongs to the past of `τ`.
  rw [← IsStoppingTime.measurableSpace_const 𝓕 q] at hA
  have hq := isStoppingTime_const 𝓕 q
  have hAτ := ((hq.measurableSet_min_iff hτ _).1 (hq.measurableSet_inter_le hτ _ hA)).2
  convert hAτ.inter (hτ.measurableSet_gt' q) using 1
  ext ω
  simp +contextual [le_of_lt]

/-- For a complete filtration, the supremum over all times of a progressive process is
measurable. -/
theorem measurable_iSup (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P]
    [∀ t, (P.trim (𝓕.le t)).IsComplete] : Measurable fun ω ↦ ⨆ t, f t ω := by
  have hτ := isStoppingTime_top 𝓕
  simpa using (hf.measurable_biSup_lt_stoppingTime P hτ).mono hτ.measurableSpace_le le_rfl

/-- For a complete filtration, the supremum `⨆ s < t, f s ω` of a progressive process strictly
before `t` is a predictable process. -/
theorem measurable_predictable_biSup_lt [OrderBot ι] (hf : IsProgressive 𝓕 f) (P : Measure Ω)
    [SFinite P] [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    Measurable[𝓕.predictable] fun p : ι × Ω ↦ ⨆ s < p.1, f s p.2 := by
  refine measurable_of_Ioi (mδ := 𝓕.predictable) fun a ↦ ?_
  obtain ⟨S, hSc, hS⟩ := WithTop.exists_countable_forall_lt_exists_mem ι
  have he : (fun p : ι × Ω ↦ ⨆ s < p.1, f s p.2) ⁻¹' Ioi a =
      ⋃ q ∈ S, Ioi q ×ˢ {ω | a < ⨆ s ≤ q, f s ω} := by
    ext p
    have h := WithTop.biSup_lt_eq_biSup_biSup_le (hS · p.1) (f · p.2)
    simp only [WithTop.coe_lt_coe] at h
    simp only [mem_preimage, mem_Ioi, h, lt_iSup_iff, mem_iUnion, mem_prod, mem_ofPred_eq,
      exists_prop, and_left_comm]
  rw [he]
  exact MeasurableSet.biUnion hSc fun q _ ↦
    measurableSet_predictable_Ioi_prod (hf.measurable_biSup_le P q measurableSet_Ioi)

/-- For a complete filtration, the supremum `⨆ s < t, f s ω` of a progressive process strictly
before `t` is progressive. If time has a least element it is even predictable, see
`MeasureTheory.IsProgressive.measurable_predictable_biSup_lt`. -/
theorem isProgressive_biSup_lt (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P]
    [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    IsProgressive 𝓕 fun t ω ↦ ⨆ s < t, f s ω :=
  isProgressive_biSup_lt_of_measurable_biSup_le fun q ↦ hf.measurable_biSup_le P q

/-- For a complete filtration, the supremum process `⨆ s ≤ t, f s ω` of a progressive process is
progressive. -/
theorem isProgressive_biSup_le (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P]
    [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    IsProgressive 𝓕 fun t ω ↦ ⨆ s ≤ t, f s ω := by
  simp only [biSup_le_eq_sup]
  exact fun T ↦ (hf.isProgressive_biSup_lt P T).sup (hf T)

/-- For a complete filtration, the supremum process `(t, ω) ↦ ⨆ s ≤ t, f s ω` of a progressive
process is jointly measurable. -/
theorem measurable_uncurry_biSup_le (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P]
    [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    Measurable fun p : ι × Ω ↦ ⨆ s ≤ p.1, f s p.2 :=
  (hf.isProgressive_biSup_le P).measurable

end IsProgressive

namespace IsStronglyProgressive

variable {E : Type*} [TopologicalSpace E] [ContinuousENorm E] {X : ι → Ω → E}
  [LinearOrder ι] [OrderTopology ι] [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}

/-- For a complete filtration, the supremum `⨆ s < t, ‖X s ω‖ₑ` of the norm of a strongly
progressive process strictly before `t` is predictable. -/
theorem isStronglyPredictable_biSup_eNorm_lt [OrderBot ι] (hX : IsStronglyProgressive 𝓕 X)
    (P : Measure Ω) [SFinite P] [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    IsStronglyPredictable 𝓕 fun t ω ↦ ⨆ s < t, ‖X s ω‖ₑ :=
  (hX.isProgressive_eNorm.measurable_predictable_biSup_lt P).stronglyMeasurable

/-- For a complete filtration, the supremum process `⨆ s ≤ t, ‖X s ω‖ₑ` of the norm of a strongly
progressive process is strongly progressive. -/
theorem isStronglyProgressive_biSup_eNorm_le (hX : IsStronglyProgressive 𝓕 X) (P : Measure Ω)
    [SFinite P] [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    IsStronglyProgressive 𝓕 fun t ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ :=
  (hX.isProgressive_eNorm.isProgressive_biSup_le P).isStronglyProgressive

/-- For a complete filtration, the supremum process `(t, ω) ↦ ⨆ s ≤ t, ‖X s ω‖ₑ` of the norm of a
strongly progressive process is jointly strongly measurable. -/
theorem stronglyMeasurable_uncurry_biSup_eNorm_le (hX : IsStronglyProgressive 𝓕 X) (P : Measure Ω)
    [SFinite P] [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    StronglyMeasurable fun p : ι × Ω ↦ ⨆ s ≤ p.1, ‖X s p.2‖ₑ :=
  (hX.isProgressive_eNorm.measurable_uncurry_biSup_le P).stronglyMeasurable

end IsStronglyProgressive

section RightContinuous

variable {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

/-- The supremum process `⨆ s ≤ t, f s ω` of an adapted process with right-continuous paths is
progressive. No condition on the filtration is needed: at each time the supremum is one over
countably many times. -/
theorem Adapted.isProgressive_biSup_le_of_isRightContinuous {β : Type*} [CompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β]
    [BorelSpace β] {f : ι → Ω → β} (hf : Adapted 𝓕 f) (hc : ∀ ω, IsRightContinuous (f · ω)) :
    IsProgressive 𝓕 fun t ω ↦ ⨆ s ≤ t, f s ω := by
  have hq (q : ι) : Measurable[𝓕 q] fun ω ↦ ⨆ s ≤ q, f s ω := by
    obtain ⟨S, hSc, hSq, hS⟩ := TopologicalSpace.exists_countable_subset_Iic_biSup_eq (α := β) q
    simp only [← hS fun t _ ↦ hc _ t]
    exact .biSup S hSc fun s hs ↦ (hf s).mono (𝓕.mono (hSq hs)) le_rfl
  simp only [biSup_le_eq_sup]
  exact fun T ↦ (isProgressive_biSup_lt_of_measurable_biSup_le hq T).sup
    (hf.isProgressive_of_isRightContinuous hc T)

/-- The supremum process `(t, ω) ↦ ⨆ s ≤ t, ‖X s ω‖ₑ` of the norm of a strongly adapted process with
right-continuous paths is jointly strongly measurable. No condition on the filtration is needed, and
the state space need not be separable. -/
theorem StronglyAdapted.stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous
    {E : Type*} [TopologicalSpace E] [ContinuousENorm E] {X : ι → Ω → E}
    (hX : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsRightContinuous (X · ω)) :
    StronglyMeasurable fun p : ι × Ω ↦ ⨆ s ≤ p.1, ‖X s p.2‖ₑ :=
  (Adapted.isProgressive_biSup_le_of_isRightContinuous (fun t ↦ (hX t).eNorm) fun ω t ↦
    ContinuousENorm.continuous_eNorm.continuousAt.comp_continuousWithinAt
      (hc ω t)).measurable.stronglyMeasurable

end RightContinuous

section StoppedValueBound

variable {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ} [TopologicalSpace E] [ContinuousENorm E] {X : ι → Ω → E}

/-- **A weak maximal inequality on finitely many times.** If the values of a strongly adapted
process at the stopping times with finite range bounded by `T` have `L¹` norm at most `C`, then
`l P(∃ s ∈ F, l ≤ ‖X s‖) ≤ C` for every finite set `F` of times before `T`. -/
theorem StronglyAdapted.mul_measure_exists_le_eNorm_le (hX : StronglyAdapted 𝓕 X) {F : Finset ι}
    {T : ι} (hF : ∀ s ∈ F, s ≤ T) (l : ℝ≥0) {C : ℝ≥0∞}
    (hC : ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) → (range τ).Finite →
      ∫⁻ ω, ‖stoppedValue X τ ω‖ₑ ∂P ≤ C) :
    (l : ℝ≥0∞) * P {ω | ∃ s ∈ F, (l : ℝ≥0∞) ≤ ‖X s ω‖ₑ} ≤ C := by
  classical
  set A : ι → Set Ω := fun s ↦ {ω | (l : ℝ≥0∞) ≤ ‖X s ω‖ₑ}
  have hA (s : ι) : MeasurableSet[𝓕 s] (A s) := (hX s).eNorm measurableSet_Ici
  -- Stop at the first time in `F` at which the norm is at least `l`, and at `T` otherwise.
  set τ : Ω → WithTop ι := fun ω ↦ min {s ∈ F | ω ∈ A s}.min (T : WithTop ι)
  have hτ : IsStoppingTime 𝓕 τ := (F.isStoppingTime_min_filter fun s _ ↦ hA s).min_const T
  have hτfin : (range τ).Finite :=
    (F.powerset.finite_toSet.image fun G : Finset ι ↦ min G.min (T : WithTop ι)).subset <|
      range_subset_iff.2 fun ω ↦ ⟨_, Finset.mem_powerset.2 (Finset.filter_subset _ F), rfl⟩
  have hE : MeasurableSet {ω | ∃ s ∈ F, (l : ℝ≥0∞) ≤ ‖X s ω‖ₑ} := by
    simp only [← exists_prop, ofPred_exists]
    exact F.measurableSet_biUnion fun s _ ↦ 𝓕.le s _ (hA s)
  refine le_trans ?_ (hC τ hτ (fun _ ↦ min_le_right _ _) hτfin)
  rw [← setLIntegral_const]
  refine (setLIntegral_mono' hE fun ω ⟨s, hs, hls⟩ ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  have hsA : s ∈ {s ∈ F | ω ∈ A s} := Finset.mem_filter.2 ⟨hs, hls⟩
  obtain ⟨m, hm⟩ := Finset.min_of_mem hsA
  have hmT : (m : WithTop ι) ≤ T :=
    hm ▸ (Finset.min_le hsA).trans (WithTop.coe_le_coe.2 (hF s hs))
  have hτm : τ ω = m := by simp only [τ, hm, min_eq_left hmT]
  simp only [stoppedValue, hτm, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  exact (Finset.mem_filter.1 (Finset.mem_of_min hm)).2

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- Let `X` be strongly adapted with almost surely right-continuous paths and suppose that, for
every time `T`, the values of `X` at the stopping times with finite range bounded by `T` are bounded
in `L¹`. Then almost every path of the norm of `X` has a finite running supremum at every time.
Neither left limits of the paths nor any condition on the filtration or the measure is needed. -/
theorem StronglyAdapted.ae_biSup_eNorm_lt_top_of_lintegral_stoppedValue_le
    (hX : StronglyAdapted 𝓕 X) (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (hbound : ∀ T : ι, ∃ C : ℝ≥0, ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
      (range τ).Finite → ∫⁻ ω, ‖stoppedValue X τ ω‖ₑ ∂P ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, ⨆ s ≤ t, ‖X s ω‖ₑ < ∞ := by
  -- It is enough to treat a sequence of times which exhausts the time set.
  obtain ⟨u, -, hu⟩ := Filter.exists_seq_monotone_tendsto_atTop_atTop ι
  suffices h : ∀ T, ∀ᵐ ω ∂P, ⨆ s ≤ T, ‖X s ω‖ₑ < ∞ by
    filter_upwards [ae_all_iff.2 fun n ↦ h (u n)] with ω hω t
    obtain ⟨n, hn⟩ := (hu.eventually_ge_atTop t).exists
    exact (biSup_mono fun s hs ↦ hs.trans hn).trans_lt (hω n)
  intro T
  obtain ⟨C, hC⟩ := hbound T
  obtain ⟨S, hSc, hST, hS⟩ := TopologicalSpace.exists_countable_subset_Iic_biSup_eq (α := ℝ≥0∞) T
  have hsup : ∀ᵐ ω ∂P, ⨆ s ∈ S, ‖X s ω‖ₑ = ⨆ s ≤ T, ‖X s ω‖ₑ := hc.mono fun ω hω ↦
    hS fun s _ ↦ ContinuousENorm.continuous_eNorm.continuousAt.comp_continuousWithinAt (hω s)
  have hle (l : ℝ≥0) : (l : ℝ≥0∞) * P {ω | ⨆ s ≤ T, ‖X s ω‖ₑ = ∞} ≤ C := by
    refine le_trans ?_ (TauCeti.mul_measure_exists_mem_le_of_forall_finset hSc fun F hF ↦
      hX.mul_measure_exists_le_eNorm_le (fun s hs ↦ hST (hF hs)) (l + 1) hC)
    refine mul_le_mul' (by exact_mod_cast le_self_add) (measure_mono_ae ?_)
    filter_upwards [hsup] with ω hsupω hω
    have h : ((l + 1 : ℝ≥0) : ℝ≥0∞) < ⨆ s ∈ S, ‖X s ω‖ₑ := by
      rw [hsupω, mem_ofPred.mp hω]
      exact ENNReal.coe_lt_top
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 h
    obtain ⟨hsS, hs⟩ := lt_iSup_iff.1 hs
    exact ⟨s, hsS, hs.le⟩
  have hzero : P {ω | ⨆ s ≤ T, ‖X s ω‖ₑ = ∞} = 0 := by
    by_contra h0
    obtain ⟨l, hl⟩ := ENNReal.exists_nat_mul_gt h0 (ENNReal.coe_ne_top (r := C))
    exact hl.not_ge (by simpa using hle l)
  exact (measure_eq_zero_iff_ae_notMem.1 hzero).mono fun ω hω ↦ lt_top_iff_ne_top.2 hω

end StoppedValueBound

end MeasureTheory
