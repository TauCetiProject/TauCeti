/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Filtration.Progressive
public import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.Process.Debut
import TauCeti.Probability.Process.Progressive

/-!
# The supremum process of a progressive process

For a process `f` with values in a complete linear order, consider the running suprema
`⨆ s < t, f s ω` strictly before `t` and `⨆ s ≤ t, f s ω` up to `t`. On an uncountable time set
these are uncountable suprema, and without path regularity they cannot be reduced to countable
ones. They are nevertheless measurable when `f` is progressive, under the following assumptions.

* The time set is a linear order with a σ-algebra which is standard Borel, and a topology with
  closed order whose open sets are measurable.
* The values are in a complete linear order with a second-countable order topology and its Borel
  σ-algebra.
* The filtration is complete at the times considered, for an s-finite measure `P`: the trim of `P`
  to `𝓕 t` is complete.

These suffice at a fixed time `t`: the event `a < ⨆ s < t, f s ω` is the projection of a measurable
subset of `(-∞, t] × Ω`, hence belongs to `𝓕 t` by the measurable projection theorem.

For the suprema as processes, the time set has moreover the order topology and is second-countable,
and the filtration is complete at all times. Then there is a countable set `S` of times such that
`s < t` implies `s ≤ q < t` for some `q ∈ S`, and so
`{(t, ω) | a < ⨆ s < t, f s ω} = ⋃ q ∈ S, (q, ∞) × {ω | a < ⨆ s ≤ q, f s ω}`. By the result at the
fixed times `q`, this set is predictable. So the supremum strictly before `t` is a *predictable*
process, even if `f` is only progressive. The supremum up to `t` is the larger of this process and
of `f` itself, so it is progressive. The filtration need not be right-continuous.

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
`stronglyMeasurable_biSup_eNorm_le`.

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

open Filter Set

namespace MeasureTheory

variable {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [MeasurableSpace ι]
  [OpensMeasurableSpace ι] [StandardBorelSpace ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

namespace IsProgressive

variable {β : Type*} [CompleteLinearOrder β] {f : ι → Ω → β}

omit [TopologicalSpace ι] [MeasurableSpace ι] [OpensMeasurableSpace ι] [StandardBorelSpace ι] in
/-- If `S` contains a point of `[s, t)` for all `s < t`, then the supremum of a path strictly before
`τ` exceeds `a` if and only if its supremum up to some `q ∈ S` with `q < τ` does. -/
private theorem lt_biSup_lt_iff_exists_mem {S : Set ι}
    (hS : ∀ (s : ι) (t : WithTop ι), s < t → ∃ q ∈ S, s ≤ q ∧ q < t) {g : ι → β} {a : β}
    {τ : WithTop ι} :
    a < ⨆ (s : ι) (_ : (s : WithTop ι) < τ), g s ↔
      ∃ q ∈ S, (q : WithTop ι) < τ ∧ a < ⨆ s ≤ q, g s := by
  simp only [lt_iSup_iff, exists_prop]
  constructor
  · rintro ⟨s, hsτ, hs⟩
    obtain ⟨q, hq, hsq, hqτ⟩ := hS s τ hsτ
    exact ⟨q, hq, hqτ, s, hsq, hs⟩
  · rintro ⟨q, -, hqτ, s, hsq, hs⟩
    exact ⟨s, (WithTop.coe_le_coe.2 hsq).trans_lt hqτ, hs⟩

variable [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β]
  [BorelSpace β]

section FixedTime

variable [OrderClosedTopology ι]

/-- If the filtration is complete at time `t`, the supremum of a progressive process strictly before
`t` is `𝓕 t`-measurable. -/
theorem measurable_biSup_lt (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P] (t : ι)
    [(P.trim (𝓕.le t)).IsComplete] : Measurable[𝓕 t] fun ω ↦ ⨆ s < t, f s ω := by
  refine measurable_of_Ioi (mδ := 𝓕 t) fun a ↦ ?_
  have hs := (𝓕.measurable_progressive_iff (f := Function.uncurry f)).2 hf
    (measurableSet_Ioi (a := a))
  convert hs.measurableSet_exists_lt P t using 1
  ext ω
  simp [lt_iSup_iff]

/-- If the filtration is complete at time `t`, the supremum of a progressive process up to `t` is
`𝓕 t`-measurable. -/
theorem measurable_biSup_le (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P] (t : ι)
    [(P.trim (𝓕.le t)).IsComplete] : Measurable[𝓕 t] fun ω ↦ ⨆ s ≤ t, f s ω := by
  simp only [biSup_le_eq_sup]
  exact (hf.measurable_biSup_lt P t).sup (hf.adapted t)

end FixedTime

variable [OrderTopology ι] [SecondCountableTopology ι]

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
    simp only [mem_preimage, mem_Ioi, lt_biSup_lt_iff_exists_mem hS, mem_iUnion, mem_inter_iff,
      mem_ofPred_eq, exists_prop, and_comm]
  rw [he]
  refine MeasurableSet.biUnion hSc fun q _ ↦ ?_
  have hA : MeasurableSet[𝓕 q] {ω | a < ⨆ s ≤ q, f s ω} :=
    hf.measurable_biSup_le P q measurableSet_Ioi
  -- An event known at time `q`, intersected with `{q < τ}`, belongs to the past of `τ`.
  refine (hτ.measurableSet _).2 ⟨(le_iSup 𝓕 q _ hA).inter (le_iSup 𝓕 q _ (hτ.measurableSet_gt q)),
    fun i ↦ ?_⟩
  rcases le_or_gt q i with hqi | hiq
  · exact (𝓕.mono hqi _ (hA.inter (hτ.measurableSet_gt q))).inter (hτ i)
  · have h0 : {ω | a < ⨆ s ≤ q, f s ω} ∩ {ω | (q : WithTop ι) < τ ω} ∩ {ω | τ ω ≤ i} = ∅ :=
      eq_empty_of_forall_notMem fun ω ⟨⟨_, hqτ⟩, hτi⟩ ↦
        (hqτ.trans_le hτi).not_gt (WithTop.coe_lt_coe.2 hiq)
    exact h0 ▸ @MeasurableSet.empty _ (𝓕 i)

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
    simpa [and_left_comm] using
      lt_biSup_lt_iff_exists_mem hS (g := (f · p.2)) (a := a) (τ := p.1)
  rw [he]
  exact MeasurableSet.biUnion hSc fun q _ ↦
    measurableSet_predictable_Ioi_prod (hf.measurable_biSup_le P q measurableSet_Ioi)

/-- For a complete filtration, the supremum `⨆ s < t, f s ω` of a progressive process strictly
before `t` is progressive. If time has a least element it is even predictable, see
`MeasureTheory.IsProgressive.measurable_predictable_biSup_lt`. -/
theorem isProgressive_biSup_lt (hf : IsProgressive 𝓕 f) (P : Measure Ω) [SFinite P]
    [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    IsProgressive 𝓕 fun t ω ↦ ⨆ s < t, f s ω := by
  intro T
  obtain ⟨S, hSc, hS⟩ := WithTop.exists_countable_forall_lt_exists_mem ι
  let : MeasurableSpace Ω := 𝓕 T
  refine measurable_of_Ioi fun a ↦ ?_
  have he : (fun p : Iic T × Ω ↦ ⨆ s < (p.1 : ι), f s p.2) ⁻¹' Ioi a =
      ⋃ q ∈ S ∩ Iic T, (Subtype.val ⁻¹' Ioi q) ×ˢ {ω | a < ⨆ s ≤ q, f s ω} := by
    ext p
    have h := lt_biSup_lt_iff_exists_mem hS (g := (f · p.2)) (a := a) (τ := (p.1 : ι))
    simp only [WithTop.coe_lt_coe] at h
    simp only [mem_preimage, mem_Ioi, h, mem_iUnion, mem_inter_iff, mem_Iic, mem_prod,
      mem_ofPred_eq, exists_prop]
    exact exists_congr fun q ↦ ⟨fun ⟨hq, hqp, ha⟩ ↦ ⟨⟨hq, hqp.le.trans p.1.property⟩, hqp, ha⟩,
      fun ⟨⟨hq, _⟩, hqp, ha⟩ ↦ ⟨hq, hqp, ha⟩⟩
  rw [he]
  exact MeasurableSet.biUnion (hSc.mono inter_subset_left) fun q hq ↦
    (measurableSet_Ioi.preimage measurable_subtypeVal).prod
      (𝓕.mono hq.2 _ (hf.measurable_biSup_le P q measurableSet_Ioi))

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
    Measurable fun p : ι × Ω ↦ ⨆ s ≤ p.1, f s p.2 := by
  cases isEmpty_or_nonempty ι
  · exact measurable_of_empty _
  obtain ⟨a, -, ha⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have hle := 𝓕.progressive_le_prod_of_cover a (fun _ ↦ measurableSet_Iic) fun t ↦
    (ha.eventually_ge_atTop t).exists
  exact ((𝓕.measurable_progressive_iff (f := fun p : ι × Ω ↦ ⨆ s ≤ p.1, f s p.2)).2
    (hf.isProgressive_biSup_le P)).mono hle le_rfl

end IsProgressive

namespace IsStronglyProgressive

variable {E : Type*} [TopologicalSpace E] [ContinuousENorm E] {X : ι → Ω → E}
  [OrderTopology ι] [SecondCountableTopology ι]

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
theorem stronglyMeasurable_biSup_eNorm_le (hX : IsStronglyProgressive 𝓕 X) (P : Measure Ω)
    [SFinite P] [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    StronglyMeasurable fun p : ι × Ω ↦ ⨆ s ≤ p.1, ‖X s p.2‖ₑ :=
  (hX.isProgressive_eNorm.measurable_uncurry_biSup_le P).stronglyMeasurable

end IsStronglyProgressive

end MeasureTheory
