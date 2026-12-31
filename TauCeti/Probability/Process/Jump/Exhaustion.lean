/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Filtration.Progressive
public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.Process.Predictable.Accessible
public import TauCeti.Probability.Process.SingleJump.Basic
import TauCeti.Probability.Process.NthDebut
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.SingleJump.Sum

/-!
# Exhausting the jumps of a càdlàg process

The jump set of a process `X` is the set of the pairs `(t, ω)` such that the path `X · ω` jumps at
the time `t`, that is `X t ω ≠ X₋ t ω`, where `X₋` is the left-limit process
(`MeasureTheory.leftLimProcess`). At a time with an immediate predecessor the jump is measured from
the value there, and there is no jump at the least time. On `ℕ`, the jump set is thus the set of the
pairs `(n + 1, ω)` with `X (n + 1) ω ≠ X n ω`.

Up to any time, a càdlàg path has only finitely many jumps of size larger than a given `c > 0`. The
jump set of a càdlàg process is therefore a countable union of sets whose sections have finitely
many points up to any time. These sets are progressive if the process is strongly adapted, and
predictable if it is strongly predictable. By the exhaustion of such sets, the jump set is the
disjoint union of the graphs of countably many stopping times, and of countably many predictable
times if the process is predictable. The stopping times can be chosen each accessible or totally
inaccessible. The jumps of an adapted càdlàg process are also covered by the disjoint graphs of
countably many predictable times and countably many totally inaccessible times.

For the process `1_{[[S, ∞[[}`, where `S` is a stopping time with `⊥ < S`, the jump set is the graph
of `S` (`MeasureTheory.jumpSet_singleJump`). If `S` is not a predictable time, this graph is not a
predictable set, hence not a countable union of graphs of predictable times.

The processes take values in a metrizable space. The filtration is right-continuous with complete
trims of an s-finite measure `P`, in particular under the usual conditions
(`Filtration.IsRightContinuous` and `Filtration.IsComplete`).

## Main definitions

* `MeasureTheory.jumpSet X`: the jump set of the process `X`.

## Main statements

* `MeasureTheory.StronglyAdapted.exists_isStoppingTime_jumpSet_eq`: the jump set of a strongly
  adapted càdlàg process is the disjoint union of the graphs of countably many stopping times.
* `MeasureTheory.StronglyAdapted.exists_isAccessibleTime_or_isTotallyInaccessibleTime_jumpSet_eq`:
  each of these times can be chosen accessible or totally inaccessible.
* `MeasureTheory.StronglyAdapted.exists_isPredictableTime_isTotallyInaccessibleTime_jumpSet_subset`:
  the jump set is covered by the disjoint graphs of countably many predictable times and countably
  many totally inaccessible times.
* `MeasureTheory.IsStronglyPredictable.exists_isPredictableTime_jumpSet_eq`: the jump set of a
  strongly predictable càdlàg process is the disjoint union of the graphs of countably many
  predictable times.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, 7.6 and 7.7.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Springer, 2003, I.1.32.

## Provenance

The exhaustion theorems are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/JumpTimes.lean` by Rémy Degenne, declarations
`exists_isStoppingTime_jumpSet_eq`, `exists_isStoppingTime_jumpSet_eq_of_accessible`,
`exists_isPredictableTime_isTotallyInaccessibleTime_jumpSet` and
`exists_isPredictableTime_jumpSet_eq`. There the processes have values in a normed group.
-/

public section

open Filter Function Set TauCeti TopologicalSpace
open scoped Topology

namespace MeasureTheory

variable {ι Ω E : Type*}

/-! ### The jump set of a process -/

section JumpSet

variable [LinearOrder ι] [TopologicalSpace E] {X : ι → Ω → E} {s t : ι} {ω : Ω}

/-- The **jump set** of a process `X`: the set of the pairs `(t, ω)` such that the value `X t ω`
differs from the value `X₋ t ω` of the left-limit process. -/
def jumpSet (X : ι → Ω → E) : Set (ι × Ω) := {p | X p.1 p.2 ≠ leftLimProcess X p.1 p.2}

/-- A pair `(t, ω)` is in the jump set if and only if `X t ω ≠ X₋ t ω`. -/
@[simp]
theorem mem_jumpSet {p : ι × Ω} : p ∈ jumpSet X ↔ X p.1 p.2 ≠ leftLimProcess X p.1 p.2 := Iff.rfl

/-- For values in a group, a pair `(t, ω)` is in the jump set if and only if the jump
`X t ω - X₋ t ω` is not zero. -/
theorem mem_jumpSet_iff_sub_ne_zero {E : Type*} [TopologicalSpace E] [AddGroup E] {X : ι → Ω → E}
    {p : ι × Ω} : p ∈ jumpSet X ↔ X p.1 p.2 - leftLimProcess X p.1 p.2 ≠ 0 :=
  mem_jumpSet.trans sub_ne_zero.symm

/-- There is no jump at the least time. -/
theorem notMem_jumpSet_of_isMin (ht : IsMin t) : (t, ω) ∉ jumpSet X := by
  simp [leftLimProcess_of_isMin ht]

/-- At a time `t` with an immediate predecessor `s`, a path jumps if and only if it has different
values at `s` and at `t`. -/
theorem mem_jumpSet_iff_of_covBy (h : s ⋖ t) : (t, ω) ∈ jumpSet X ↔ X t ω ≠ X s ω := by
  simp [leftLimProcess_of_covBy h]

/-- Whether a path jumps at time `t` depends only on its values up to time `t`. -/
theorem mem_jumpSet_congr {Y : ι → Ω → E} {ω' : Ω} (h : ∀ s ≤ t, X s ω = Y s ω') :
    (t, ω) ∈ jumpSet X ↔ (t, ω') ∈ jumpSet Y := by
  simp [leftLimProcess_congr h, h t le_rfl]

/-- Almost surely, the paths of indistinguishable processes jump at the same times. -/
theorem _root_.ProbabilityTheory.Indistinguishable.ae_mem_jumpSet_iff {_ : MeasurableSpace Ω}
    {P : Measure Ω} {Y : ι → Ω → E} (h : X ≡ᵐ[P] Y) :
    ∀ᵐ ω ∂P, ∀ t, (t, ω) ∈ jumpSet X ↔ (t, ω) ∈ jumpSet Y :=
  h.mono fun _ hω _ ↦ mem_jumpSet_congr fun s _ ↦ hω s

/-- A process has no jumps if and only if it is equal to its left-limit process. -/
theorem jumpSet_eq_empty_iff : jumpSet X = ∅ ↔ X = leftLimProcess X := by
  simp [eq_empty_iff_forall_notMem, funext_iff]

/-- A process which is constant in time has no jumps. -/
@[simp]
theorem jumpSet_const [T2Space E] (Y : Ω → E) : jumpSet (fun _ : ι ↦ Y) = ∅ :=
  jumpSet_eq_empty_iff.2 (leftLimProcess_const Y).symm

/-- In discrete time, the jump set is the set of the pairs `(n + 1, ω)` such that
`X (n + 1) ω ≠ X n ω`. -/
theorem jumpSet_nat (X : ℕ → Ω → E) :
    jumpSet X = ⋃ n : ℕ, {n + 1} ×ˢ {ω | X (n + 1) ω ≠ X n ω} := by
  ext ⟨n, ω⟩
  cases n <;> simp [leftLimProcess_nat]

/-- The jump set of the process `ξ 1_{[[S, ∞[[}` is the part of the graph of `S` on the event
`{ξ ≠ 0}`, without the least time. -/
theorem jumpSet_singleJump [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [T2Space E] [Zero E]
    (S : Ω → WithTop ι) (ξ : Ω → E) :
    jumpSet (singleJump S ξ) = stochGraph S ∩ Ioi ⊥ ×ˢ {ω | ξ ω ≠ 0} := by
  ext ⟨t, ω⟩
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  rw [mem_jumpSet, leftLimProcess_singleJump S ξ (mt IsMin.eq_bot ht)]
  rcases lt_trichotomy (S ω) t with h | h | h
  · simp [h, h.le, h.ne']
  · simp [h, bot_lt_iff_ne_bot, ht]
  · simp [h, h.not_gt, h.ne]

/-- For values in a metric space, the jump set is the countable union of the sets of the jumps of
size larger than `1 / (k + 1)`. -/
theorem jumpSet_eq_iUnion_lt_dist {E : Type*} [MetricSpace E] (X : ι → Ω → E) :
    jumpSet X =
      ⋃ k : ℕ, {p | 1 / ((k : ℝ) + 1) < dist (leftLimProcess X p.1 p.2) (X p.1 p.2)} := by
  ext p
  simp only [mem_jumpSet, mem_iUnion, mem_ofPred_eq, ne_comm (a := X p.1 p.2)]
  exact ⟨fun h ↦ exists_nat_one_div_lt (dist_pos.2 h), fun ⟨k, hk⟩ ↦
    dist_pos.1 (Nat.one_div_pos_of_nat.trans hk)⟩

end JumpSet

/-! ### Measurability of the jump set -/

section Measurability

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} [TopologicalSpace E]
  [MetrizableSpace E] {X : ι → Ω → E}

/-- The jump set of a strongly progressive process whose paths have left limits is progressive. -/
theorem IsStronglyProgressive.measurableSet_progressive_jumpSet [MeasurableSpace ι]
    [OpensMeasurableSpace ι] (hX : IsStronglyProgressive 𝓕 X)
    (hlim : ∀ ω t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    MeasurableSet[𝓕.progressive] (jumpSet X) :=
  𝓕.measurableSet_progressive_iff.2 fun t ↦ ((hX t).measurableSet_eq_fun
    ((hX.stronglyAdapted.isStronglyPredictable_leftLimProcess hlim).isStronglyProgressive t)).compl

/-- The jump set of a strongly predictable process whose paths have left limits is predictable. -/
theorem IsStronglyPredictable.measurableSet_predictable_jumpSet (hX : IsStronglyPredictable 𝓕 X)
    (hlim : ∀ ω t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    MeasurableSet[𝓕.predictable] (jumpSet X) :=
  -- `IsStronglyPredictable` is by definition strong measurability of the uncurried process for
  -- `𝓕.predictable`.
  (StronglyMeasurable.measurableSet_eq_fun hX
    (StronglyAdapted.isStronglyPredictable_leftLimProcess hX.stronglyMeasurable_apply hlim)).compl

end Measurability

/-! ### Exhaustion of the jumps -/

section Exhaustion

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  [StandardBorelSpace ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} [TopologicalSpace E]
  [MetrizableSpace E] {X : ι → Ω → E}

/-- **Exhaustion of the jumps of an adapted càdlàg process by stopping times.** The jump set of a
strongly adapted càdlàg process is the disjoint union of the graphs of countably many stopping
times, for a right-continuous filtration with complete trims of an s-finite measure `P`, in
particular under `𝓕.IsComplete P`. -/
theorem StronglyAdapted.exists_isStoppingTime_jumpSet_eq
    (hX : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) (P : Measure Ω) [SFinite P]
    [𝓕.IsRightContinuous] [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    ∃ T : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime 𝓕 (T n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (T n)) ∧ jumpSet X = ⋃ n, stochGraph (T n) := by
  let _ : MetricSpace E := metrizableSpaceMetric E
  have hX₁ := hX.isStronglyProgressive_of_isRightContinuous fun ω ↦ (hc ω).isRightContinuous
  have hX₂ := (hX.isStronglyPredictable_leftLimProcess_of_isCadlag hc).isStronglyProgressive
  simp_rw [jumpSet_eq_iUnion_lt_dist, eq_comm (b := ⋃ _, stochGraph _)]
  exact P.exists_isStoppingTime_iUnion_stochGraph_eq
    (fun k ↦ 𝓕.measurableSet_progressive_iff.2 fun t ↦
      measurableSet_lt measurable_const ((hX₂ t).dist (hX₁ t)).measurable)
    fun k ω b _ ↦ (hc ω).finite_setOf_lt_dist_leftLimProcess Nat.one_div_pos_of_nat b

/-- **Exhaustion of the jumps by accessible and totally inaccessible times.** The jump set of a
strongly adapted càdlàg process is the disjoint union of the graphs of countably many stopping
times, each of them accessible or totally inaccessible, for a right-continuous filtration with
complete trims of an s-finite measure `P`, in particular under `𝓕.IsComplete P`. -/
theorem StronglyAdapted.exists_isAccessibleTime_or_isTotallyInaccessibleTime_jumpSet_eq
    (hX : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) (P : Measure Ω) [SFinite P]
    [𝓕.IsRightContinuous] [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    ∃ T : ℕ → Ω → WithTop ι,
      (∀ n, IsAccessibleTime 𝓕 (T n) ∨ IsTotallyInaccessibleTime 𝓕 (T n) P) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (T n)) ∧ jumpSet X = ⋃ n, stochGraph (T n) := by
  obtain ⟨T, hT, -, hTX⟩ := hX.exists_isStoppingTime_jumpSet_eq hc P
  obtain ⟨S, hS, hS_disj, hST⟩ :=
    P.exists_isAccessibleTime_or_isTotallyInaccessibleTime_iUnion_stochGraph_eq hT
  exact ⟨S, hS, hS_disj, hTX.trans hST.symm⟩

/-- **The jumps are covered by predictable and totally inaccessible times.** The jump set of a
strongly adapted càdlàg process is covered by the graphs of a sequence of predictable times and of a
sequence of totally inaccessible times, all of them pairwise disjoint, and the graphs of the totally
inaccessible times are contained in the jump set. The filtration is right-continuous with complete
trims of the s-finite measure `P`, in particular under `𝓕.IsComplete P`. -/
theorem StronglyAdapted.exists_isPredictableTime_isTotallyInaccessibleTime_jumpSet_subset
    (hX : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) (P : Measure Ω) [SFinite P]
    [𝓕.IsRightContinuous] [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    ∃ S R : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (S n)) ∧
      (∀ n, IsTotallyInaccessibleTime 𝓕 (R n) P) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (S n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (R n)) ∧
      (∀ i j, Disjoint (stochGraph (S i)) (stochGraph (R j))) ∧
      jumpSet X ⊆ (⋃ n, stochGraph (S n)) ∪ ⋃ n, stochGraph (R n) ∧
      ⋃ n, stochGraph (R n) ⊆ jumpSet X := by
  obtain ⟨T, hT, -, hTX⟩ := hX.exists_isStoppingTime_jumpSet_eq hc P
  exact hTX ▸ P.exists_isPredictableTime_isTotallyInaccessibleTime_iUnion_stochGraph_subset hT

/-- **Exhaustion of the jumps of a predictable càdlàg process by predictable times.** The jump set
of a strongly predictable càdlàg process is the disjoint union of the graphs of countably many
predictable times, for a right-continuous filtration with complete trims of an s-finite measure `P`,
in particular under `𝓕.IsComplete P`. -/
theorem IsStronglyPredictable.exists_isPredictableTime_jumpSet_eq
    (hX : IsStronglyPredictable 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) (P : Measure Ω) [SFinite P]
    [𝓕.IsRightContinuous] [∀ t, (P.trim (𝓕.le t)).IsComplete] :
    ∃ T : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (T n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (T n)) ∧ jumpSet X = ⋃ n, stochGraph (T n) := by
  let _ : MetricSpace E := metrizableSpaceMetric E
  have hX' := StronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag
    hX.stronglyMeasurable_apply hc
  -- `IsStronglyPredictable` is by definition strong measurability of the uncurried process for
  -- `𝓕.predictable`, which gives the measurability of the distance.
  obtain ⟨T, hT, hT_disj, hTX⟩ := P.exists_isStoppingTime_predictable_iUnion_stochGraph_eq
    (fun k : ℕ ↦ measurableSet_lt measurable_const (StronglyMeasurable.dist hX' hX).measurable)
    fun k ω b _ ↦ (hc ω).finite_setOf_lt_dist_leftLimProcess Nat.one_div_pos_of_nat b
  exact ⟨T, fun n ↦ (isPredictableTime_iff_measurableSet_stochGraph (hT n).1).2 (hT n).2, hT_disj,
    (jumpSet_eq_iUnion_lt_dist X).trans hTX.symm⟩

end Exhaustion

end MeasureTheory
