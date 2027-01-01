/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.Process.SingleJump.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Sums of processes with a single jump

For random times `T k : Ω → WithTop ι` and random variables `ξ k : Ω → E`, the process
`MeasureTheory.sumSingleJump T ξ` is `∑ₖ ξₖ 1_{[[Tₖ, ∞[[}`: it increases by `ξ k` at each of the
times `T k`. This is a jump of the path, except at the least time `⊥`, if there is one: the sum of
the `ξ k` over the `k` with `T k = ⊥` is the initial value of the process. The large jumps of a
càdlàg adapted process form a process of this kind, with `T k` the successive times of its large
jumps. Subtracting them is the first step in the decomposition of a local martingale into a locally
square-integrable one and one of finite variation.

The times are assumed *locally finite* on the path under consideration: only finitely many of the
`T k ω` are at most `t`, for every time `t`. The value at `t` is then the finite sum of the `ξ k ω`
over the `k` with `T k ω ≤ t` (`MeasureTheory.sumSingleJump_eq_sum`), and

* the paths are càdlàg (`MeasureTheory.isCadlag_sumSingleJump`) and have locally bounded variation
  (`MeasureTheory.locallyBoundedVariationOn_sumSingleJump`), with total variation at most
  `∑ₖ ‖ξₖ‖` (`MeasureTheory.eVariationOn_sumSingleJump_le_tsum`);
* the left value at `t ≠ ⊥` is the sum of the `ξ k` over the `k` with `T k < t`. It is the limit
  from the left at `t` (`MeasureTheory.tendsto_sumSingleJump_nhdsLT`), and also the value at the
  predecessor of `t` if there is one (`MeasureTheory.sumSingleJump_of_covBy`). It is thus
  the value at `t` of the left-limit process (`MeasureTheory.leftLimProcess_sumSingleJump`, and
  `MeasureTheory.leftLimProcess_singleJump` for one jump);
* the value at `t` is the sum of the `ξ k` over the `k` with `T k < t` plus the sum of the `ξ k`
  over the `k` with `T k = t` (`MeasureTheory.sumSingleJump_eq_add`). For `t ≠ ⊥` the second sum is
  the jump at `t`;
* stopping at a random time `τ` keeps the jumps which occur at or before `τ`
  (`MeasureTheory.stoppedProcess_sumSingleJump`). If the process is also killed where `τ = ⊥`, they
  are kept only on `{⊥ < τ}` (`MeasureTheory.stopIndicator_sumSingleJump`).

A countable sum of adapted single-jump processes is adapted
(`MeasureTheory.stronglyAdapted_sumSingleJump`). This applies to stopping times `T k` and random
variables `ξ k` known at time `T k`, by `MeasureTheory.stronglyAdapted_singleJump`.

In discrete time, every path is the sum of its initial value and of its increments, seen as single
jumps (`MeasureTheory.add_sum_singleJump_eq`).

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, 1992, 7.16 and 7.17.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, 23.5 and 23.6.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/Decomposition.lean` by Rémy Degenne, declarations
`sumSingleJump`, `sumSingleJump_eq_sum`, `sumSingleJump_bot`, `stronglyAdapted_sumSingleJump`,
`isCadlag_sumSingleJump`, `hasFiniteVariation_sumSingleJump`, `jump_sumSingleJump`,
`jump_sumSingleJump_of_eq` and `jump_sumSingleJump_of_forall_ne`.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {ι Ω E κ : Type*} {T : κ → Ω → WithTop ι} {ξ : κ → Ω → E} {s t : ι} {ω : Ω}

section Values

variable [AddCommMonoid E] [TopologicalSpace E]

/-- The process `∑ₖ ξₖ 1_{[[Tₖ, ∞[[}`, the sum of the single jumps `ξ k` at the random times `T k`.
If only finitely many `T k ω` are at most `t`, its value at `(t, ω)` is the finite sum of the
corresponding `ξ k ω`. -/
noncomputable def sumSingleJump [LE ι] (T : κ → Ω → WithTop ι) (ξ : κ → Ω → E) : ι → Ω → E :=
  fun t ω ↦ ∑' k, singleJump (T k) (ξ k) t ω

/-- The value of a sum of single jumps at `(t, ω)`. -/
theorem sumSingleJump_apply [LE ι] (T : κ → Ω → WithTop ι) (ξ : κ → Ω → E) (t : ι) (ω : Ω) :
    sumSingleJump T ξ t ω = ∑' k, singleJump (T k) (ξ k) t ω := (rfl)

/-- A sum of finitely many single jumps is a finite sum of processes. -/
theorem sumSingleJump_eq_sum_univ [LE ι] [Fintype κ] (T : κ → Ω → WithTop ι) (ξ : κ → Ω → E) :
    sumSingleJump T ξ = ∑ k, singleJump (T k) (ξ k) := by
  ext t ω
  simp [sumSingleJump_apply, tsum_fintype]

/-- At a time `t` for which only finitely many `T k ω` are at most `t`, the single jumps have sum
`sumSingleJump T ξ t ω`. -/
theorem hasSum_singleJump [LE ι] (hT : {k | T k ω ≤ t}.Finite) :
    HasSum (fun k ↦ singleJump (T k) (ξ k) t ω) (sumSingleJump T ξ t ω) :=
  (summable_of_hasFiniteSupport (hT.subset fun _ hk ↦
    not_not.1 fun h ↦ hk (singleJump_of_not_le h))).hasSum

/-- If only finitely many `T k ω` are at most `t`, then up to time `t` the sum of single jumps is a
finite sum of single jumps, over a set of indices which does not depend on the time. -/
theorem sumSingleJump_eq_sum_singleJump [Preorder ι] (hT : {k | T k ω ≤ t}.Finite) (hst : s ≤ t) :
    sumSingleJump T ξ s ω = ∑ k ∈ hT.toFinset, singleJump (T k) (ξ k) s ω :=
  tsum_eq_sum fun _ hk ↦ singleJump_of_not_le fun h ↦
    hk (hT.mem_toFinset.2 (h.trans (WithTop.coe_le_coe.2 hst)))

/-- If only finitely many `T k ω` are at most `t`, the value at `t` of the sum of single jumps is
the sum of the corresponding `ξ k ω`. -/
theorem sumSingleJump_eq_sum [Preorder ι] (hT : {k | T k ω ≤ t}.Finite) :
    sumSingleJump T ξ t ω = ∑ k ∈ hT.toFinset, ξ k ω := by
  rw [sumSingleJump_eq_sum_singleJump hT le_rfl]
  exact Finset.sum_congr rfl fun k hk ↦ singleJump_of_le (hT.mem_toFinset.1 hk)

/-- The sum of single jumps depends on each `ξ k` only through its values on `{T k < ∞}`. -/
theorem sumSingleJump_congr [LE ι] {ξ η : κ → Ω → E} (h : ∀ k ω, T k ω ≠ ⊤ → ξ k ω = η k ω) :
    sumSingleJump T ξ = sumSingleJump T η := by
  ext t ω
  simp only [sumSingleJump_apply, singleJump_congr (h _)]

/-- Restricting each jump `ξ k` to `{T k < ∞}` does not change the sum of single jumps. -/
@[simp]
theorem sumSingleJump_indicator_lt_top [Preorder ι] (T : κ → Ω → WithTop ι) (ξ : κ → Ω → E) :
    sumSingleJump T (fun k ↦ {ω | T k ω < ⊤}.indicator (ξ k)) = sumSingleJump T ξ :=
  sumSingleJump_congr fun k _ hω ↦ indicator_of_mem (WithTop.lt_top_iff_ne_top.2 hω) (ξ k)

/-- Before all the times `T k`, the sum of single jumps vanishes. -/
theorem sumSingleJump_of_forall_lt [Preorder ι] (h : ∀ k, t < T k ω) :
    sumSingleJump T ξ t ω = 0 := by
  simp [sumSingleJump_apply, h]

/-- The sum of single jumps vanishes at the initial time if none of the jumps occurs there. -/
theorem sumSingleJump_bot [PartialOrder ι] [OrderBot ι] (h : ∀ k, T k ω = ⊥ → ξ k ω = 0) :
    sumSingleJump T ξ ⊥ ω = 0 := by
  classical
  have hk (k : κ) : singleJump (T k) (ξ k) ⊥ ω = 0 := by
    rw [singleJump_apply]
    split_ifs with hk
    exacts [h k (le_bot_iff.1 hk), rfl]
  simp [sumSingleJump_apply, hk]

/-- A sum of single jumps with zero jumps is zero. -/
@[simp]
theorem sumSingleJump_zero [LE ι] (T : κ → Ω → WithTop ι) :
    sumSingleJump T (0 : κ → Ω → E) = 0 := by
  ext t ω
  simp [sumSingleJump_apply]

/-- For locally finite times, the sum of single jumps is additive in the jumps. -/
theorem sumSingleJump_add [Preorder ι] (hT : ∀ ω (t : ι), {k | T k ω ≤ t}.Finite)
    (ξ η : κ → Ω → E) : sumSingleJump T (ξ + η) = sumSingleJump T ξ + sumSingleJump T η := by
  ext t ω
  simp [sumSingleJump_eq_sum (hT ω t), Finset.sum_add_distrib]

/-- For locally finite times, a scalar multiple of a sum of single jumps is the sum of the multiples
of the jumps. -/
theorem sumSingleJump_const_smul {R : Type*} [Preorder ι] [DistribSMul R E]
    (hT : ∀ ω (t : ι), {k | T k ω ≤ t}.Finite) (c : R) (ξ : κ → Ω → E) :
    sumSingleJump T (c • ξ) = c • sumSingleJump T ξ := by
  ext t ω
  simp [sumSingleJump_eq_sum (hT ω t), Finset.smul_sum]

end Values

section Group

variable [Preorder ι] [AddCommGroup E] [TopologicalSpace E]

/-- For locally finite times, the sum of single jumps with opposite jumps. -/
theorem sumSingleJump_neg (hT : ∀ ω (t : ι), {k | T k ω ≤ t}.Finite) (ξ : κ → Ω → E) :
    sumSingleJump T (-ξ) = -sumSingleJump T ξ := by
  ext t ω
  simp [sumSingleJump_eq_sum (hT ω t)]

/-- For locally finite times, the sum of single jumps of a difference of jumps. -/
theorem sumSingleJump_sub (hT : ∀ ω (t : ι), {k | T k ω ≤ t}.Finite) (ξ η : κ → Ω → E) :
    sumSingleJump T (ξ - η) = sumSingleJump T ξ - sumSingleJump T η := by
  ext t ω
  simp [sumSingleJump_eq_sum (hT ω t)]

end Group

section LeftValue

/-! ### Left values and jumps

The left value at `t ≠ ⊥` is `∑' k, {ω | T k ω < t}.indicator (ξ k) ω`, the sum of the jumps which
occur strictly before `t`, and the jump at `t` is `∑' k, {ω | T k ω = t}.indicator (ξ k) ω`. At
`t = ⊥` the first sum is `0`, and the second one is the initial value of the process, not a jump. -/

variable [AddCommMonoid E] [TopologicalSpace E]

/-- At a time `s` with a successor `t`, the sum of single jumps is the sum of the jumps which occur
strictly before `t`. -/
theorem sumSingleJump_of_covBy [LinearOrder ι] (hst : s ⋖ t) :
    sumSingleJump T ξ s ω = ∑' k, {ω | T k ω < t}.indicator (ξ k) ω :=
  tsum_congr fun k ↦ singleJump_of_covBy (T k) (ξ k) ω hst

/-- At a time `t` where no jump occurs, the sum of single jumps is the sum of the jumps which occur
strictly before `t`: it does not jump at `t`. -/
theorem sumSingleJump_of_forall_ne [PartialOrder ι] (h : ∀ k, T k ω ≠ t) :
    sumSingleJump T ξ t ω = ∑' k, {ω | T k ω < t}.indicator (ξ k) ω :=
  tsum_congr fun k ↦ by simp [singleJump_eq_indicator_lt_add_indicator_eq, h k]

/-- The value at `t` of a sum of single jumps is the sum of the jumps which occur strictly before
`t` plus the sum of the jumps which occur at `t`. -/
theorem sumSingleJump_eq_add [PartialOrder ι] (hT : {k | T k ω ≤ t}.Finite) :
    sumSingleJump T ξ t ω =
      ∑' k, {ω | T k ω < t}.indicator (ξ k) ω + ∑' k, {ω | T k ω = t}.indicator (ξ k) ω := by
  have hnot {k : κ} (hk : k ∉ hT.toFinset) : ¬ T k ω ≤ t := fun h ↦ hk (hT.mem_toFinset.2 h)
  rw [sumSingleJump_eq_sum_singleJump hT le_rfl,
    tsum_eq_sum fun k hk ↦ indicator_of_notMem (fun h ↦ hnot hk (le_of_lt h)) _,
    tsum_eq_sum fun k hk ↦ indicator_of_notMem (fun h ↦ hnot hk (le_of_eq h)) _,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦
    singleJump_eq_indicator_lt_add_indicator_eq (T k) (ξ k) t ω

/-- If `T k` is the only one of the times equal to `t`, the value at `t` of the sum of single jumps
is the sum of the jumps which occur strictly before `t` plus `ξ k`: for `t ≠ ⊥`, the jump at `t` is
`ξ k`. -/
theorem sumSingleJump_eq_add_of_eq [PartialOrder ι] (hT : {k | T k ω ≤ t}.Finite) {k : κ}
    (hk : T k ω = t) (h : ∀ l, T l ω = t → l = k) :
    sumSingleJump T ξ t ω = ∑' l, {ω | T l ω < t}.indicator (ξ l) ω + ξ k ω := by
  have hne (l : κ) (hl : l ≠ k) : {ω | T l ω = t}.indicator (ξ l) ω = 0 :=
    indicator_of_notMem (fun h' ↦ hl (h l h')) _
  rw [sumSingleJump_eq_add hT, tsum_eq_single k hne]
  simp [hk]

/-- For locally finite times, a sum of single jumps converges at `t` from the left to the sum of the
jumps which occur strictly before `t`. -/
theorem tendsto_sumSingleJump_nhdsLT [LinearOrder ι] [TopologicalSpace ι] [OrderClosedTopology ι]
    [ContinuousAdd E] (hT : {k | T k ω ≤ t}.Finite) :
    Tendsto (sumSingleJump T ξ · ω) (𝓝[<] t) (𝓝 (∑' k, {ω | T k ω < t}.indicator (ξ k) ω)) := by
  have hnot (k : κ) (hk : k ∉ hT.toFinset) : {ω | T k ω < t}.indicator (ξ k) ω = 0 :=
    indicator_of_notMem (fun h : T k ω < t ↦ hk (hT.mem_toFinset.2 h.le)) _
  rw [tsum_eq_sum hnot]
  refine (tendsto_finsetSum _ fun k _ ↦ tendsto_singleJump_nhdsLT (T k) (ξ k) t ω).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (sumSingleJump_eq_sum_singleJump hT (le_of_lt hs)).symm

/-- At a time `t` which is not the least one, the left-limit process of a single-jump process is
`ξ 1_{S < t}`. -/
theorem leftLimProcess_singleJump {E : Type*} [Zero E] [TopologicalSpace E] [T2Space E]
    [LinearOrder ι] (S : Ω → WithTop ι) (ξ : Ω → E)
    (ht : ¬ IsMin t) : leftLimProcess (singleJump S ξ) t ω = {ω | S ω < t}.indicator ξ ω := by
  let _ : TopologicalSpace ι := Preorder.topology ι
  have : OrderTopology ι := ⟨rfl⟩
  exact leftLimProcess_eq_of_tendsto_of_covBy ht (tendsto_singleJump_nhdsLT S ξ t ω)
    fun _ hs ↦ singleJump_of_covBy S ξ ω hs

/-- For locally finite times, the left-limit process of a sum of single jumps is, at a time `t`
which is not the least one, the sum of the jumps which occur strictly before `t`. -/
theorem leftLimProcess_sumSingleJump [LinearOrder ι] [ContinuousAdd E] [T2Space E]
    (hT : {k | T k ω ≤ t}.Finite) (ht : ¬ IsMin t) :
    leftLimProcess (sumSingleJump T ξ) t ω = ∑' k, {ω | T k ω < t}.indicator (ξ k) ω := by
  let _ : TopologicalSpace ι := Preorder.topology ι
  have : OrderTopology ι := ⟨rfl⟩
  exact leftLimProcess_eq_of_tendsto_of_covBy ht (tendsto_sumSingleJump_nhdsLT hT)
    fun _ hs ↦ sumSingleJump_of_covBy hs

end LeftValue

section Paths

/-- For locally finite times, the paths of a sum of single jumps are càdlàg. -/
theorem isCadlag_sumSingleJump [LinearOrder ι] [TopologicalSpace ι] [OrderClosedTopology ι]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (hT : ∀ t : ι, {k | T k ω ≤ t}.Finite) : IsCadlag (sumSingleJump T ξ · ω) := by
  refine TauCeti.isCadlag_of_forall_exists_eqOn_Iic fun t ↦
    ⟨fun s ↦ ∑ k ∈ (hT t).toFinset, singleJump (T k) (ξ k) s ω, ?_,
      fun s hs ↦ sumSingleJump_eq_sum_singleJump (hT t) hs⟩
  exact ⟨fun s ↦ tendsto_finsetSum _ fun k _ ↦
      (isCadlag_singleJump (T k) (ξ k) ω).isRightContinuous s,
    fun s ↦ ⟨_, tendsto_finsetSum _ fun k _ ↦ tendsto_singleJump_nhdsLT (T k) (ξ k) s ω⟩⟩

variable [LinearOrder ι] [SeminormedAddCommGroup E]

/-- The variation up to time `t` of a path of a sum of single jumps is at most the sum of the norms
of the jumps which occur up to time `t`. -/
theorem eVariationOn_sumSingleJump_le_sum (hT : {k | T k ω ≤ t}.Finite) {A : Set ι}
    (hA : A ⊆ Iic t) :
    eVariationOn (sumSingleJump T ξ · ω) A ≤ ∑ k ∈ hT.toFinset, ‖ξ k ω‖ₑ := by
  have heq : EqOn (sumSingleJump T ξ · ω)
      (∑ k ∈ hT.toFinset, (singleJump (T k) (ξ k) · ω)) A := fun s hs ↦ by
    simpa using sumSingleJump_eq_sum_singleJump hT (hA hs)
  exact (eVariationOn.eq_of_eqOn heq).trans_le <| (eVariationOn.finsetSum_le _ _).trans <|
    Finset.sum_le_sum fun k _ ↦ eVariationOn_singleJump_le _ _ _ _

/-- For locally finite times, the total variation of a path of a sum of single jumps is at most the
sum of the norms of the jumps. -/
theorem eVariationOn_sumSingleJump_le_tsum (hT : ∀ t : ι, {k | T k ω ≤ t}.Finite) (A : Set ι) :
    eVariationOn (sumSingleJump T ξ · ω) A ≤ ∑' k, ‖ξ k ω‖ₑ := by
  rw [eVariationOn.eq_iSup_finset]
  refine iSup_le fun ⟨p, _⟩ ↦ ?_
  rcases p.eq_empty_or_nonempty with rfl | hp
  · simp
  · exact (eVariationOn_sumSingleJump_le_sum (hT (p.max' hp)) fun s hs ↦ p.le_max' s hs).trans
      (sum_le_tsum _)

/-- For locally finite times, the paths of a sum of single jumps have locally bounded variation. -/
theorem locallyBoundedVariationOn_sumSingleJump (hT : ∀ t : ι, {k | T k ω ≤ t}.Finite)
    (A : Set ι) : LocallyBoundedVariationOn (sumSingleJump T ξ · ω) A := fun _ b _ _ ↦
  ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ ↦ eNorm_ne_top)
    (eVariationOn_sumSingleJump_le_sum (hT b) (inter_subset_right.trans Icc_subset_Iic_self))

end Paths

section Stopping

variable [LinearOrder ι] [AddCommMonoid E] [TopologicalSpace E]

/-- Stopping a sum of single jumps at a random time `τ` keeps the jumps `ξ k` for which
`T k ≤ τ`. -/
theorem stoppedProcess_sumSingleJump [Nonempty ι] (T : κ → Ω → WithTop ι) (ξ : κ → Ω → E)
    (τ : Ω → WithTop ι) :
    stoppedProcess (sumSingleJump T ξ) τ =
      sumSingleJump T fun k ↦ {ω | T k ω ≤ τ ω}.indicator (ξ k) := by
  ext t ω
  simp only [sumSingleJump_apply, ← stoppedProcess_singleJump, stoppedProcess]

/-- Stopping a sum of single jumps at a random time `τ`, and killing it where `τ = ⊥`, keeps the
jumps `ξ k` for which `T k ≤ τ`, on the event `{⊥ < τ}`. -/
theorem stopIndicator_sumSingleJump [OrderBot ι] (T : κ → Ω → WithTop ι) (ξ : κ → Ω → E)
    (τ : Ω → WithTop ι) :
    stopIndicator τ (sumSingleJump T ξ) =
      sumSingleJump T fun k ↦ {ω | ⊥ < τ ω ∧ T k ω ≤ τ ω}.indicator (ξ k) := by
  ext t ω
  simp only [sumSingleJump_apply, ← stopIndicator_singleJump, stopIndicator_apply]
  split_ifs <;> simp

end Stopping

/-- For locally finite times, a countable sum of adapted single-jump processes is adapted. By
`MeasureTheory.stronglyAdapted_singleJump`, this applies when every `T k` is a stopping time and
every `ξ k` is measurable for the σ-algebra of events known at time `T k`. -/
theorem stronglyAdapted_sumSingleJump {mΩ : MeasurableSpace Ω} [Preorder ι] [Countable κ]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    [TopologicalSpace.PseudoMetrizableSpace E] {𝓕 : Filtration ι mΩ}
    (hT : ∀ ω (t : ι), {k | T k ω ≤ t}.Finite)
    (h : ∀ k, StronglyAdapted 𝓕 (singleJump (T k) (ξ k))) :
    StronglyAdapted 𝓕 (sumSingleJump T ξ) := fun t ↦
  letI : MeasurableSpace Ω := 𝓕 t
  StronglyMeasurable.hasSum (fun k ↦ h k t) fun ω ↦ hasSum_singleJump (hT ω t)

/-! ### Paths in discrete time -/

/-- A path in discrete time is the sum of its initial value and of its increments, seen as single
jumps. Only the increments up to the current time matter. -/
theorem add_sum_singleJump_eq [AddCommGroup E] {M ζ : ℕ → Ω → E} {ω : Ω} {t n : ℕ}
    (htn : t ≤ n) (h : ∀ k, k + 1 ≤ t → ζ k ω = M (k + 1) ω - M k ω) :
    M 0 ω + ∑ k ∈ Finset.range n, singleJump (fun _ ↦ ((k + 1 : ℕ) : WithTop ℕ)) (ζ k) t ω =
      M t ω := by
  have hterm (k : ℕ) : singleJump (fun _ ↦ ((k + 1 : ℕ) : WithTop ℕ)) (ζ k) t ω =
      if k < t then M (k + 1) ω - M k ω else 0 := by
    split_ifs with hk
    · rw [← h k hk]
      exact singleJump_of_le (WithTop.coe_le_coe.2 hk)
    · exact singleJump_of_lt (WithTop.coe_lt_coe.2 (Nat.lt_succ_of_le (not_lt.1 hk)))
  simp_rw [hterm]
  rw [Finset.sum_range_ite_lt _ htn, Finset.sum_range_sub (M · ω), add_sub_cancel]

end MeasureTheory
