/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.NthDebut
public import TauCeti.Probability.Process.Predictable.Time
public import TauCeti.Probability.Process.SingleJump
public import TauCeti.Topology.Order.Cadlag.LargeJumps
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Progressive
import TauCeti.Topology.Order.LeftStep

/-!
# Exhausting the jumps of a càdlàg process

The *jump set* of a process `X` is the set of the pairs `(t, ω)` such that the path `X · ω` jumps at
time `t`. For a filtration satisfying the usual conditions, the jump set of a strongly adapted
càdlàg process is the disjoint union of the graphs of countably many stopping times. If the process
is strongly predictable, these times can be chosen predictable. The process takes its values in any
pseudo-emetric space.

The jumps are measured by `TauCeti.eJumpSize`: at a time `t` with a predecessor `s`, the size of the
jump is `edist (X s ω) (X t ω)`, and it is the distance from the left limit to the value at the
other times `t ≠ ⊥`. The statements therefore apply to the time set `ℕ`, where the jump set consists
of the pairs `(n + 1, ω)` such that `X (n + 1) ω ≠ X n ω` (`TauCeti.jumpSet_nat`).

The jump size is progressive for an adapted càdlàg process, and predictable for a predictable
process with left limits. The sets of jumps of size at least `k⁻¹` have sections with finitely many
points before any given time, so that the jump set is a thin set, and it is exhausted by the
successive debuts of these sets.

As a consequence, a predictable càdlàg process has almost surely no jump as soon as it has almost
surely no jump at every predictable time.

## Main definitions

* `TauCeti.jumpSet X`: the jump set of the process `X`.

## Main statements

* `TauCeti.jumpSet_singleJump`: the jump set of a process with a single jump is part of a graph.
* `MeasureTheory.StronglyAdapted.measurable_progressive_eJumpSize`,
  `MeasureTheory.IsStronglyPredictable.measurable_predictable_eJumpSize`: measurability of the jump
  size.
* `MeasureTheory.StronglyAdapted.exists_isStoppingTime_iUnion_stochGraph_eq_jumpSet`,
  `MeasureTheory.IsStronglyPredictable.exists_isPredictableTime_iUnion_stochGraph_eq_jumpSet`:
  exhaustion of the jumps of a càdlàg process by stopping times, or by predictable times.
* `MeasureTheory.StronglyAdapted.exists_isStoppingTime_ae_eJumpSize_ne_zero_iff`,
  `MeasureTheory.IsStronglyPredictable.exists_isPredictableTime_ae_eJumpSize_ne_zero_iff`: the same
  up to a null set, for a process whose paths are almost surely càdlàg.
* `MeasureTheory.StronglyAdapted.ae_forall_eJumpSize_eq_zero_iff`,
  `MeasureTheory.IsStronglyPredictable.ae_forall_eJumpSize_eq_zero_iff`: a process has almost surely
  no jump if and only if it has almost surely no jump at every stopping, or predictable, time.
* `MeasureTheory.StronglyAdapted.ae_continuous_iff`,
  `MeasureTheory.IsStronglyPredictable.ae_continuous_iff`: the same for the continuity of the paths,
  on a densely ordered time set.

## References

* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, 1.32.
* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, Theorem 7.7.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/JumpTimes.lean` by Rémy Degenne, declarations
`exists_isStoppingTime_jumpSet_eq` and `exists_isPredictableTime_jumpSet_eq`, and file
`BrownianMotion/StochasticIntegral/LeftLimitProcess.lean` by Rémy Degenne, for the approximation by
left steps in the measurability of the jump size.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

/-! ### The jump set of a process -/

section JumpSet

/-- The **jump set** of a process `X`: the set of pairs `(t, ω)` such that the path `X · ω` has a
jump at time `t`, that is a nonzero extended jump size. -/
def jumpSet {ι Ω E : Type*} [Preorder ι] [PseudoEMetricSpace E] (X : ι → Ω → E) : Set (ι × Ω) :=
  {p | eJumpSize (X · p.2) p.1 ≠ 0}

/-- A pair `(t, ω)` is in the jump set if and only if the jump size of the path at `t` is not
zero. -/
@[simp]
theorem mem_jumpSet_iff {ι Ω E : Type*} [Preorder ι] [PseudoEMetricSpace E] {X : ι → Ω → E}
    {p : ι × Ω} : p ∈ jumpSet X ↔ eJumpSize (X · p.2) p.1 ≠ 0 := Iff.rfl

/-- The jump set of a process indexed by `ℕ`, with values in a metric space, is the set of the pairs
`(n + 1, ω)` such that `X (n + 1) ω ≠ X n ω`. -/
theorem jumpSet_nat {Ω E : Type*} [EMetricSpace E] (X : ℕ → Ω → E) :
    jumpSet X = ⋃ n : ℕ, {n + 1} ×ˢ {ω | X (n + 1) ω ≠ X n ω} := by
  ext ⟨n, ω⟩
  cases n with
  | zero =>
    have h : eJumpSize (X · ω) 0 = 0 := eJumpSize_bot _
    simp [h]
  | succ n => simp [eq_comm]

/-- The jump set is the union over `k` of the sets of jumps of size at least `k⁻¹`. -/
theorem jumpSet_eq_iUnion {ι Ω E : Type*} [Preorder ι] [PseudoEMetricSpace E] (X : ι → Ω → E) :
    jumpSet X = ⋃ k : ℕ, {p : ι × Ω | (k : ℝ≥0∞)⁻¹ ≤ eJumpSize (X · p.2) p.1} := by
  ext p
  simp only [mem_jumpSet_iff, mem_iUnion, mem_ofPred_eq]
  refine ⟨fun h ↦ (ENNReal.exists_inv_nat_lt h).imp fun _ ↦ le_of_lt, fun ⟨k, hk⟩ h ↦ ?_⟩
  simp [h] at hk

/-- The jump set of the process that jumps from `0` to `ξ` at a random time `S` is the part of the
graph of `S` on `{ξ ≠ 0}`, without the least time. In particular the graph of every random time
`S > ⊥` is the jump set of a càdlàg process. -/
theorem jumpSet_singleJump {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [EMetricSpace E] [Zero E]
    (S : Ω → WithTop ι) (ξ : Ω → E) :
    jumpSet (singleJump S ξ) = stochGraph S ∩ Ioi ⊥ ×ˢ {ω | ξ ω ≠ 0} := by
  ext ⟨t, ω⟩
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  have hmin : ¬ IsMin t := mt isMin_iff_eq_bot.1 ht
  rcases lt_or_ge (S ω) t with hSt | hSt
  · -- After time `S ω` the path is constant.
    have h0 : eJumpSize (singleJump S ξ · ω) t = 0 := by
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hSt.ne_top
      refine eJumpSize_eq_zero_iff.2 (tendsto_const_nhds.congr' ?_)
      have hst : s < t := by rwa [← hs, WithTop.coe_lt_coe] at hSt
      filter_upwards [eventually_ge_atTop (⟨s, hst⟩ : Iio t)] with r hr
      rw [singleJump_of_le hSt.le, singleJump_of_le (hs ▸ WithTop.coe_le_coe.2 hr)]
    simp [h0, hSt.ne']
  · -- The path vanishes before time `S ω`.
    have h0 : eJumpSize (singleJump S ξ · ω) t = edist 0 (singleJump S ξ t ω) := by
      refine eJumpSize_eq_edist_of_tendsto hmin (tendsto_const_nhds.congr fun r ↦ ?_)
      exact (singleJump_of_lt ((WithTop.coe_lt_coe.2 r.property).trans_le hSt)).symm
    rcases hSt.eq_or_lt with hSt | hSt
    · simp [h0, hSt, ht.bot_lt, eq_comm]
    · simp [h0, singleJump_of_lt hSt, hSt.ne]

end JumpSet

end TauCeti

/-! ### Measurability of the jump size -/

namespace MeasureTheory

open TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}

section LinearOrder

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [PseudoEMetricSpace E] {ℱ : Filtration ι mΩ} {X : ι → Ω → E}

/-- There is a sequence of finite sets of times such that, for every path and every time `t` at
which the path has a left limit, the jump size at `t` is the limit of the distances between the
values of the path at `t` and at the left steps of `t` along these sets. -/
private theorem exists_seq_finset_tendsto_edist_leftStep (ι : Type*) [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] :
    ∃ s : ℕ → Finset ι, ∀ (f : ι → E) (t : ι), (∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) →
      Tendsto (fun n ↦ edist (f ((s n).leftStep t)) (f t)) atTop (𝓝 (eJumpSize f t)) := by
  obtain ⟨s, -, hs, hs'⟩ := exists_seq_finset_tendsto_leftStep ι
  refine ⟨s, fun f t ⟨l, hl⟩ ↦ ?_⟩
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  by_cases hcov : ∃ p, p ⋖ t
  · obtain ⟨p, hp⟩ := hcov
    rw [eJumpSize_of_covBy hp]
    exact tendsto_const_nhds.congr' ((hs p t hp).mono fun n hn ↦
      congrArg (fun r ↦ edist (f r) (f t)) hn.symm)
  · have hlim := (tendsto_edist_eJumpSize ((tendsto_comp_coe_Iio_atTop (not_exists.1 hcov)).2 hl))
    exact ((tendsto_comp_coe_Iio_atTop (f := fun r ↦ edist (f r) (f t)) (not_exists.1 hcov)).1
      hlim).comp (hs' t ht (not_exists.1 hcov))

/-- If `X` is a strongly adapted process with left limits, and its distance to every strongly
predictable process is measurable for a σ-algebra, then so is its jump size. -/
private theorem StronglyAdapted.measurable_eJumpSize_of_forall_edist (hX : StronglyAdapted ℱ X)
    (hlim : ∀ ω t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) {m : MeasurableSpace (ι × Ω)}
    (hm : ∀ Y : ι → Ω → E, IsStronglyPredictable ℱ Y →
      Measurable fun p : ι × Ω ↦ edist (Y p.1 p.2) (X p.1 p.2)) :
    Measurable fun p : ι × Ω ↦ eJumpSize (X · p.2) p.1 := by
  obtain ⟨s, hs⟩ := exists_seq_finset_tendsto_edist_leftStep (E := E) ι
  exact measurable_of_tendsto_metrizable
    (fun n ↦ hm _ (hX.isStronglyPredictable_comp_leftStep (s n)))
    (tendsto_pi_nhds.2 fun p ↦ hs _ _ (hlim p.2 p.1))

variable [MeasurableSpace ι] [OpensMeasurableSpace ι]

/-- The jump size of a strongly adapted càdlàg process is progressive. -/
theorem StronglyAdapted.measurable_progressive_eJumpSize (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, IsCadlag (X · ω)) :
    Measurable[ℱ.progressive] fun p : ι × Ω ↦ eJumpSize (X · p.2) p.1 := by
  have hprog := hX.isStronglyProgressive_of_isRightContinuous fun ω ↦ (hc ω).isRightContinuous
  refine hX.measurable_eJumpSize_of_forall_edist (fun ω ↦ (hc ω).tendsto_nhdsLT) fun Y hY ↦ ?_
  exact ℱ.measurable_progressive_iff.2 fun t ↦
    ((hY.isStronglyProgressive t).edist (hprog t)).measurable

/-- The jump size of a strongly predictable process with left limits is predictable. -/
theorem IsStronglyPredictable.measurable_predictable_eJumpSize (hX : IsStronglyPredictable ℱ X)
    (hlim : ∀ ω t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    Measurable[ℱ.predictable] fun p : ι × Ω ↦ eJumpSize (X · p.2) p.1 :=
  hX.stronglyAdapted.measurable_eJumpSize_of_forall_edist hlim fun _ hY ↦
    (StronglyMeasurable.edist hY hX).measurable

end LinearOrder

/-! ### Exhaustion of the jumps -/

/-- On a complete filtration, a strongly adapted process with almost surely càdlàg paths is
indistinguishable from a strongly adapted process with càdlàg paths, which is predictable if the
process is. -/
private theorem StronglyAdapted.exists_isCadlag_indist [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [PseudoEMetricSpace E] {ℱ : Filtration ι mΩ} {X : ι → Ω → E}
    {P : Measure Ω} [ℱ.IsComplete P] (hX : StronglyAdapted ℱ X) (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω)) :
    ∃ Y : ι → Ω → E, StronglyAdapted ℱ Y ∧
      (IsStronglyPredictable ℱ X → IsStronglyPredictable ℱ Y) ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact ⟨X, hX, id, hΩ.elim, .of_forall hΩ.elim⟩
  let : Zero E := ⟨X ⊥ ω₀⟩
  let G : Set Ω := {ω | IsCadlag (X · ω)}
  have hG : MeasurableSet[ℱ ⊥] G := .of_compl (Filtration.IsComplete.measurableSet_of_null hc ⊥)
  refine ⟨fun t ↦ G.indicator (X t), fun t ↦ (hX t).indicator (ℱ.mono bot_le _ hG),
    fun h ↦ h.indicator_of_bot hG, fun ω ↦ ?_, hc.mono fun ω hω t ↦ indicator_of_mem hω _⟩
  by_cases hω : ω ∈ G
  · simp only [indicator_of_mem hω]
    exact hω
  · simp only [indicator_of_notMem hω]
    exact continuous_const.isCadlag

section Exhaustion

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι] [StandardBorelSpace ι]
  [PseudoEMetricSpace E] {ℱ : Filtration ι mΩ} {X : ι → Ω → E}

/-- **Exhaustion of the jumps of an adapted càdlàg process by stopping times.** The jump set of a
strongly adapted càdlàg process is the disjoint union of the graphs of countably many stopping
times, for a right-continuous filtration with complete trims of an s-finite measure `P`, in
particular under `ℱ.IsComplete P`. -/
theorem StronglyAdapted.exists_isStoppingTime_iUnion_stochGraph_eq_jumpSet
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (X · ω)) (P : Measure Ω) [SFinite P]
    [ℱ.IsRightContinuous] [∀ t, (P.trim (ℱ.le t)).IsComplete] :
    ∃ T : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime ℱ (T n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (T n)) ∧ ⋃ n, stochGraph (T n) = jumpSet X := by
  rw [jumpSet_eq_iUnion]
  exact P.exists_isStoppingTime_iUnion_stochGraph_eq
    (fun k ↦ measurableSet_le measurable_const (hX.measurable_progressive_eJumpSize hc))
    fun k ω b _ ↦ (hc ω).finite_setOf_le_eJumpSize_inter_Iic (by simp) b

/-- **Exhaustion of the jumps of a predictable càdlàg process by predictable times.** The jump set
of a strongly predictable càdlàg process is the disjoint union of the graphs of countably many
predictable times, for a right-continuous filtration with complete trims of an s-finite measure `P`,
in particular under `ℱ.IsComplete P`. -/
theorem IsStronglyPredictable.exists_isPredictableTime_iUnion_stochGraph_eq_jumpSet
    (hX : IsStronglyPredictable ℱ X) (hc : ∀ ω, IsCadlag (X · ω)) (P : Measure Ω) [SFinite P]
    [ℱ.IsRightContinuous] [∀ t, (P.trim (ℱ.le t)).IsComplete] :
    ∃ T : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime ℱ (T n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (T n)) ∧ ⋃ n, stochGraph (T n) = jumpSet X := by
  rw [jumpSet_eq_iUnion]
  obtain ⟨T, hT, hdisj, hunion⟩ := P.exists_isStoppingTime_predictable_iUnion_stochGraph_eq
    (fun k : ℕ ↦ measurableSet_le measurable_const
      (hX.measurable_predictable_eJumpSize fun ω ↦ (hc ω).tendsto_nhdsLT))
    fun k ω b _ ↦ (hc ω).finite_setOf_le_eJumpSize_inter_Iic
      (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)) b
  exact ⟨T, fun n ↦ (isPredictableTime_iff_measurableSet_stochGraph (hT n).1).2 (hT n).2, hdisj,
    hunion⟩

variable {P : Measure Ω}

/-- The jumps of a strongly adapted process with almost surely càdlàg paths are, almost surely, the
finite values of countably many stopping times with disjoint graphs, under the usual conditions. -/
theorem StronglyAdapted.exists_isStoppingTime_ae_eJumpSize_ne_zero_iff [SFinite P]
    [ℱ.IsRightContinuous] [ℱ.IsComplete P] (hX : StronglyAdapted ℱ X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω)) :
    ∃ T : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime ℱ (T n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (T n)) ∧
      ∀ᵐ ω ∂P, ∀ t, eJumpSize (X · ω) t ≠ 0 ↔ ∃ n, T n ω = t := by
  obtain ⟨Y, hY, -, hYc, hYX⟩ := hX.exists_isCadlag_indist hc
  obtain ⟨T, hT, hdisj, hunion⟩ := hY.exists_isStoppingTime_iUnion_stochGraph_eq_jumpSet hYc P
  refine ⟨T, hT, hdisj, hYX.mono fun ω hω t ↦ ?_⟩
  simpa [hω, eq_comm] using (Set.ext_iff.1 hunion (t, ω)).symm

/-- The jumps of a strongly predictable process with almost surely càdlàg paths are, almost surely,
the finite values of countably many predictable times with disjoint graphs, under the usual
conditions. -/
theorem IsStronglyPredictable.exists_isPredictableTime_ae_eJumpSize_ne_zero_iff [SFinite P]
    [ℱ.IsRightContinuous] [ℱ.IsComplete P] (hX : IsStronglyPredictable ℱ X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω)) :
    ∃ T : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime ℱ (T n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (T n)) ∧
      ∀ᵐ ω ∂P, ∀ t, eJumpSize (X · ω) t ≠ 0 ↔ ∃ n, T n ω = t := by
  obtain ⟨Y, -, hY, hYc, hYX⟩ := hX.stronglyAdapted.exists_isCadlag_indist hc
  obtain ⟨T, hT, hdisj, hunion⟩ :=
    (hY hX).exists_isPredictableTime_iUnion_stochGraph_eq_jumpSet hYc P
  refine ⟨T, hT, hdisj, hYX.mono fun ω hω t ↦ ?_⟩
  simpa [hω, eq_comm] using (Set.ext_iff.1 hunion (t, ω)).symm

/-! ### Processes without jumps -/

/-- If the jumps of a process are almost surely covered by countably many random times in a class,
then the process has almost surely no jump if and only if it has almost surely no jump at every time
of the class. -/
private theorem ae_forall_eJumpSize_eq_zero_iff_of_exists {ι : Type*} [Preorder ι]
    {X : ι → Ω → E} {p : (Ω → WithTop ι) → Prop}
    (h : ∃ T : ℕ → Ω → WithTop ι, (∀ n, p (T n)) ∧ Pairwise (Disjoint on fun n ↦ stochGraph (T n)) ∧
      ∀ᵐ ω ∂P, ∀ t, eJumpSize (X · ω) t ≠ 0 ↔ ∃ n, T n ω = t) :
    (∀ᵐ ω ∂P, ∀ t, eJumpSize (X · ω) t = 0) ↔
      ∀ τ, p τ → ∀ᵐ ω ∂P, ∀ t : ι, τ ω = t → eJumpSize (X · ω) t = 0 := by
  refine ⟨fun h τ _ ↦ h.mono fun ω hω t _ ↦ hω t, fun h0 ↦ ?_⟩
  obtain ⟨T, hT, -, hjump⟩ := h
  filter_upwards [hjump, ae_all_iff.2 fun n ↦ h0 (T n) (hT n)] with ω hω hω0 t
  by_contra hne
  obtain ⟨n, hn⟩ := (hω t).1 hne
  exact hne (hω0 n t hn)

/-- A strongly adapted process with almost surely càdlàg paths has almost surely no jump if and only
if it has almost surely no jump at every stopping time, under the usual conditions. -/
theorem StronglyAdapted.ae_forall_eJumpSize_eq_zero_iff [SFinite P]
    [ℱ.IsRightContinuous] [ℱ.IsComplete P] (hX : StronglyAdapted ℱ X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω)) :
    (∀ᵐ ω ∂P, ∀ t, eJumpSize (X · ω) t = 0) ↔ ∀ τ : Ω → WithTop ι, IsStoppingTime ℱ τ →
      ∀ᵐ ω ∂P, ∀ t : ι, τ ω = t → eJumpSize (X · ω) t = 0 :=
  ae_forall_eJumpSize_eq_zero_iff_of_exists (hX.exists_isStoppingTime_ae_eJumpSize_ne_zero_iff hc)

/-- A strongly predictable process with almost surely càdlàg paths has almost surely no jump if and
only if it has almost surely no jump at every predictable time, under the usual conditions. -/
theorem IsStronglyPredictable.ae_forall_eJumpSize_eq_zero_iff [SFinite P]
    [ℱ.IsRightContinuous] [ℱ.IsComplete P] (hX : IsStronglyPredictable ℱ X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω)) :
    (∀ᵐ ω ∂P, ∀ t, eJumpSize (X · ω) t = 0) ↔ ∀ τ : Ω → WithTop ι, IsPredictableTime ℱ τ →
      ∀ᵐ ω ∂P, ∀ t : ι, τ ω = t → eJumpSize (X · ω) t = 0 :=
  ae_forall_eJumpSize_eq_zero_iff_of_exists
    (hX.exists_isPredictableTime_ae_eJumpSize_ne_zero_iff hc)

omit [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  [StandardBorelSpace ι] in
/-- For almost surely càdlàg paths on a densely ordered time set, the absence of jumps is the
continuity of the paths. -/
private theorem ae_continuous_iff_of_ae_forall_eJumpSize_eq_zero_iff [DenselyOrdered ι]
    {p : (Ω → WithTop ι) → Prop} (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω))
    (h : (∀ᵐ ω ∂P, ∀ t, eJumpSize (X · ω) t = 0) ↔
      ∀ τ, p τ → ∀ᵐ ω ∂P, ∀ t : ι, τ ω = t → eJumpSize (X · ω) t = 0) :
    (∀ᵐ ω ∂P, Continuous (X · ω)) ↔
      ∀ τ, p τ → ∀ᵐ ω ∂P, ∀ t : ι, τ ω = t → ContinuousAt (X · ω) t := by
  rw [eventually_congr (hc.mono fun ω hω ↦
    hω.isRightContinuous.continuous_iff_forall_eJumpSize_eq_zero), h]
  exact forall₂_congr fun τ _ ↦ eventually_congr <| hc.mono fun ω hω ↦ forall₂_congr fun t _ ↦
    (hω.isRightContinuous.continuousAt_iff_eJumpSize_eq_zero
      fun _ ↦ not_covBy_of_denselyOrdered).symm

/-- On a densely ordered time set, a strongly adapted process with almost surely càdlàg paths has
almost surely continuous paths if and only if its paths are almost surely continuous at every
stopping time, under the usual conditions. -/
theorem StronglyAdapted.ae_continuous_iff [DenselyOrdered ι] [SFinite P]
    [ℱ.IsRightContinuous] [ℱ.IsComplete P] (hX : StronglyAdapted ℱ X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω)) :
    (∀ᵐ ω ∂P, Continuous (X · ω)) ↔ ∀ τ : Ω → WithTop ι, IsStoppingTime ℱ τ →
      ∀ᵐ ω ∂P, ∀ t : ι, τ ω = t → ContinuousAt (X · ω) t :=
  ae_continuous_iff_of_ae_forall_eJumpSize_eq_zero_iff hc (hX.ae_forall_eJumpSize_eq_zero_iff hc)

/-- On a densely ordered time set, a strongly predictable process with almost surely càdlàg paths
has almost surely continuous paths if and only if its paths are almost surely continuous at every
predictable time, under the usual conditions. -/
theorem IsStronglyPredictable.ae_continuous_iff [DenselyOrdered ι] [SFinite P]
    [ℱ.IsRightContinuous] [ℱ.IsComplete P] (hX : IsStronglyPredictable ℱ X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (X · ω)) :
    (∀ᵐ ω ∂P, Continuous (X · ω)) ↔ ∀ τ : Ω → WithTop ι, IsPredictableTime ℱ τ →
      ∀ᵐ ω ∂P, ∀ t : ι, τ ω = t → ContinuousAt (X · ω) t :=
  ae_continuous_iff_of_ae_forall_eJumpSize_eq_zero_iff hc (hX.ae_forall_eJumpSize_eq_zero_iff hc)

end Exhaustion

end MeasureTheory
