/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.MeasureTheory.SetSemiring
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Order.Interval.Set.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Elementary predictable sets and predictability of adapted processes

Strongly predictable processes are stable under the pointwise algebraic operations, under
continuous maps, and under multiplication by the indicator of a predictable set, in particular of an
event known at the initial time;
processes constant in time with a value known at the initial time are strongly predictable. The
sample coordinate is measurable from the predictable sigma-algebra to the initial one, and the
section of a predictable set at a time `t` is known at time `t`. Truncating
a strongly predictable process where its norm exceeds a level gives strongly predictable processes
that are bounded and converge pointwise to it, as needed to reduce statements to bounded
integrands.

The generators of the predictable sigma-algebra form a pi-system on any linearly ordered index
with a bottom element. Initial slices and bounded predictable rectangles form a semiring of sets,
the setting in which countably additive contents extend to measures, and they generate the
predictable sigma-algebra when the time index has a countable cofinal sequence.

Left-continuous adapted processes in nonnegative real time are strongly predictable. The proof uses
left endpoint step approximations on countable regular partitions, including the initial value
on the predictable time-zero slice. Continuous paths give a corollary. This supplies predictability
of continuous asset processes and hence of Borel functions of time and those assets.

Predictable sets are measurable in the ambient time-product sigma-algebra. A sample-space
map measurable at each time induces a measurable map of predictable sigma-algebras.

An adapted process with almost-surely left-continuous paths has a predictable indistinguishable
version, even when the filtration is neither complete nor right-continuous. This does not assert
literal predictability of the original process or everywhere left continuity of the selected
version.

The time projection is measurable for the predictable sigma-algebra, so deterministic Borel
time dependence can be combined with predictable processes. A predictably measurable function
remains strongly predictable when extended by zero outside a measurable set of times.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991,
  Chapter 1, for predictable versions of adapted continuous processes.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal Topology

/-- A height strongly measurable for the filtration at the left endpoint `s`, extended by zero
outside `(s, t]`, is strongly predictable. -/
theorem MeasureTheory.Filtration.stronglyMeasurable_indicator_Ioc_predictable
    {ι Ω E : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace E] [Zero E] (ℱ : Filtration ι m) (s t : ι) {a : Ω → E}
    (ha : StronglyMeasurable[ℱ s] a) :
    StronglyMeasurable[ℱ.predictable]
      (fun p : ι × Ω ↦ (Ioc s t).indicator (fun _ ↦ a p.2) p.1) :=
  ha.indicator_prod (fun _ hA ↦ measurableSet_predictable_Ioc_prod s t hA)

/-- A height strongly measurable for the filtration at `s`, extended by zero outside `(s, ∞)`, is
strongly predictable. -/
theorem MeasureTheory.Filtration.stronglyMeasurable_indicator_Ioi_predictable
    {ι Ω E : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace E] [Zero E] (ℱ : Filtration ι m) (s : ι) {a : Ω → E}
    (ha : StronglyMeasurable[ℱ s] a) :
    StronglyMeasurable[ℱ.predictable]
      (fun p : ι × Ω ↦ (Ioi s).indicator (fun _ ↦ a p.2) p.1) :=
  ha.indicator_prod (fun _ hA ↦ measurableSet_predictable_Ioi_prod hA)

section Arithmetic

variable {ι Ω E : Type*} {m : MeasurableSpace Ω} [Preorder ι] [OrderBot ι]
  [TopologicalSpace E] {ℱ : Filtration ι m} {H K : ι → Ω → E}

/-- The sum of two strongly predictable processes is strongly predictable. -/
theorem MeasureTheory.IsStronglyPredictable.add [Add E] [ContinuousAdd E]
    (hH : IsStronglyPredictable ℱ H) (hK : IsStronglyPredictable ℱ K) :
    IsStronglyPredictable ℱ (fun t ω ↦ H t ω + K t ω) := by
  -- Uncurrying respects pointwise addition; predictability is strong measurability.
  unfold IsStronglyPredictable at *
  exact hH.add hK

/-- The product of two strongly predictable processes is strongly predictable. -/
theorem MeasureTheory.IsStronglyPredictable.mul [Mul E] [ContinuousMul E]
    (hH : IsStronglyPredictable ℱ H) (hK : IsStronglyPredictable ℱ K) :
    IsStronglyPredictable ℱ (fun t ω ↦ H t ω * K t ω) := by
  -- Uncurrying respects pointwise multiplication; predictability is strong measurability.
  unfold IsStronglyPredictable at *
  exact hH.mul hK

/-- Multiplying a strongly predictable process after `u` by an `ℱ u`-strongly measurable random
variable and extending by zero up to `u` yields a strongly predictable process. -/
theorem MeasureTheory.IsStronglyPredictable.indicator_Ioi_mul
    {ι : Type*} [LinearOrder ι] [OrderBot ι] {ℱ : Filtration ι m} {H : ι → Ω → E}
    [MulZeroClass E] [ContinuousMul E] (hH : IsStronglyPredictable ℱ H)
    {u : ι} {ξ : Ω → E} (hξ : StronglyMeasurable[ℱ u] ξ) :
    IsStronglyPredictable ℱ (fun t ω ↦ (Ioi u).indicator (fun s ↦ ξ ω * H s ω) t) := by
  have hξ_pred : IsStronglyPredictable ℱ (fun t ω ↦ (Ioi u).indicator (fun _ ↦ ξ ω) t) :=
    ℱ.stronglyMeasurable_indicator_Ioi_predictable u hξ
  convert hξ_pred.mul hH using 1
  ext t ω
  by_cases ht : u < t <;> simp [ht]

/-- Inversion, with zero sent to zero, preserves strong predictability. -/
theorem MeasureTheory.IsStronglyPredictable.inv₀ [GroupWithZero E] [ContinuousInv₀ E]
    [MetrizableSpace E] (h : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun t ω ↦ (H t ω)⁻¹) := by
  -- Uncurrying respects pointwise inversion; predictability is strong measurability.
  unfold IsStronglyPredictable at *
  exact h.inv₀

/-- Multiplication by a constant preserves strong predictability. -/
theorem MeasureTheory.IsStronglyPredictable.const_mul [Mul E] [ContinuousMul E]
    (h : IsStronglyPredictable ℱ H) (c : E) :
    IsStronglyPredictable ℱ (fun t ω ↦ c * H t ω) := by
  -- Uncurrying respects pointwise multiplication; predictability is strong measurability.
  unfold IsStronglyPredictable at *
  exact h.const_mul c

/-- A process constant in time and in the sample point is strongly predictable. -/
theorem MeasureTheory.isStronglyPredictable_const (ℱ : Filtration ι m) (c : E) :
    IsStronglyPredictable ℱ (fun _ _ ↦ c : ι → Ω → E) :=
  stronglyMeasurable_const

/-- The pointwise inverse of a strongly predictable process is strongly predictable. -/
@[to_additive /-- The pointwise negation of a strongly predictable process is strongly
predictable. -/]
theorem MeasureTheory.IsStronglyPredictable.inv [Inv E] [ContinuousInv E]
    (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun t ω ↦ (H t ω)⁻¹) := by
  -- Uncurrying respects pointwise inversion; predictability is strong measurability.
  unfold IsStronglyPredictable at *
  exact hH.inv

/-- The pointwise quotient of two strongly predictable processes is strongly predictable. -/
@[to_additive sub /-- The pointwise difference of two strongly predictable processes is strongly
predictable. -/]
theorem MeasureTheory.IsStronglyPredictable.div' [Div E] [ContinuousDiv E]
    (hH : IsStronglyPredictable ℱ H) (hK : IsStronglyPredictable ℱ K) :
    IsStronglyPredictable ℱ (fun t ω ↦ H t ω / K t ω) := by
  -- Uncurrying respects pointwise division; predictability is strong measurability.
  unfold IsStronglyPredictable at *
  exact hH.div' hK

/-- Scalar multiplication by a constant preserves strong predictability. -/
theorem MeasureTheory.IsStronglyPredictable.const_smul {𝕜 : Type*} [SMul 𝕜 E]
    [ContinuousConstSMul 𝕜 E] (hH : IsStronglyPredictable ℱ H) (c : 𝕜) :
    IsStronglyPredictable ℱ (fun t ω ↦ c • H t ω) := by
  -- Uncurrying respects pointwise scalar multiplication.
  unfold IsStronglyPredictable at *
  exact hH.const_smul c

/-- The pointwise product of a strongly predictable scalar process and a strongly predictable
process is strongly predictable. -/
theorem MeasureTheory.IsStronglyPredictable.smul {𝕜 : Type*} [TopologicalSpace 𝕜] [SMul 𝕜 E]
    [ContinuousSMul 𝕜 E] {c : ι → Ω → 𝕜} (hc : IsStronglyPredictable ℱ c)
    (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun t ω ↦ c t ω • H t ω) := by
  -- Uncurrying respects pointwise scalar multiplication.
  unfold IsStronglyPredictable at *
  exact hc.smul hH

/-- The image of a strongly predictable process by a continuous map is strongly predictable. -/
theorem MeasureTheory.IsStronglyPredictable.continuous_comp {F : Type*} [TopologicalSpace F]
    (hH : IsStronglyPredictable ℱ H) {g : E → F} (hg : Continuous g) :
    IsStronglyPredictable ℱ (fun t ω ↦ g (H t ω)) := by
  -- Uncurrying commutes with postcomposition by `g`.
  unfold IsStronglyPredictable at *
  exact hg.comp_stronglyMeasurable hH

/-- The norm of a strongly predictable process is strongly predictable. -/
theorem MeasureTheory.IsStronglyPredictable.norm {E : Type*} [SeminormedAddGroup E]
    {H : ι → Ω → E} (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun t ω ↦ ‖H t ω‖) :=
  hH.continuous_comp continuous_norm

/-- A strongly predictable process, extended by zero outside a predictable set of pairs `(t, ω)`, is
strongly predictable. -/
protected theorem MeasureTheory.IsStronglyPredictable.indicator [Zero E]
    (hH : IsStronglyPredictable ℱ H) {S : Set (ι × Ω)} (hS : MeasurableSet[ℱ.predictable] S) :
    IsStronglyPredictable ℱ (Function.curry (S.indicator (Function.uncurry H))) := by
  -- Uncurrying a curried function gives it back; predictability is strong measurability.
  unfold IsStronglyPredictable at *
  exact StronglyMeasurable.indicator hH hS

end Arithmetic

section Initial

variable {ι Ω E : Type*} {m : MeasurableSpace Ω} [PartialOrder ι] [OrderBot ι]
  {ℱ : Filtration ι m}

/-- The sample coordinate is measurable from the predictable sigma-algebra to the initial
sigma-algebra `ℱ ⊥`: an event known at the initial time gives the predictable set `univ ×ˢ A`. -/
theorem MeasureTheory.Filtration.measurable_snd_predictable (ℱ : Filtration ι m) :
    Measurable[ℱ.predictable, ℱ ⊥] (Prod.snd : ι × Ω → Ω) := by
  intro A hA
  have he : (Prod.snd ⁻¹' A : Set (ι × Ω)) = {⊥} ×ˢ A ∪ Ioi ⊥ ×ˢ A := by
    rw [← union_prod, singleton_union, insert_Ioi, Ici_bot, univ_prod]
  rw [he]
  exact (MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨A, hA, rfl⟩)).union
    (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨⊥, A, hA, rfl⟩))

/-- For an event `A` known at the initial time, the set `univ ×ˢ A` is predictable. -/
theorem MeasureTheory.measurableSet_predictable_univ_prod {A : Set Ω}
    (hA : MeasurableSet[ℱ ⊥] A) : MeasurableSet[ℱ.predictable] (univ ×ˢ A : Set (ι × Ω)) := by
  rw [univ_prod]
  exact ℱ.measurable_snd_predictable hA

/-- A process constant in time, whose value is strongly measurable for the initial
sigma-algebra `ℱ ⊥`, is strongly predictable. -/
theorem MeasureTheory.isStronglyPredictable_const_bot [TopologicalSpace E] {ξ : Ω → E}
    (hξ : StronglyMeasurable[ℱ ⊥] ξ) : IsStronglyPredictable ℱ (fun (_ : ι) ω ↦ ξ ω) :=
  hξ.comp_measurable ℱ.measurable_snd_predictable

/-- Multiplying a strongly predictable process by the indicator of an event known at the
initial time preserves strong predictability. -/
theorem MeasureTheory.IsStronglyPredictable.indicator_of_bot [TopologicalSpace E] [Zero E]
    {H : ι → Ω → E} (hH : IsStronglyPredictable ℱ H) {A : Set Ω}
    (hA : MeasurableSet[ℱ ⊥] A) : IsStronglyPredictable ℱ (fun t ↦ A.indicator (H t)) := by
  have he : Function.uncurry (fun t ↦ A.indicator (H t)) =
      (univ ×ˢ A).indicator (Function.uncurry H) := by
    ext ⟨t, ω⟩
    by_cases hω : ω ∈ A <;> simp [hω]
  unfold IsStronglyPredictable at *
  rw [he]
  exact hH.indicator (measurableSet_predictable_univ_prod hA)

end Initial

/-- The section map `ω ↦ (t, ω)` at a fixed time `t` is measurable from `ℱ t` to the predictable
sigma-algebra: the section of a predictable set at time `t` is known at time `t`. -/
theorem MeasureTheory.Filtration.measurable_prodMk_predictable {ι Ω : Type*}
    {m : MeasurableSpace Ω} [Preorder ι] [OrderBot ι] (ℱ : Filtration ι m) (t : ι) :
    Measurable[ℱ t, ℱ.predictable] (Prod.mk t : Ω → ι × Ω) := by
  classical
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  refine measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) (fun i A hA ↦ ?_)
  · rw [MeasurableSpace.map_def, mk_preimage_prod_right_eq_if]
    split_ifs
    exacts [ℱ.mono bot_le _ hA, @MeasurableSet.empty _ (ℱ t)]
  · rw [MeasurableSpace.map_def, mk_preimage_prod_right_eq_if]
    split_ifs with hi
    exacts [ℱ.mono (le_of_lt hi) _ hA, @MeasurableSet.empty _ (ℱ t)]

/-- For an event `A` known at the initial time, the set `Iic i ×ˢ A` is predictable. -/
theorem MeasureTheory.measurableSet_predictable_Iic_prod {ι Ω : Type*} {m : MeasurableSpace Ω}
    [LinearOrder ι] [OrderBot ι] {ℱ : Filtration ι m} (i : ι) {A : Set Ω}
    (hA : MeasurableSet[ℱ ⊥] A) : MeasurableSet[ℱ.predictable] (Iic i ×ˢ A) := by
  have he : Iic i ×ˢ A = univ ×ˢ A \ Ioi i ×ˢ A := by
    rw [prod_sdiff_prod, Set.sdiff_self, prod_empty, empty_union, ← compl_eq_univ_sdiff,
      compl_Ioi]
  rw [he]
  exact (measurableSet_predictable_univ_prod hA).diff
    (measurableSet_predictable_Ioi_prod (ℱ.mono bot_le _ hA))

section Truncation

variable {ι Ω E : Type*} {m : MeasurableSpace Ω} [Preorder ι] [OrderBot ι]
  [SeminormedAddGroup E] {ℱ : Filtration ι m} {V : ι → Ω → E}

/-- Truncating a strongly predictable process to the points where its norm is at most `c`,
and setting it to zero elsewhere, preserves strong predictability. -/
theorem MeasureTheory.IsStronglyPredictable.ite_norm_le (hV : IsStronglyPredictable ℱ V)
    (c : ℝ) : IsStronglyPredictable ℱ (fun t ω ↦ if ‖V t ω‖ ≤ c then V t ω else 0) := by
  have hle : MeasurableSet[ℱ.predictable] {p : ι × Ω | ‖Function.uncurry V p‖ ≤ c} :=
    measurableSet_le (StronglyMeasurable.measurable hV.norm) measurable_const
  unfold IsStronglyPredictable at *
  exact StronglyMeasurable.ite hle hV stronglyMeasurable_const

/-- Truncating a real strongly predictable process to the points where its absolute value is at
most `c`, and setting it to zero elsewhere, preserves strong predictability. -/
theorem MeasureTheory.IsStronglyPredictable.ite_abs_le {V : ι → Ω → ℝ}
    (hV : IsStronglyPredictable ℱ V) (c : ℝ) :
    IsStronglyPredictable ℱ (fun t ω ↦ if |V t ω| ≤ c then V t ω else 0) := by
  simpa only [Real.norm_eq_abs] using hV.ite_norm_le c

/-- A strongly predictable process is the pointwise limit of strongly predictable processes
`W n`, each equal at every point to the process or to zero, and bounded in norm by `n` and by
the norm of the process. -/
theorem MeasureTheory.IsStronglyPredictable.exists_seq_tendsto_norm_le
    (hV : IsStronglyPredictable ℱ V) :
    ∃ W : ℕ → ι → Ω → E, (∀ n, IsStronglyPredictable ℱ (W n)) ∧
      (∀ n t ω, W n t ω = V t ω ∨ W n t ω = 0) ∧ (∀ n t ω, ‖W n t ω‖ ≤ n) ∧
      (∀ n t ω, ‖W n t ω‖ ≤ ‖V t ω‖) ∧
      ∀ t ω, Tendsto (fun n ↦ W n t ω) atTop (𝓝 (V t ω)) := by
  refine ⟨fun n t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0, fun n ↦ hV.ite_norm_le n,
    fun n t ω ↦ ite_eq_or_eq _ _ _, fun n t ω ↦ ?_, fun n t ω ↦ ?_, fun t ω ↦ ?_⟩
  · simpa only [Set.indicator_apply, mem_ofPred_eq] using
      TauCeti.norm_indicator_setOf_norm_le_le (V t) n.cast_nonneg ω
  · simpa only [Set.indicator_apply, mem_ofPred_eq] using
      norm_indicator_le_norm_self (s := {ω | ‖V t ω‖ ≤ n}) (V t) ω
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖V t ω‖] with n hn
    exact (ite_eq_left hn).symm

end Truncation

namespace MeasureTheory.Filtration

/-- Enlarging a filtration enlarges its predictable sigma-algebra. -/
theorem predictable_mono {ι Ω : Type*} [Preorder ι] [OrderBot ι]
    {m : MeasurableSpace Ω} {ℱ 𝒢 : Filtration ι m} (h : ℱ ≤ 𝒢) :
    ℱ.predictable ≤ 𝒢.predictable := by
  apply MeasurableSpace.generateFrom_mono
  rintro s (⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩)
  · exact Or.inl ⟨A, h _ _ hA, rfl⟩
  · exact Or.inr ⟨t, A, h _ _ hA, rfl⟩

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {m : MeasurableSpace Ω}
    (ℱ : Filtration ι m)

/-- Elementary predictable sets are initial slices `{⊥} ×ˢ A` with `A ∈ ℱ ⊥`, and
bounded rectangles `Ioc s t ×ˢ A` with `A ∈ ℱ s`. If `t ≤ s`, the rectangle is empty. -/
def elementarySets : Set (Set (ι × Ω)) :=
  {u | ∃ A, MeasurableSet[ℱ ⊥] A ∧ u = {⊥} ×ˢ A} ∪
    {u | ∃ s t A, MeasurableSet[ℱ s] A ∧ u = Ioc s t ×ˢ A}

/-- Membership in the elementary predictable rectangles, including the initial slice. -/
@[simp]
theorem mem_elementarySets_iff {u : Set (ι × Ω)} :
    u ∈ ℱ.elementarySets ↔
      (∃ A, MeasurableSet[ℱ ⊥] A ∧ u = {⊥} ×ˢ A) ∨
        ∃ s t A, MeasurableSet[ℱ s] A ∧ u = Ioc s t ×ˢ A := Iff.rfl

/-- An initial slice measurable at the bottom time is elementary predictable. -/
theorem singleton_bot_prod_mem_elementarySets {A : Set Ω}
    (hA : MeasurableSet[ℱ ⊥] A) : {⊥} ×ˢ A ∈ ℱ.elementarySets :=
  (mem_elementarySets_iff ℱ).mpr (Or.inl ⟨A, hA, rfl⟩)

/-- A bounded rectangle with its spatial set measurable at the left endpoint is
elementary predictable. -/
theorem Ioc_prod_mem_elementarySets (s t : ι) {A : Set Ω}
    (hA : MeasurableSet[ℱ s] A) : Ioc s t ×ˢ A ∈ ℱ.elementarySets :=
  (mem_elementarySets_iff ℱ).mpr (Or.inr ⟨s, t, A, hA, rfl⟩)

/-- Every elementary set is predictable. -/
theorem measurableSet_predictable_of_mem_elementarySets {u : Set (ι × Ω)}
    (hu : u ∈ ℱ.elementarySets) : MeasurableSet[ℱ.predictable] u := by
  rcases hu with ⟨A, hA, rfl⟩ | ⟨s, t, A, hA, rfl⟩
  · exact measurableSet_predictable_singleton_bot_prod hA
  · exact measurableSet_predictable_Ioc_prod s t hA

/-- The generators of the predictable sigma-algebra, the sets `{⊥} ×ˢ A` with `A ∈ ℱ ⊥` and
`Ioi i ×ˢ A` with `A ∈ ℱ i`, form a pi-system. -/
theorem isPiSystem_predictable_generators :
    IsPiSystem ({s | ∃ A, MeasurableSet[ℱ ⊥] A ∧ s = {⊥} ×ˢ A} ∪
      {s | ∃ i A, MeasurableSet[ℱ i] A ∧ s = Ioi i ×ˢ A}) := by
  rintro - (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩) - (⟨B, hB, rfl⟩ | ⟨j, B, hB, rfl⟩) hne
  · exact Or.inl ⟨A ∩ B, hA.inter hB, by rw [prod_inter_prod, inter_self]⟩
  · obtain ⟨p, ⟨hp, -⟩, hpj, -⟩ := hne
    exact absurd (mem_singleton_iff.mp hp ▸ hpj) not_lt_bot
  · obtain ⟨p, ⟨hpi, -⟩, hp, -⟩ := hne
    exact absurd (mem_singleton_iff.mp hp ▸ hpi) not_lt_bot
  · refine Or.inr ⟨max i j, A ∩ B,
      (ℱ.mono (le_max_left i j) _ hA).inter (ℱ.mono (le_max_right i j) _ hB), ?_⟩
    rw [prod_inter_prod, Ioi_inter_Ioi]

/-- The part up to time `T` of a generator of the predictable sigma-algebra, `{⊥} ×ˢ A` with
`A ∈ ℱ ⊥` or `Ioi i ×ˢ A` with `A ∈ ℱ i`, is an elementary predictable set. -/
theorem inter_Iic_prod_univ_mem_elementarySets {u : Set (ι × Ω)}
    (hu : u ∈ {s | ∃ A, MeasurableSet[ℱ ⊥] A ∧ s = {⊥} ×ˢ A} ∪
      {s | ∃ i A, MeasurableSet[ℱ i] A ∧ s = Ioi i ×ˢ A}) (T : ι) :
    u ∩ Iic T ×ˢ univ ∈ ℱ.elementarySets := by
  rcases hu with ⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩
  · rw [prod_inter_prod, inter_univ, inter_eq_left.2 (singleton_subset_iff.2 (mem_Iic.2 bot_le))]
    exact ℱ.singleton_bot_prod_mem_elementarySets hA
  · rw [prod_inter_prod, inter_univ, Ioi_inter_Iic]
    exact ℱ.Ioc_prod_mem_elementarySets i T hA

-- High priority, so that `simp` tries this before unfolding with `mem_elementarySets_iff`.
/-- The empty set is an elementary predictable set. -/
@[simp high]
theorem empty_mem_elementarySets : (∅ : Set (ι × Ω)) ∈ ℱ.elementarySets :=
  Or.inl ⟨∅, @MeasurableSet.empty _ (ℱ ⊥), prod_empty.symm⟩

/-- The intersection of two elementary predictable sets is elementary predictable. -/
theorem inter_mem_elementarySets {u v : Set (ι × Ω)} (hu : u ∈ ℱ.elementarySets)
    (hv : v ∈ ℱ.elementarySets) : u ∩ v ∈ ℱ.elementarySets := by
  rcases hu with ⟨A, hA, rfl⟩ | ⟨s, t, A, hA, rfl⟩ <;>
    rcases hv with ⟨B, hB, rfl⟩ | ⟨s', t', B, hB, rfl⟩
  · exact Or.inl ⟨A ∩ B, hA.inter hB, by rw [prod_inter_prod, inter_self]⟩
  · rw [prod_inter_prod, show ({⊥} : Set ι) ∩ Ioc s' t' = ∅ by simp, empty_prod]
    exact ℱ.empty_mem_elementarySets
  · rw [prod_inter_prod, show Ioc s t ∩ ({⊥} : Set ι) = ∅ by simp, empty_prod]
    exact ℱ.empty_mem_elementarySets
  · refine Or.inr ⟨max s s', min t t', A ∩ B,
      (ℱ.mono (le_max_left s s') _ hA).inter (ℱ.mono (le_max_right s s') _ hB), ?_⟩
    rw [prod_inter_prod, Ioc_inter_Ioc]

/-- The elementary predictable sets form a semiring of sets: they contain the empty set, are
stable under intersection, and the difference of two of them is a finite disjoint union of
elementary predictable sets. -/
theorem isSetSemiring_elementarySets : IsSetSemiring ℱ.elementarySets where
  empty_mem := ℱ.empty_mem_elementarySets
  inter_mem _ hu _ hv := ℱ.inter_mem_elementarySets hu hv
  sdiff_eq_sUnion' := by
    classical
    rintro - (⟨A, hA, rfl⟩ | ⟨s, t, A, hA, rfl⟩) - (⟨B, hB, rfl⟩ | ⟨s', t', B, hB, rfl⟩)
    · refine ⟨{{⊥} ×ˢ (A \ B)}, by simpa using Or.inl ⟨A \ B, hA.diff hB, rfl⟩, by simp, ?_⟩
      rw [Finset.coe_singleton, sUnion_singleton, prod_sdiff_prod, Set.sdiff_self, empty_prod,
        union_empty]
    · refine ⟨{{⊥} ×ˢ A}, by simpa using ℱ.singleton_bot_prod_mem_elementarySets hA, by simp, ?_⟩
      rw [Finset.coe_singleton, sUnion_singleton, sdiff_eq_left]
      exact disjoint_prod.mpr (Or.inl (disjoint_iff_inter_eq_empty.mpr (by simp)))
    · refine ⟨{Ioc s t ×ˢ A}, by simpa using ℱ.Ioc_prod_mem_elementarySets s t hA, by simp, ?_⟩
      rw [Finset.coe_singleton, sUnion_singleton, sdiff_eq_left]
      exact disjoint_prod.mpr (Or.inl (disjoint_iff_inter_eq_empty.mpr (by simp)))
    · -- Cut `Ioc s t` at `u = max s s'` and `w = max u v`, where `Ioc u v` is its intersection
      -- with `Ioc s' t'`: the middle piece keeps `A \ B`, the outer pieces keep `A`.
      set u := max s s'
      set v := min t t'
      set w := max u v
      refine ⟨{Ioc s (min t u) ×ˢ A, Ioc u v ×ˢ (A \ B), Ioc w t ×ˢ A}, ?_, ?_, ?_⟩
      · simp only [Finset.coe_insert, Finset.coe_singleton, insert_subset_iff,
          singleton_subset_iff]
        exact ⟨ℱ.Ioc_prod_mem_elementarySets s _ hA, ℱ.Ioc_prod_mem_elementarySets u v
          ((ℱ.mono (le_max_left s s') _ hA).diff (ℱ.mono (le_max_right s s') _ hB)),
          ℱ.Ioc_prod_mem_elementarySets w t
            (ℱ.mono ((le_max_left s s').trans (le_max_left u v)) _ hA)⟩
      · have h₁ : Disjoint (Ioc s (min t u) ×ˢ A) (Ioc u v ×ˢ (A \ B)) :=
          disjoint_prod.mpr (Or.inl (Ioc_disjoint_Ioc_of_le (min_le_right t u)))
        have h₂ : Disjoint (Ioc s (min t u) ×ˢ A) (Ioc w t ×ˢ A) :=
          disjoint_prod.mpr (Or.inl (Ioc_disjoint_Ioc_of_le
            ((min_le_right t u).trans (le_max_left u v))))
        have h₃ : Disjoint (Ioc u v ×ˢ (A \ B)) (Ioc w t ×ˢ A) :=
          disjoint_prod.mpr (Or.inl (Ioc_disjoint_Ioc_of_le (le_max_right u v)))
        simp only [Finset.coe_insert, Finset.coe_singleton]
        refine pairwiseDisjoint_insert.mpr
          ⟨pairwiseDisjoint_insert.mpr ⟨pairwiseDisjoint_singleton _ _, ?_⟩, ?_⟩
        · rintro j hj -
          rw [mem_singleton_iff.mp hj]
          exact h₃
        · rintro j (rfl | rfl) -
          exacts [h₁, h₂]
      · ext ⟨r, ω⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, sUnion_insert, sUnion_singleton,
          Set.mem_sdiff, mem_union, mem_prod, mem_Ioc, u, v, w]
        grind

/-- Elementary predictable sets form a pi-system. -/
theorem isPiSystem_elementarySets : IsPiSystem ℱ.elementarySets :=
  ℱ.isSetSemiring_elementarySets.isPiSystem

/-- If a predictable measure has a null initial slice, every subset slice is null. -/
theorem measure_singleton_bot_prod_eq_zero
    (μ : @Measure (ι × Ω) ℱ.predictable)
    (hzero : μ ({⊥} ×ˢ (univ : Set Ω)) = 0) (A : Set Ω) :
    μ ({⊥} ×ˢ A) = 0 :=
  measure_mono_null (prod_mono_right (subset_univ A)) hzero

variable [(atTop : Filter ι).IsCountablyGenerated]

/-- A countable subfamily of the elementary predictable sets covers the whole space. -/
theorem isCountablySpanning_elementarySets : IsCountablySpanning ℱ.elementarySets := by
  obtain ⟨u, _, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  let v : ℕ → Set (ι × Ω)
    | 0 => {⊥} ×ˢ univ
    | n + 1 => Ioc ⊥ (u n) ×ˢ univ
  refine ⟨v, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact ℱ.singleton_bot_prod_mem_elementarySets MeasurableSet.univ
    | succ n => exact ℱ.Ioc_prod_mem_elementarySets ⊥ (u n) MeasurableSet.univ
  · rw [← union_iUnion_nat_succ]
    simp only [v]
    rw [iUnion_Ioc_prod_eq_Ioi_prod hu]
    ext p
    simp only [mem_union, mem_prod, mem_singleton_iff, mem_univ, and_true,
      mem_Ioi, bot_lt_iff_ne_bot, iff_true]
    exact Classical.em _

/-- Bounded elementary rectangles and the initial slices generate the predictable sigma-algebra. -/
theorem predictable_eq_generateFrom_elementarySets :
    ℱ.predictable = MeasurableSpace.generateFrom ℱ.elementarySets := by
  obtain ⟨u, _, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  apply le_antisymm
  · apply measurableSpace_le_predictable_of_measurableSet
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom (ℱ.singleton_bot_prod_mem_elementarySets hA)
    · intro s A hA
      rw [← iUnion_Ioc_prod_eq_Ioi_prod hu s A]
      exact MeasurableSet.iUnion fun n =>
        MeasurableSpace.measurableSet_generateFrom (ℱ.Ioc_prod_mem_elementarySets s (u n) hA)
  · exact MeasurableSpace.generateFrom_le fun _ hu =>
      ℱ.measurableSet_predictable_of_mem_elementarySets hu

end MeasureTheory.Filtration

-- Unlike floor sampling on half-open intervals, this samples strictly before every positive
-- time, including partition nodes. The cells are therefore predictable rectangles `(s, t]`.
private noncomputable def leftSample (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1)

private lemma leftSample_eq_natCast_div (n : ℕ) (t : ℝ≥0) :
    leftSample n t = ((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1) := rfl

private lemma leftSample_mem (n : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    t ∈ Ioc (leftSample n t) (leftSample n t + 1 / (n + 1)) := by
  have hn : (0 : ℝ≥0) < n + 1 := by positivity
  have hc : 1 ≤ ⌈t * (n + 1)⌉₊ := Nat.one_le_ceil_iff.mpr (mul_pos ht hn)
  have hh := (Nat.ceil_eq_iff (by omega : ⌈t * (n + 1)⌉₊ ≠ 0)).mp rfl
  constructor
  · exact (div_lt_iff₀ hn).mpr hh.1
  · rw [leftSample, ← add_div, le_div_iff₀ hn]
    have he : ((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) + 1 = ⌈t * (n + 1)⌉₊ := by
      exact_mod_cast Nat.sub_add_cancel hc
    rw [he]
    exact hh.2

private lemma leftSample_zero (n : ℕ) : leftSample n 0 = 0 := by simp [leftSample]

private lemma leftSample_le (n : ℕ) (t : ℝ≥0) : leftSample n t ≤ t := by
  by_cases ht : t = 0
  · simp [ht, leftSample_zero]
  · exact (leftSample_mem n (pos_iff_ne_zero.mpr ht)).1.le

private lemma leftSample_eq (n k : ℕ) {t : ℝ≥0}
    (ht : t ∈ Ioc ((k : ℝ≥0) / (n + 1)) ((k + 1 : ℕ) / (n + 1))) :
    leftSample n t = k / (n + 1) := by
  have hn : (0 : ℝ≥0) < n + 1 := by positivity
  have hc : ⌈t * (n + 1)⌉₊ = k + 1 := by
    apply (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr
    simpa using And.intro ((div_lt_iff₀ hn).mp ht.1) ((le_div_iff₀ hn).mp ht.2)
  simp [leftSample, hc]

private lemma tendsto_leftSample (t : ℝ≥0) : Tendsto (fun n => leftSample n t) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.mp
  have hi : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlo : Tendsto (fun n : ℕ => (t : ℝ) - 1 / (n + 1)) atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds.sub hi)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro n
    by_cases ht : t = 0
    · simp only [ht, leftSample_zero, NNReal.coe_zero, zero_sub, neg_nonpos]
      positivity
    · have h := (leftSample_mem n (pos_iff_ne_zero.mpr ht)).2
      exact sub_le_iff_le_add.mpr (by exact_mod_cast h)
  · intro n
    exact_mod_cast leftSample_le n t

variable {Ω E : Type*} {m : MeasurableSpace Ω} [TopologicalSpace E]
  [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]

private lemma measurable_leftSample {ℱ : Filtration ℝ≥0 m} {u : ℝ≥0 → Ω → E}
    (hu : StronglyAdapted ℱ u) (n : ℕ) :
    Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω => u (leftSample n p.1) p.2) := by
  intro A hA
  have he : (fun p : ℝ≥0 × Ω => u (leftSample n p.1) p.2) ⁻¹' A =
      ({0} ×ˢ (u 0 ⁻¹' A)) ∪ ⋃ k : ℕ,
        Ioc ((k : ℝ≥0) / (n + 1)) ((k + 1 : ℕ) / (n + 1)) ×ˢ
          (u (k / (n + 1)) ⁻¹' A) := by
    ext p
    simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, mem_iUnion]
    constructor
    · intro hp
      by_cases ht : p.1 = 0
      · exact Or.inl ⟨ht, by simpa [ht, leftSample_zero] using hp⟩
      · refine Or.inr ⟨⌈p.1 * (n + 1)⌉₊ - 1, ?_, ?_⟩
        · have h := leftSample_mem n (pos_iff_ne_zero.mpr ht)
          convert h using 1
          simp only [leftSample_eq_natCast_div, Nat.cast_add, Nat.cast_one, add_div, one_div]
        · simpa only [leftSample_eq_natCast_div] using hp
    · rintro (⟨ht, hp⟩ | ⟨k, ht, hp⟩)
      · simpa [ht, leftSample_zero] using hp
      · simpa only [leftSample_eq n k ht] using hp
  rw [he]
  exact (measurableSet_predictable_singleton_bot_prod ((hu 0).measurable hA)).union
    (.iUnion fun k => measurableSet_predictable_Ioc_prod _ _ ((hu _).measurable hA))

private lemma stronglyMeasurable_leftSample {ℱ : Filtration ℝ≥0 m} {u : ℝ≥0 → Ω → E}
    (hu : StronglyAdapted ℱ u) (n : ℕ) :
    StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω => u (leftSample n p.1) p.2) := by
  have hs : IsSeparable (⋃ k : ℕ, Set.range (u (k / (n + 1)))) :=
    .iUnion fun k => (hu (k / (n + 1))).isSeparable_range
  refine stronglyMeasurable_iff_measurable_separable.mpr ⟨measurable_leftSample hu n, hs.mono ?_⟩
  rintro _ ⟨p, rfl⟩
  refine Set.mem_iUnion.mpr ⟨⌈p.1 * (n + 1)⌉₊ - 1, ?_⟩
  dsimp only
  rw [leftSample_eq_natCast_div]
  exact Set.mem_range_self p.2

omit [MeasurableSpace E] [BorelSpace E] in
/-- An adapted process with left-continuous sample paths is predictable. -/
theorem MeasureTheory.StronglyAdapted.isStronglyPredictable_of_isLeftContinuous
    {ℱ : Filtration ℝ≥0 m} {u : ℝ≥0 → Ω → E} (hu : StronglyAdapted ℱ u)
    (hc : ∀ ω, IsLeftContinuous (fun s => u s ω)) :
    IsStronglyPredictable ℱ u := by
  borelize E
  apply stronglyMeasurable_of_tendsto atTop (stronglyMeasurable_leftSample hu)
  apply tendsto_pi_nhds.mpr
  intro p
  apply (continuousWithinAt_Iio_iff_Iic.mp (hc p.2 p.1)).tendsto.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_leftSample p.1, .of_forall fun n => ?_⟩
  exact leftSample_le n p.1

omit [MeasurableSpace E] [BorelSpace E] in
/-- An adapted process with continuous sample paths is predictable. -/
theorem MeasureTheory.StronglyAdapted.isStronglyPredictable_of_continuous
    {ℱ : Filtration ℝ≥0 m} {u : ℝ≥0 → Ω → E} (hu : StronglyAdapted ℱ u)
    (hc : ∀ ω, Continuous (fun t => u t ω)) : IsStronglyPredictable ℱ u :=
  hu.isStronglyPredictable_of_isLeftContinuous fun ω => (hc ω).isLeftContinuous

/-- A sample-space map measurable at every time is measurable on predictable
sigma-algebras when time is left unchanged. -/
theorem MeasureTheory.Filtration.measurable_prodMap_predictable {ι Ω Ω' : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} [Preorder ι] [OrderBot ι]
    (ℱ : Filtration ι m) (𝒢 : Filtration ι m') {f : Ω → Ω'}
    (hf : ∀ t, Measurable[ℱ t, 𝒢 t] f) :
    @Measurable (ι × Ω) (ι × Ω') ℱ.predictable 𝒢.predictable (Prod.map id f) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    rw [MeasurableSpace.map_def]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨f ⁻¹' A, hf ⊥ hA, rfl⟩)
  · intro t A hA
    rw [MeasurableSpace.map_def]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨t, f ⁻¹' A, hf t hA, rfl⟩)

/-- Predictable sets are measurable in the ambient time-product sigma-algebra. -/
theorem MeasureTheory.Filtration.predictable_le_prod {ι Ω : Type*} {m : MeasurableSpace Ω}
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderClosedTopology ι]
    [MeasurableSpace ι] [OpensMeasurableSpace ι] (ℱ : Filtration ι m) :
    ℱ.predictable ≤ inferInstanceAs (MeasurableSpace (ι × Ω)) :=
  measurableSpace_le_predictable_of_measurableSet
    (fun _ hA => (measurableSet_singleton _).prod (ℱ.le _ _ hA))
    (fun _ _ hA => measurableSet_Ioi.prod (ℱ.le _ _ hA))

/-- A strongly predictable process, as a function on `ι × Ω`, is strongly measurable for the
predictable σ-algebra. -/
theorem MeasureTheory.IsStronglyPredictable.stronglyMeasurable_uncurry {ι Ω E : Type*}
    {m : MeasurableSpace Ω} [Preorder ι] [OrderBot ι] [TopologicalSpace E] {ℱ : Filtration ι m}
    {H : ι → Ω → E} (hH : IsStronglyPredictable ℱ H) :
    StronglyMeasurable[ℱ.predictable] (Function.uncurry H) := by
  rwa [IsStronglyPredictable] at hH

/-- A process which, as a function on `ι × Ω`, is strongly measurable for the predictable σ-algebra
is strongly predictable. -/
theorem MeasureTheory.IsStronglyPredictable.of_stronglyMeasurable_uncurry {ι Ω E : Type*}
    {m : MeasurableSpace Ω} [Preorder ι] [OrderBot ι] [TopologicalSpace E] {ℱ : Filtration ι m}
    {H : ι → Ω → E} (hH : StronglyMeasurable[ℱ.predictable] (Function.uncurry H)) :
    IsStronglyPredictable ℱ H := by
  rwa [IsStronglyPredictable]

/-- Each time-section (path) `t ↦ H t ω` of a strongly predictable process is strongly measurable
in time. -/
theorem MeasureTheory.IsStronglyPredictable.stronglyMeasurable_path {ι Ω E : Type*}
    {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderClosedTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    [TopologicalSpace E] {ℱ : Filtration ι m} {H : ι → Ω → E}
    (hH : IsStronglyPredictable ℱ H) {ω : Ω} :
    StronglyMeasurable (fun t ↦ H t ω) :=
  (hH.mono ℱ.predictable_le_prod).of_uncurry_right

/-- Each time-section (path) of a strongly predictable process has measurable squared extended
norm `t ↦ ‖H t ω‖ₑ ^ 2`. -/
theorem MeasureTheory.IsStronglyPredictable.measurable_enorm_sq_path {ι Ω E : Type*}
    {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderClosedTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    [TopologicalSpace E] [ContinuousENorm E] {ℱ : Filtration ι m} {H : ι → Ω → E}
    (hH : IsStronglyPredictable ℱ H) {ω : Ω} :
    Measurable (fun t ↦ ‖H t ω‖ₑ ^ 2) :=
  hH.stronglyMeasurable_path.eNorm.pow_const 2

omit [MeasurableSpace E] [BorelSpace E] in
/-- An adapted process with almost-surely left-continuous paths has a predictable
indistinguishable version on the same raw filtration. No completeness or right continuity of
the filtration is required. The selected version need not be left-continuous on exceptional
paths. -/
theorem MeasureTheory.StronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
    [IsCompletelyMetrizableSpace E]
    {ℱ : Filtration ℝ≥0 m} {u : ℝ≥0 → Ω → E} {P : Measure Ω}
    (hu : StronglyAdapted ℱ u) (hc : ∀ᵐ ω ∂P, IsLeftContinuous (fun t => u t ω)) :
    ∃ v : ℝ≥0 → Ω → E, IsStronglyPredictable ℱ v ∧ v ≡ᵐ[P] u := by
  rcases isEmpty_or_nonempty E with hE | hE
  · refine ⟨u, ?_, .rfl⟩
    exact .of_subsingleton_cod
  borelize E
  let v t ω := limUnder atTop (fun n => u (leftSample n t) ω)
  refine ⟨v, ?_, ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder (stronglyMeasurable_leftSample hu)
  · filter_upwards [hc] with ω hω
    intro t
    exact ((continuousWithinAt_Iio_iff_Iic.mp (hω t)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_leftSample t, .of_forall fun n => leftSample_le n t⟩)).limUnder_eq

omit [MeasurableSpace E] [BorelSpace E] in
/-- An adapted process with almost-surely continuous paths has an almost-surely continuous
predictable indistinguishable version on the same raw filtration. -/
theorem MeasureTheory.StronglyAdapted.exists_isStronglyPredictable_indist_of_ae_continuous
    [IsCompletelyMetrizableSpace E]
    {ℱ : Filtration ℝ≥0 m} {u : ℝ≥0 → Ω → E} {P : Measure Ω}
    (hu : StronglyAdapted ℱ u) (hc : ∀ᵐ ω ∂P, Continuous (fun t => u t ω)) :
    ∃ v : ℝ≥0 → Ω → E, IsStronglyPredictable ℱ v ∧
      (∀ᵐ ω ∂P, Continuous (fun t => v t ω)) ∧ v ≡ᵐ[P] u := by
  obtain ⟨v, hv, heq⟩ := hu.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
    (hc.mono fun _ h ↦ h.isLeftContinuous)
  refine ⟨v, hv, ?_, heq⟩
  filter_upwards [hc, heq] with ω hω heqω
  exact hω.congr (fun t ↦ (heqω t).symm)

/-- Calendar time is measurable for the predictable sigma-algebra. -/
theorem MeasureTheory.Filtration.measurable_fst_predictable {ι Ω : Type*} {m : MeasurableSpace Ω}
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
    (ℱ : Filtration ι m) : Measurable[ℱ.predictable] (Prod.fst : ι × Ω → ι) := by
  apply measurable_of_Ioi
  intro t
  simpa only [Set.prod_univ] using
    measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := t) MeasurableSet.univ

/-- A predictably measurable function, extended by zero outside a measurable set of times,
defines a strongly predictable process. In particular, the time predicate can impose a
deterministic maturity cutoff without any continuity assumption at maturity. -/
theorem Measurable.isStronglyPredictable_ite_zero {ι Ω E : Type*}
    {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [Zero E]
    {ℱ : Filtration ι m} {f : ι × Ω → E} (hf : Measurable[ℱ.predictable] f)
    {P : ι → Prop} [DecidablePred P] (hP : MeasurableSet {t | P t}) :
    IsStronglyPredictable ℱ (fun t ω => if P t then f (t, ω) else 0) :=
  (hf.ite (hP.preimage ℱ.measurable_fst_predictable) measurable_const).stronglyMeasurable
