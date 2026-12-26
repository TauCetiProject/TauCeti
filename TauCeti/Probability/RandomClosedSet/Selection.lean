/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Fell.Basic
public import TauCeti.Probability.RandomClosedSet.SelectionExpectation
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Probability.RandomClosedSet.Operations
import TauCeti.Topology.Order.IsLUB

/-!
# Measurable selections of random closed sets and the selection expectation

A *random closed set* is a map `X : Ω → Closeds E` that is measurable for the Fell σ-algebra
`TauCeti.fellMeasurableSpace`, used here as a local instance. In a locally compact Polish space,
the Kuratowski–Ryll-Nardzewski theorem gives a measurable map `ξ` with `ξ ω ∈ X ω` whenever
`X ω` is nonempty, and countably many such maps can be chosen so that their values are dense in
every nonempty `X ω` (a *Castaing representation*). Consequently `ω ↦ sup_{x ∈ X ω} ‖x‖` is
measurable in a locally compact, second-countable normed group, and in a finite-dimensional real
inner product space, choosing among the first `n + 1` members of a Castaing representation one
with the largest inner product with a direction `u` gives measurable selections whose inner
products with `u` increase to the support function `h_{X ω}(u)`.

For a measure `P` on `Ω`, no finiteness of `P` being needed, this gives the two basic facts about
the selection expectation `E X`:

* the **fundamental selection theorem**: an almost surely nonempty, integrably bounded random
  closed set has a measurable integrable selection;
* in a finite-dimensional real inner product space, for such a random closed set, `E X` is
  nonempty and compact, the support function `h_X(u)` is integrable, and
  `h_{E X}(u) = E h_X(u)` for every direction `u`. One inequality is
  `MeasureTheory.Measure.realSupportFunction_selectionExpectation_le`; the other follows by
  monotone convergence from the maximising selections above.

## Main results

* `TauCeti.measurableSet_setOf_nonempty`: the event that a random closed set in a σ-compact space
  is nonempty is measurable.
* `TauCeti.exists_measurable_forall_mem_of_nonempty`: a random closed set has a measurable
  selection on the event where it is nonempty.
* `TauCeti.exists_measurable_closure_range_eq`: Castaing representation of a random closed set.
* `TauCeti.measurable_biSup_enorm`: measurability of `ω ↦ sup_{x ∈ X ω} ‖x‖`.
* `TauCeti.exists_measurable_tendsto_realSupportFunction`: measurable selections maximising
  `⟪·, u⟫` in the limit.
* `MeasureTheory.Measure.exists_measurable_mem_integrableSelections`: the fundamental selection
  theorem.
* `MeasureTheory.Measure.integrable_realSupportFunction`: integrability of `h_X(u)`.
* `MeasureTheory.Measure.integral_realSupportFunction_le_realSupportFunction_selectionExpectation`:
  `E h_X(u) ≤ h_{E X}(u)`.
* `MeasureTheory.Measure.selectionExpectation_spec`: `E X` is nonempty and compact and
  `h_{E X}(u) = E h_X(u)`.

## References

* I. Molchanov, *Theory of Random Sets*, 2nd ed., Springer, Probability Theory and Stochastic
  Modelling 87, 2017: Theorem 1.4.1, p. 77 (the fundamental selection theorem), the Castaing
  representation in §1.4, Definition 2.1.21, p. 238, and Theorem 2.1.35, p. 247.
-/

public section

noncomputable section

open Set Filter Metric Topology TopologicalSpace
open scoped ENNReal RealInnerProductSpace

attribute [local instance] TauCeti.fellMeasurableSpace

namespace TauCeti

section TopologicalSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] {X : Ω → Closeds E}

/-- The event that a random closed set in a σ-compact space is nonempty is measurable. -/
theorem measurableSet_setOf_nonempty [SigmaCompactSpace E] (hX : Measurable X) :
    MeasurableSet {ω | (X ω : Set E).Nonempty} := by
  -- `X ω` is nonempty exactly when it hits one of the compact sets `compactCovering E n`
  have : {ω | (X ω : Set E).Nonempty} =
      ⋃ n, {ω | ((X ω : Set E) ∩ compactCovering E n).Nonempty} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, ← nonempty_iUnion, ← inter_iUnion,
      iUnion_compactCovering, inter_univ]
  rw [this]
  exact .iUnion fun n ↦
    measurableSet_setOf_inter_nonempty_of_isCompact hX (isCompact_compactCovering E n)

variable [PolishSpace E] [LocallyCompactSpace E]

/-- **Measurable selections of random closed sets.** A random closed set `X` in a locally compact
Polish space has a measurable selection on the event where it is nonempty: a measurable `ξ` with
`ξ ω ∈ X ω` whenever `X ω` is nonempty. -/
theorem exists_measurable_forall_mem_of_nonempty [MeasurableSpace E] [BorelSpace E]
    [Nonempty E] (hX : Measurable X) :
    ∃ ξ : Ω → E, Measurable ξ ∧ ∀ ω, (X ω : Set E).Nonempty → ξ ω ∈ X ω := by
  classical
  -- replace the empty values by the whole space and apply Kuratowski–Ryll-Nardzewski
  set M : Ω → Set E := fun ω ↦ if (X ω : Set E).Nonempty then X ω else univ
  have hM (U : Set E) (hU : IsOpen U) : MeasurableSet {ω | (M ω ∩ U).Nonempty} := by
    have : {ω | (M ω ∩ U).Nonempty} = {ω | ((X ω : Set E) ∩ U).Nonempty} ∪
        ({ω | (X ω : Set E).Nonempty}ᶜ ∩ {_ω | U.Nonempty}) := by
      ext ω
      by_cases h : (X ω : Set E).Nonempty
      · simp [M, h]
      · simp [M, not_nonempty_iff_eq_empty.1 h]
    rw [this]
    exact (hX (measurableSet_fell_setOf_inter_nonempty hU)).union
      ((measurableSet_setOf_nonempty hX).compl.inter (.const _))
  have hclosed (ω : Ω) : IsClosed (M ω) := by
    by_cases h : (X ω : Set E).Nonempty
    · simpa only [M, h, ↓reduceIte] using (X ω).isClosed
    · simpa only [M, h, ↓reduceIte] using isClosed_univ
  have hne (ω : Ω) : (M ω).Nonempty := by
    by_cases h : (X ω : Set E).Nonempty
    · simp only [M, h, ↓reduceIte]
    · simpa only [M, h, ↓reduceIte] using univ_nonempty
  obtain ⟨ξ, hξ, hξM⟩ := exists_measurable_forall_mem hclosed hne hM
  exact ⟨ξ, hξ, fun ω h ↦ by simpa only [M, h, ↓reduceIte, SetLike.mem_coe] using hξM ω⟩

/-- **Castaing representation.** A random closed set `X` in a nonempty locally compact Polish
space has a sequence of measurable maps `ξ n` whose values at `ω` are dense in `X ω` whenever
`X ω` is nonempty. -/
theorem exists_measurable_closure_range_eq [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    (hX : Measurable X) :
    ∃ ξ : ℕ → Ω → E, (∀ n, Measurable (ξ n)) ∧
      ∀ ω, (X ω : Set E).Nonempty → closure (range fun n ↦ ξ n ω) = X ω := by
  classical
  obtain ⟨ξ₀, hξ₀, hξ₀X⟩ := exists_measurable_forall_mem_of_nonempty hX
  obtain ⟨x₀⟩ := ‹Nonempty E›
  obtain ⟨V, hV⟩ := (countable_countableBasis E).exists_eq_range <| by
    obtain ⟨V, hV, -⟩ := (isBasis_countableBasis E).mem_nhds_iff.1 (Filter.univ_mem (f := 𝓝 x₀))
    exact ⟨V, hV⟩
  -- a selection of `X ∩ closure (V n)` where this set is nonempty, and of `X` elsewhere
  set Y : ℕ → Ω → Closeds E := fun n ω ↦ X ω ⊓ ⟨closure (V n), isClosed_closure⟩
  have hY (n : ℕ) : Measurable (Y n) := measurable_fell_inf.comp (hX.prodMk measurable_const)
  choose η hη hηY using fun n ↦ exists_measurable_forall_mem_of_nonempty (hY n)
  refine ⟨fun n ω ↦ if (Y n ω : Set E).Nonempty then η n ω else ξ₀ ω,
    fun n ↦ (hη n).ite (measurableSet_setOf_nonempty (hY n)) hξ₀, fun ω hω ↦ ?_⟩
  -- the closed set `Y n ω` is `X ω ∩ closure (V n)` (`Closeds.coe_inf`)
  have hYX (n : ℕ) (h : (Y n ω : Set E).Nonempty) : η n ω ∈ (X ω : Set E) ∩ closure (V n) :=
    hηY n ω h
  refine (closure_minimal (range_subset_iff.2 fun n ↦ ?_) (X ω).isClosed).antisymm fun x hx ↦ ?_
  · dsimp only
    split_ifs with h
    exacts [(hYX n h).1, hξ₀X ω hω]
  -- a basic open set `V n ∋ x` with `closure (V n) ⊆ t` gives a value in `t`
  refine mem_closure_iff_nhds.2 fun t ht ↦ ?_
  obtain ⟨_, ⟨n, rfl⟩, hxV, hVt⟩ := hV ▸ (isBasis_countableBasis E).exists_closure_subset ht
  have h : (Y n ω : Set E).Nonempty := ⟨x, hx, subset_closure hxV⟩
  exact ⟨_, hVt (hYX n h).2, n, by simp only [h, ↓reduceIte]⟩

end TopologicalSpace

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The supremum of the norms over a random closed set in a locally compact, second-countable
normed group is a measurable function; it is `0` where the set is empty. -/
theorem measurable_biSup_enorm {E : Type*} [NormedAddCommGroup E] [LocallyCompactSpace E]
    [SecondCountableTopology E] {X : Ω → Closeds E} (hX : Measurable X) :
    Measurable fun ω ↦ ⨆ x ∈ (X ω : Set E), ‖x‖ₑ := by
  classical
  borelize E
  have : CompleteSpace E := IsLeftUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace E
  obtain ⟨ξ, hξ, hξX⟩ := exists_measurable_closure_range_eq hX
  -- on the event where `X` is nonempty, the supremum is that over the dense values `ξ n ω`
  have : (fun ω ↦ ⨆ x ∈ (X ω : Set E), ‖x‖ₑ) =
      fun ω ↦ if (X ω : Set E).Nonempty then ⨆ n, ‖ξ n ω‖ₑ else 0 := by
    funext ω
    split_ifs with h
    · rw [← sSup_image, ← hξX ω h, ← sSup_range, range_comp' (‖·‖ₑ)]
      exact csSup_eq_of_subset_of_subset_closure (image_mono subset_closure)
        (image_closure_subset_closure_image continuous_eNorm)
    · simp [not_nonempty_iff_eq_empty.1 h]
  rw [this]
  exact (Measurable.iSup fun n ↦ (hξ n).eNorm).ite (measurableSet_setOf_nonempty hX)
    measurable_const

/-- **Maximising selections.** For a random closed set `X` in a finite-dimensional real inner
product space and a direction `u`, there are measurable maps `η n`, selections of `X` where `X`
is nonempty, such that `⟪η n ω, u⟫` increases in `n` and tends to the support function
`h_{X ω}(u)` whenever `X ω` is nonempty and `⟪·, u⟫` is bounded above on it. -/
theorem exists_measurable_tendsto_realSupportFunction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : Ω → Closeds E} (hX : Measurable X) (u : E) :
    ∃ η : ℕ → Ω → E, (∀ n, Measurable (η n)) ∧
      (∀ n ω, (X ω : Set E).Nonempty → η n ω ∈ X ω) ∧ (∀ ω, Monotone fun n ↦ ⟪η n ω, u⟫) ∧
      ∀ ω, (X ω : Set E).Nonempty → BddAbove ((fun x ↦ ⟪x, u⟫) '' X ω) →
        Tendsto (fun n ↦ ⟪η n ω, u⟫) atTop (𝓝 ((X ω : Set E).realSupportFunction u)) := by
  classical
  obtain ⟨ξ, hξm, hξX⟩ := exists_measurable_closure_range_eq hX
  have hmem (ω : Ω) (h : (X ω : Set E).Nonempty) (n : ℕ) : ξ n ω ∈ (X ω : Set E) :=
    hξX ω h ▸ subset_closure (mem_range_self n)
  -- `N n ω ≤ n` is the first index of a largest of the values `⟪ξ k ω, u⟫` with `k ≤ n`
  have hex (n : ℕ) (ω : Ω) : ∃ k, k ≤ n ∧ ∀ j ≤ n, ⟪ξ j ω, u⟫ ≤ ⟪ξ k ω, u⟫ := by
    obtain ⟨k, hk, hmax⟩ := (Finset.range (n + 1)).exists_max_image (fun j ↦ ⟪ξ j ω, u⟫)
      ⟨0, Finset.mem_range.2 n.succ_pos⟩
    exact ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk),
      fun j hj ↦ hmax j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩
  set N : ℕ → Ω → ℕ := fun n ω ↦ Nat.find (hex n ω)
  have hN (n : ℕ) (ω : Ω) : N n ω ≤ n ∧ ∀ j ≤ n, ⟪ξ j ω, u⟫ ≤ ⟪ξ (N n ω) ω, u⟫ :=
    Nat.find_spec (hex n ω)
  have hNm (n : ℕ) : Measurable (N n) := measurable_find (hex n) fun k ↦ by
    simp only [ofPred_and, ofPred_forall]
    exact (MeasurableSet.const _).inter (.iInter fun j ↦ .iInter fun _ ↦
      measurableSet_le (by fun_prop) (by fun_prop))
  have hmono (ω : Ω) : Monotone fun n ↦ ⟪ξ (N n ω) ω, u⟫ :=
    monotone_nat_of_le_succ fun n ↦ (hN (n + 1) ω).2 _ ((hN n ω).1.trans n.le_succ)
  refine ⟨fun n ω ↦ ξ (N n ω) ω, fun n ↦ (measurable_from_prod_countable_left
    (f := fun p : Ω × ℕ ↦ ξ p.2 p.1) hξm).comp (measurable_id.prodMk (hNm n)),
    fun n ω h ↦ hmem ω h _, hmono, fun ω hω hB ↦ ?_⟩
  -- the values increase to their supremum, which is the support function of `X ω`
  refine tendsto_atTop_isLUB (hmono ω)
    ⟨forall_mem_range.2 fun n ↦ le_realSupportFunction (hmem ω hω _) hB, fun b hb ↦ ?_⟩
  rw [← hξX ω hω, realSupportFunction_closure, realSupportFunction_le_iff (range_nonempty _)
    (hB.mono (image_mono (range_subset_iff.2 (hmem ω hω))))]
  rintro _ ⟨k, rfl⟩
  exact ((hN k ω).2 k le_rfl).trans (hb (mem_range_self k))

end TauCeti

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The fundamental selection theorem.** An almost surely nonempty, integrably bounded random
closed set in a locally compact, second-countable normed group has a measurable integrable
selection. -/
theorem exists_measurable_mem_integrableSelections {E : Type*} [NormedAddCommGroup E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X : Ω → Closeds E} (hX : Measurable X) (hne : ∀ᵐ ω ∂P, (X ω : Set E).Nonempty)
    (hb : P.IsIntegrablyBounded fun ω ↦ (X ω : Set E)) :
    ∃ ξ : Ω → E, Measurable ξ ∧ ξ ∈ P.integrableSelections fun ω ↦ (X ω : Set E) := by
  have : CompleteSpace E := IsLeftUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace E
  obtain ⟨ξ, hξ, hξX⟩ := TauCeti.exists_measurable_forall_mem_of_nonempty hX
  exact ⟨ξ, hξ, hb.mem_integrableSelections_iff.2 ⟨hξ.aestronglyMeasurable, hne.mono hξX⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Ω → Closeds E}

/-- The support function of an integrably bounded random closed set in a finite-dimensional real
inner product space is integrable in every direction. -/
theorem integrable_realSupportFunction (hX : Measurable X)
    (hb : P.IsIntegrablyBounded fun ω ↦ (X ω : Set E)) (u : E) :
    Integrable (fun ω ↦ (X ω : Set E).realSupportFunction u) P := by
  classical
  borelize E
  have hbd := hb.ae_subset_closedBall (TauCeti.measurable_biSup_enorm hX).aemeasurable
  -- `h_{X ω}(u)` is almost surely the limit of the measurable maps `1_{X ω ≠ ∅} ⟪η n ω, u⟫`
  obtain ⟨η, hηm, -, -, hlim⟩ := TauCeti.exists_measurable_tendsto_realSupportFunction hX u
  have hm : AEStronglyMeasurable (fun ω ↦ (X ω : Set E).realSupportFunction u) P := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n ↦ {ω | (X ω : Set E).Nonempty}.indicator fun ω ↦ ⟪η n ω, u⟫)
      (fun n ↦ (Measurable.indicator (by fun_prop)
        (TauCeti.measurableSet_setOf_nonempty hX)).aestronglyMeasurable) (hbd.mono fun ω hω ↦ ?_)
    by_cases h : (X ω : Set E).Nonempty
    · simpa only [indicator_of_mem (s := {ω | (X ω : Set E).Nonempty}) h] using
        hlim ω h ((isBounded_closedBall.subset hω.2).image_inner u).bddAbove
    · simpa only [indicator_of_notMem (s := {ω | (X ω : Set E).Nonempty}) h,
        not_nonempty_iff_eq_empty.1 h, realSupportFunction_empty] using tendsto_const_nhds
  refine ((integrable_toReal_of_lintegral_ne_top (TauCeti.measurable_biSup_enorm hX).aemeasurable
    (isIntegrablyBounded_iff.1 hb).ne).mul_const ‖u‖).mono' hm ?_
  filter_upwards [hbd] with ω hω
  simpa only [realSupportFunction_zero_right, sub_zero, Real.norm_eq_abs] using
    abs_realSupportFunction_sub_le_of_subset_closedBall hω.2 ENNReal.toReal_nonneg u 0

/-- For an almost surely nonempty, integrably bounded random closed set in a finite-dimensional
real inner product space, the mean support function in each direction is at most the support
function of the selection expectation. -/
theorem integral_realSupportFunction_le_realSupportFunction_selectionExpectation
    (hX : Measurable X) (hne : ∀ᵐ ω ∂P, (X ω : Set E).Nonempty)
    (hb : P.IsIntegrablyBounded fun ω ↦ (X ω : Set E)) (u : E) :
    ∫ ω, (X ω : Set E).realSupportFunction u ∂P ≤
      (P.selectionExpectation fun ω ↦ (X ω : Set E)).realSupportFunction u := by
  borelize E
  obtain ⟨η, hηm, hηX, hmono, hlim⟩ :=
    TauCeti.exists_measurable_tendsto_realSupportFunction hX u
  have hη (n : ℕ) : η n ∈ P.integrableSelections fun ω ↦ (X ω : Set E) :=
    hb.mem_integrableSelections_iff.2 ⟨(hηm n).aestronglyMeasurable, hne.mono (hηX n)⟩
  have hηi (n : ℕ) : Integrable (η n) P := (mem_integrableSelections_iff.1 (hη n)).1
  -- monotone convergence for the means of `⟪η n, u⟫`, each bounded by `h_{E X}(u)`
  have hlim' : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⟪η n ω, u⟫) atTop
      (𝓝 ((X ω : Set E).realSupportFunction u)) := by
    filter_upwards [hne, hb.ae_subset_closedBall (TauCeti.measurable_biSup_enorm hX).aemeasurable]
      with ω hω hbd
    exact hlim ω hω ((isBounded_closedBall.subset hbd.2).image_inner u).bddAbove
  refine le_of_tendsto_of_tendsto' (integral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hηi n).inner_const u) (integrable_realSupportFunction hX hb u)
    (ae_of_all _ hmono) hlim') tendsto_const_nhds fun n ↦ ?_
  rw [integral_congr_ae (ae_of_all _ fun ω ↦ real_inner_comm u (η n ω)), integral_inner (hηi n),
    real_inner_comm]
  exact le_realSupportFunction (integral_mem_selectionExpectation (hη n))
    ((isBounded_selectionExpectation hb).image_inner u).bddAbove

/-- **The support function of the selection expectation.** For an almost surely nonempty,
integrably bounded random closed set `X` in a finite-dimensional real inner product space, the
selection expectation is nonempty and compact, and in every direction `u` the support function
`h_X(u)` is integrable with mean `h_{E X}(u)`. -/
theorem selectionExpectation_spec (hX : Measurable X) (hne : ∀ᵐ ω ∂P, (X ω : Set E).Nonempty)
    (hb : P.IsIntegrablyBounded fun ω ↦ (X ω : Set E)) :
    (P.selectionExpectation fun ω ↦ (X ω : Set E)).Nonempty ∧
      IsCompact (P.selectionExpectation fun ω ↦ (X ω : Set E)) ∧
      ∀ u : E, Integrable (fun ω ↦ (X ω : Set E).realSupportFunction u) P ∧
        (P.selectionExpectation fun ω ↦ (X ω : Set E)).realSupportFunction u =
          ∫ ω, (X ω : Set E).realSupportFunction u ∂P := by
  borelize E
  obtain ⟨ξ, -, hξ⟩ := exists_measurable_mem_integrableSelections hX hne hb
  have hEne := (selectionExpectation_nonempty_iff (P := P)).2 ⟨ξ, hξ⟩
  refine ⟨hEne, isCompact_selectionExpectation hb, fun u ↦
    ⟨integrable_realSupportFunction hX hb u, le_antisymm
      (realSupportFunction_selectionExpectation_le hEne ?_ (integrable_realSupportFunction hX hb u))
      (integral_realSupportFunction_le_realSupportFunction_selectionExpectation hX hne hb u)⟩⟩
  filter_upwards [hb.ae_subset_closedBall (TauCeti.measurable_biSup_enorm hX).aemeasurable]
    with ω hω
  exact ((isBounded_closedBall.subset hω.2).image_inner u).bddAbove

end MeasureTheory.Measure
