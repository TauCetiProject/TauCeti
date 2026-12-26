/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic

/-!
# Elementary predictable sets and their indicators

An *elementary predictable set* `S : ElementaryPredictableSet 𝓕`, for a filtration `𝓕` on a time
index `ι` with a least element `⊥`, is the data of a finite disjoint union
`{⊥} × B₀ ∪ ⋃_{(s, t) ∈ I} (s, t] × B_{(s, t)}` with `B₀` known at time `⊥` and `B_{(s, t)}` known
at time `s`. Like a simple process, it is a *presentation* of a subset of `ι × Ω`: different
elementary predictable sets can describe the same set.

The indicator `1_S e` of an elementary predictable set times a vector `e` is a simple process
`S.indicator e`. If `X s` is integrable for every `s ≤ t`, its elementary integral against `X` at
time `t` has expectation `∑_{(s, t') ∈ I} ∫_{B_{(s, t')}} B e (X (min t' t) - X (min s t))`. In
terms of trading, the position `e` is taken on an event known at the start of each interval, and
held until its end.

## Main definitions

* `TauCeti.ElementaryPredictableSet 𝓕`: elementary predictable sets, with a coercion to
  `Set (ι × Ω)`.
* `TauCeti.ElementaryPredictableSet.singletonBotProd`, `TauCeti.ElementaryPredictableSet.IocProd`:
  the elementary predictable sets `{⊥} × A` and `(s, t] × A`.
* `TauCeti.ElementaryPredictableSet.indicator S e`: the simple process `1_S e`.

## Main statements

* `TauCeti.ElementaryPredictableSet.measurableSet_predictable`: elementary predictable sets are
  predictable.
* `TauCeti.ElementaryPredictableSet.coe_indicator`: the process of `S.indicator e` is the indicator
  of the set `S` times `e`.
* `TauCeti.ElementaryPredictableSet.integral_indicator_apply`,
  `TauCeti.ElementaryPredictableSet.integral_integral_indicator`: the elementary integral of
  `S.indicator e` and its expectation, computed for a rectangle `(s, t] × A` in
  `TauCeti.ElementaryPredictableSet.integral_integral_indicator_IocProd`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.

## Provenance

The definitions of `ElementaryPredictableSet`, `toSet`, `singletonBotProd`, `IocProd` and
`indicator` follow brownian-motion (https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0), file
`BrownianMotion/StochasticIntegral/SimpleProcess.lean`, by Rémy Degenne and Thomas Zhu. Here the
sets attached to pairs of times outside the finite index are required to be empty, so that an
elementary predictable set carries no unused data. The statements and proofs about them were
written for this file from the mathematics.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

section Defs

variable {ι Ω : Type*} [Preorder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}

/-- An **elementary predictable set**: a finite disjoint union of a set `{⊥} × B₀` with `B₀` known
at time `⊥`, and of rectangles `(s, t] × B` with `s ≤ t` and `B` known at time `s`. This is a
presentation of a subset of `ι × Ω`: different elementary predictable sets can describe the same
set. -/
@[ext]
structure ElementaryPredictableSet (𝓕 : Filtration ι mΩ) where
  /-- The set over `⊥`. -/
  setBot : Set Ω
  /-- The finite set of pairs `(s, t)` indexing the rectangles `(s, t] × B`. -/
  I : Finset (ι × ι)
  /-- The set `B` of the rectangle `(s, t] × B`. -/
  set : ι × ι → Set Ω
  /-- Every interval `(s, t]` of the index has `s ≤ t`. -/
  le_of_mem_I : ∀ p ∈ I, p.1 ≤ p.2
  /-- There is no rectangle outside the index. -/
  set_eq_empty : ∀ p ∉ I, set p = ∅
  /-- The set over `⊥` is known at time `⊥`. -/
  measurableSet_setBot : MeasurableSet[𝓕 ⊥] setBot
  /-- The set over `(s, t]` is known at time `s`. -/
  measurableSet_set : ∀ p, MeasurableSet[𝓕 p.1] (set p)
  /-- The rectangles are pairwise disjoint. -/
  pairwiseDisjoint : (I : Set (ι × ι)).PairwiseDisjoint fun p ↦ Ioc p.1 p.2 ×ˢ set p

namespace ElementaryPredictableSet

variable {𝓕 : Filtration ι mΩ}

/-- The subset of `ι × Ω` described by an elementary predictable set. -/
@[coe] def toSet (S : ElementaryPredictableSet 𝓕) : Set (ι × Ω) :=
  {⊥} ×ˢ S.setBot ∪ ⋃ p ∈ S.I, Ioc p.1 p.2 ×ˢ S.set p

instance instCoeOut : CoeOut (ElementaryPredictableSet 𝓕) (Set (ι × Ω)) where
  coe := toSet

/-- The set described by an elementary predictable set, as a union of rectangles. -/
theorem coe_def (S : ElementaryPredictableSet 𝓕) :
    (S : Set (ι × Ω)) = {⊥} ×ˢ S.setBot ∪ ⋃ p ∈ S.I, Ioc p.1 p.2 ×ˢ S.set p := (rfl)

/-- Membership in the set described by an elementary predictable set. -/
theorem mem_coe_iff {S : ElementaryPredictableSet 𝓕} {t : ι} {ω : Ω} :
    (t, ω) ∈ (S : Set (ι × Ω)) ↔
      (t = ⊥ ∧ ω ∈ S.setBot) ∨ ∃ p ∈ S.I, t ∈ Ioc p.1 p.2 ∧ ω ∈ S.set p := by
  simp only [coe_def, mem_union, mem_iUnion₂, mem_prod, mem_singleton_iff, exists_prop]

/-- The section at `⊥` of an elementary predictable set is its set over `⊥`. -/
@[simp]
theorem bot_mem_coe_iff {S : ElementaryPredictableSet 𝓕} {ω : Ω} :
    (⊥, ω) ∈ (S : Set (ι × Ω)) ↔ ω ∈ S.setBot := by
  simp [mem_coe_iff, not_lt_bot]

/-! ### Examples -/

instance instEmptyCollection : EmptyCollection (ElementaryPredictableSet 𝓕) where
  emptyCollection :=
    { setBot := ∅
      I := ∅
      set := fun _ ↦ ∅
      le_of_mem_I := by simp
      set_eq_empty := by simp
      measurableSet_setBot := @MeasurableSet.empty _ (𝓕 ⊥)
      measurableSet_set := fun p ↦ @MeasurableSet.empty _ (𝓕 p.1)
      pairwiseDisjoint := by simp }

@[simp] theorem setBot_empty : (∅ : ElementaryPredictableSet 𝓕).setBot = ∅ := (rfl)

@[simp] theorem I_empty : (∅ : ElementaryPredictableSet 𝓕).I = ∅ := (rfl)

@[simp] theorem set_empty (p : ι × ι) : (∅ : ElementaryPredictableSet 𝓕).set p = ∅ := (rfl)

@[simp]
theorem coe_empty : ((∅ : ElementaryPredictableSet 𝓕) : Set (ι × Ω)) = ∅ := by
  simp [coe_def]

/-- The set `{⊥} × A`, for `A` known at time `⊥`, as an elementary predictable set. -/
def singletonBotProd {A : Set Ω} (hA : MeasurableSet[𝓕 ⊥] A) : ElementaryPredictableSet 𝓕 :=
  { (∅ : ElementaryPredictableSet 𝓕) with
    setBot := A
    measurableSet_setBot := hA }

section SingletonBotProd

variable {A : Set Ω} (hA : MeasurableSet[𝓕 ⊥] A)

@[simp] theorem setBot_singletonBotProd : (singletonBotProd hA).setBot = A := (rfl)

@[simp] theorem I_singletonBotProd : (singletonBotProd hA).I = ∅ := (rfl)

@[simp] theorem set_singletonBotProd (p : ι × ι) : (singletonBotProd hA).set p = ∅ := (rfl)

@[simp]
theorem coe_singletonBotProd : (singletonBotProd hA : Set (ι × Ω)) = {⊥} ×ˢ A := by
  simp [coe_def]

end SingletonBotProd

section IocProd

variable {s t : ι} {A : Set Ω}

open scoped Classical in
/-- The rectangle `(s, t] × A`, for `A` known at time `s`, as an elementary predictable set. It is
empty unless `s < t`. -/
def IocProd (s t : ι) (hA : MeasurableSet[𝓕 s] A) : ElementaryPredictableSet 𝓕 where
  setBot := ∅
  I := if s ≤ t then {(s, t)} else ∅
  set p := if s ≤ t ∧ p = (s, t) then A else ∅
  le_of_mem_I p hp := by
    split_ifs at hp with h
    · rwa [Finset.mem_singleton.1 hp]
    · simp at hp
  set_eq_empty p hp := by
    refine ite_eq_right ?_
    rintro ⟨h, rfl⟩
    simp [h] at hp
  measurableSet_setBot := @MeasurableSet.empty _ (𝓕 ⊥)
  measurableSet_set p := by
    split_ifs with h
    · rwa [h.2]
    · exact @MeasurableSet.empty _ (𝓕 p.1)
  pairwiseDisjoint := by split_ifs <;> simp

variable (hA : MeasurableSet[𝓕 s] A)

@[simp] theorem setBot_IocProd : (IocProd s t hA).setBot = ∅ := (rfl)

theorem I_IocProd [Decidable (s ≤ t)] :
    (IocProd s t hA).I = if s ≤ t then {(s, t)} else ∅ := by
  simp only [IocProd]
  congr

theorem set_IocProd (p : ι × ι) [Decidable (s ≤ t ∧ p = (s, t))] :
    (IocProd s t hA).set p = if s ≤ t ∧ p = (s, t) then A else ∅ := by
  simp only [IocProd]
  congr

@[simp]
theorem coe_IocProd : (IocProd s t hA : Set (ι × Ω)) = Ioc s t ×ˢ A := by
  classical
  by_cases h : s ≤ t
  · simp [coe_def, I_IocProd, set_IocProd, h]
  · simp [coe_def, I_IocProd, h, Ioc_eq_empty fun h' ↦ h h'.le]

end IocProd

/-! ### Indicators as simple processes -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A rectangle of `S` with a nonzero indicator belongs to the index of `S`. -/
private theorem mem_I_of_indicator_ne_zero (S : ElementaryPredictableSet 𝓕) (e : E) (p : ι × ι)
    (hp : ((S.set p).indicator fun _ ↦ e) ≠ 0) : p ∈ S.I := by
  by_contra h
  exact hp (by rw [S.set_eq_empty p h, indicator_empty, Pi.zero_def])

/-- The indicator `1_S e` of an elementary predictable set times a vector, as a simple process:
its value at `⊥` is `1_{S.setBot} e` and its height on `(s, t]` is `1_{S.set (s, t)} e`. -/
def indicator (S : ElementaryPredictableSet 𝓕) (e : E) : SimpleProcess E 𝓕 where
  valueBot := S.setBot.indicator fun _ ↦ e
  value := Finsupp.onFinset S.I (fun p ↦ (S.set p).indicator fun _ ↦ e)
    (S.mem_I_of_indicator_ne_zero e)
  le_of_mem_support_value p hp := S.le_of_mem_I p (Finsupp.support_onFinset_subset hp)
  stronglyMeasurable_valueBot := stronglyMeasurable_const.indicator S.measurableSet_setBot
  stronglyMeasurable_value' p _ := stronglyMeasurable_const.indicator (S.measurableSet_set p)
  bounded_valueBot := ⟨‖e‖, fun _ ↦ norm_indicator_le_norm_self _ _⟩
  bounded_value := ⟨‖e‖, fun _ _ _ ↦ by
    rw [Finsupp.onFinset_apply]
    exact norm_indicator_le_norm_self _ _⟩

@[simp]
theorem valueBot_indicator (S : ElementaryPredictableSet 𝓕) (e : E) :
    (S.indicator e).valueBot = S.setBot.indicator fun _ ↦ e := (rfl)

@[simp]
theorem value_indicator (S : ElementaryPredictableSet 𝓕) (e : E) (p : ι × ι) :
    (S.indicator e).value p = (S.set p).indicator fun _ ↦ e := (rfl)

/-- The heights of `S.indicator e` are supported on the index of `S`. -/
theorem support_value_indicator_subset (S : ElementaryPredictableSet 𝓕) (e : E) :
    (S.indicator e).value.support ⊆ S.I :=
  Finsupp.support_onFinset_subset (hf := S.mem_I_of_indicator_ne_zero e)

/-- The process of `S.indicator e` is the indicator of the set described by `S`, times `e`. -/
theorem indicator_apply (S : ElementaryPredictableSet 𝓕) (e : E) (t : ι) (ω : Ω) :
    S.indicator e t ω = (S : Set (ι × Ω)).indicator (fun _ ↦ e) (t, ω) := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · rw [SimpleProcess.apply_bot, valueBot_indicator]
    exact indicator_eq_indicator bot_mem_coe_iff.symm rfl
  rw [SimpleProcess.apply_of_ne_bot _ ht]
  refine (Finsupp.onFinset_sum (g := fun p v ↦ (Ioc p.1 p.2).indicator (fun _ ↦ v ω) t)
    (S.mem_I_of_indicator_ne_zero e) (by simp)).trans ?_
  -- away from `⊥`, at most one of the disjoint rectangles contains `(t, ω)`
  have hS : (t, ω) ∈ (S : Set (ι × Ω)) ↔ (t, ω) ∈ ⋃ p ∈ S.I, Ioc p.1 p.2 ×ˢ S.set p := by
    simp only [mem_coe_iff, ht, false_and, false_or, mem_iUnion₂, mem_prod, exists_prop]
  rw [indicator_eq_indicator hS rfl, Finset.indicator_biUnion _ _ S.pairwiseDisjoint]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h₁ : t ∈ Ioc p.1 p.2 <;> by_cases h₂ : ω ∈ S.set p <;>
    simp [h₁, h₂, -mem_Ioc, Set.indicator, mem_prod]

/-- The process of `S.indicator e` is the indicator of the set described by `S`, times `e`. -/
@[simp]
theorem coe_indicator (S : ElementaryPredictableSet 𝓕) (e : E) :
    ⇑(S.indicator e) = Function.curry ((S : Set (ι × Ω)).indicator fun _ ↦ e) := by
  ext t ω
  exact S.indicator_apply e t ω

end ElementaryPredictableSet

end Defs

namespace ElementaryPredictableSet

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

/-- Elementary predictable sets are predictable. -/
theorem measurableSet_predictable (S : ElementaryPredictableSet 𝓕) :
    MeasurableSet[𝓕.predictable] (S : Set (ι × Ω)) := by
  let : MeasurableSpace (ι × Ω) := 𝓕.predictable
  rw [coe_def]
  exact (measurableSet_predictable_singleton_bot_prod S.measurableSet_setBot).union
    (S.I.measurableSet_biUnion fun p _ ↦
      measurableSet_predictable_Ioc_prod p.1 p.2 (S.measurableSet_set p))

/-! ### The elementary integral of an indicator -/

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G}

open scoped SimpleProcess

/-- The elementary integral of `1_S e` against `X` is the sum, over the rectangles `(s, t'] × A`
of `S`, of the increments of `X` over `(s ∧ t, t' ∧ t]` on the event `A`, paired with `e`. -/
theorem integral_indicator_apply (S : ElementaryPredictableSet 𝓕) (e : E) (X : ι → Ω → F) (t : ι)
    (ω : Ω) :
    (S.indicator e ●[B] X) t ω = ∑ p ∈ S.I,
      (S.set p).indicator (fun ω ↦ B e (X (min p.2 t) ω - X (min p.1 t) ω)) ω := by
  rw [SimpleProcess.integral_apply]
  refine (Finsupp.onFinset_sum (g := fun p v ↦ B (v ω) (X (min p.2 t) ω - X (min p.1 t) ω))
    (S.mem_I_of_indicator_ne_zero e) (by simp)).trans ?_
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hω : ω ∈ S.set p <;> simp [hω]

/-- **Expectation of the elementary integral of an indicator**: for a process `X` which is
integrable up to time `t`, the expectation at time `t` of the elementary integral of `1_S e` is the
sum, over the rectangles `(s, t'] × A` of `S`, of the integrals over `A` of the increments of `X`
over `(s ∧ t, t' ∧ t]`, paired with `e`. -/
theorem integral_integral_indicator {P : Measure Ω} (S : ElementaryPredictableSet 𝓕) (e : E)
    {X : ι → Ω → F} {t : ι} (hX : ∀ s ≤ t, Integrable (X s) P) :
    ∫ ω, (S.indicator e ●[B] X) t ω ∂P = ∑ p ∈ S.I,
      ∫ ω in S.set p, B e (X (min p.2 t) ω - X (min p.1 t) ω) ∂P := by
  have hS (p : ι × ι) : MeasurableSet (S.set p) := 𝓕.le _ _ (S.measurableSet_set p)
  have hint (p : ι × ι) : Integrable (fun ω ↦ B e (X (min p.2 t) ω - X (min p.1 t) ω)) P :=
    (B e).integrable_comp ((hX _ (min_le_right _ _)).sub (hX _ (min_le_right _ _)))
  simp only [integral_indicator_apply]
  rw [integral_finsetSum _ fun p _ ↦ (hint p).indicator (hS p)]
  exact Finset.sum_congr rfl fun p _ ↦ integral_indicator (hS p)

/-- The expectation at time `t` of the elementary integral of the indicator of `(s, t] × A` times
`e`, for `A` known at time `s`, is the integral over `A` of the increment of `X` over `(s, t]`,
paired with `e`. Unlike `integral_integral_indicator`, this holds for every process `X`: there is
only one rectangle, so no sum has to be exchanged with the integral. -/
theorem integral_integral_indicator_IocProd {P : Measure Ω} {s t : ι} {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) (hst : s ≤ t) (e : E) (X : ι → Ω → F) :
    ∫ ω, ((IocProd s t hA).indicator e ●[B] X) t ω ∂P = ∫ ω in A, B e (X t ω - X s ω) ∂P := by
  classical
  rw [← integral_indicator (𝓕.le _ _ hA)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [integral_indicator_apply, I_IocProd, Finset.sum_singleton, set_IocProd,
    hst, true_and, ite_true, min_self, min_eq_left]

end ElementaryPredictableSet

end TauCeti
