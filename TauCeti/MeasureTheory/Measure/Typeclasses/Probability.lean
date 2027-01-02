/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Fable 5
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Option

/-! # Probability measure support lemmas

For a probability measure, `1 - μ sᶜ ≤ μ s` for an **arbitrary** set `s`.

Mathlib's `prob_compl_eq_one_sub₀` requires `NullMeasurableSet s` and
`prob_compl_le_one_sub_of_le_prob` requires `MeasurableSet s`; this lemma needs
nothing, because subadditivity `1 = μ (s ∪ sᶜ) ≤ μ s + μ sᶜ` holds for outer
measures.  This is the form in which high-probability events are consumed when
converting vanishing failure probabilities into convergence statements, where
the event sets are often not (easily) measurable.

The zero measure is not a probability measure. The simp lemma for this fact also
simplifies totalized distribution laws that reduce to zero outside their parameter range.

## Main results

* `MeasureTheory.Measure.one_sub_measure_compl_le` and its real-valued form
  `MeasureTheory.Measure.one_sub_measureReal_compl_le`
* `MeasureTheory.Measure.measure_ne_zero_and_measure_compl_div_le`: if `μ sᶜ ≤ a < 1`, then
  `μ s ≠ 0` and `μ sᶜ / μ s ≤ a / (1 - a)`, again for an arbitrary set `s`.
* `MeasureTheory.Measure.measure_singleton_add_measure_singleton_le`: the masses of two distinct
  points add up to at most one.
* `MeasureTheory.Measure.inv_measure_univ_smul_smul`: rescaling a measure by a factor in
  `(0, ∞)` does not change its normalization `(μ univ)⁻¹ • μ`.
* `MeasureTheory.Measure.exists_inv_measure_univ_smul_eq_smul`: the normalization of a finite
  measure is a multiple of it by a factor in `(0, ∞)`.
* `MeasureTheory.not_isProbabilityMeasure_zero`
* `MeasureTheory.eventually_isProbabilityMeasure_of_tendsto_measureReal_univ`: measures that are
  zero or probability measures and whose masses converge to `1` are eventually probability measures.
* `MeasureTheory.Measure.ext_of_singleton_of_ne`: on a countable space, probability measures that
  agree on all singletons but one are equal.
* `MeasureTheory.Measure.measure_mem_eq_of_forall_eq_some`: two partially defined random variables
  with countably many values have the same law as soon as they take each value with the same
  probability.
* `Finset.norm_prod_measureReal_le_one`: a finite product of real masses of a zero-or-probability
  measure has norm at most one.

## Source

The complement bound is adapted from the Davis--Kahan/DKPS formalization,
`ForMathlib/MeasureTheory/Measure/Typeclasses/Probability.lean` at `fc38eb4`,
by Claude Fable 5 (Kitware, Inc., Apache-2.0); the public theorem is
exposed in `MeasureTheory.Measure`.
-/

public section

namespace MeasureTheory

/-- The zero measure is not a probability measure. It is a simp lemma so that simp, after
rewriting a law to `0` off its parameter range, can still decide `IsProbabilityMeasure` of that
law. -/
@[simp]
theorem not_isProbabilityMeasure_zero {α : Type*} [MeasurableSpace α] :
    ¬ IsProbabilityMeasure (0 : Measure α) :=
  fun _ ↦ IsProbabilityMeasure.ne_zero (0 : Measure α) rfl

open Filter Topology in
/-- If measures that are each zero or a probability measure have total masses converging to `1`,
they are eventually probability measures. -/
theorem eventually_isProbabilityMeasure_of_tendsto_measureReal_univ {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsZeroOrProbabilityMeasure (μ i)]
    (h : Tendsto (fun i ↦ (μ i).real Set.univ) l (𝓝 1)) :
    ∀ᶠ i in l, IsProbabilityMeasure (μ i) := by
  filter_upwards [h.eventually_ne one_ne_zero] with i hi
  refine (eq_zero_or_isProbabilityMeasure (μ i)).resolve_left fun h0 ↦ hi ?_
  rw [h0, measureReal_zero_apply]

end MeasureTheory

namespace MeasureTheory.Measure

open scoped ENNReal NNReal

/-- Rescaling a measure by a factor in `(0, ∞)` does not change its normalization
`(μ univ)⁻¹ • μ`. -/
theorem inv_measure_univ_smul_smul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc : c ≠ ∞) : ((c • μ) Set.univ)⁻¹ • c • μ = (μ Set.univ)⁻¹ • μ := by
  rw [smul_apply, smul_eq_mul, ENNReal.mul_inv (.inl hc₀) (.inl hc), smul_smul,
    mul_right_comm, ENNReal.inv_mul_cancel hc₀ hc, one_mul]

/-- The normalization `(μ univ)⁻¹ • μ` of a finite measure `μ` is a multiple `c • μ` with
`c ∈ (0, ∞)`. This holds for `μ = 0` too. -/
theorem exists_inv_measure_univ_smul_eq_smul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ (μ Set.univ)⁻¹ • μ = c • μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · exact ⟨1, by simp⟩
  · exact ⟨(μ Set.univ)⁻¹, ENNReal.inv_ne_zero.mpr (measure_ne_top μ _),
      ENNReal.inv_ne_top.mpr (NeZero.ne _), rfl⟩

/--
For a probability measure, `1 - μ sᶜ ≤ μ s`, with no measurability assumption
on `s`: this is `μ univ ≤ μ s + μ sᶜ` (`MeasureTheory.measure_univ_le_add_compl`) with
`μ univ = 1`.
-/
theorem one_sub_measure_compl_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) : 1 - μ sᶜ ≤ μ s :=
  tsub_le_iff_right.mpr (by simpa using measure_univ_le_add_compl (μ := μ) s)

/-- For a probability measure, `1 - μ.real sᶜ ≤ μ.real s`, with no measurability assumption on
`s`: the real-valued form of `MeasureTheory.Measure.one_sub_measure_compl_le`. -/
theorem one_sub_measureReal_compl_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) : 1 - μ.real sᶜ ≤ μ.real s := by
  have h := measureReal_union_le (μ := μ) s sᶜ
  rw [Set.union_compl_self, probReal_univ] at h
  linarith

/-- Under a probability measure, a set whose complement has mass at most `a < 1` has positive
mass, and its complement has at most `a / (1 - a)` times its mass. No measurability assumption on
`s` is needed. -/
theorem measure_ne_zero_and_measure_compl_div_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω} {a : ℝ≥0∞} (ha : a < 1)
    (hsc : μ sᶜ ≤ a) : μ s ≠ 0 ∧ μ sᶜ / μ s ≤ a / (1 - a) := by
  have hs : 1 - a ≤ μ s := (tsub_le_tsub_left hsc 1).trans (one_sub_measure_compl_le μ s)
  exact ⟨((tsub_pos_of_lt ha).trans_le hs).ne', ENNReal.div_le_div hsc hs⟩

/-- Under a probability measure on a space with measurable singletons, the masses of two distinct
points add up to at most `1`. -/
theorem measure_singleton_add_measure_singleton_le {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure β) [IsProbabilityMeasure μ] {a b : β}
    (hab : a ≠ b) : μ {a} + μ {b} ≤ 1 :=
  (measure_union (Set.disjoint_singleton.2 hab) (measurableSet_singleton b)).symm.trans_le
    prob_le_one

/-- A nonnegative random variable that is not almost surely zero exceeds some strictly positive
threshold with positive probability. The threshold event includes equality, and no measurability
assumption is needed. -/
theorem exists_pos_measure_le_of_measure_zero_lt_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ≥0)
    (hzero : μ {ω | X ω = 0} < 1) : ∃ a : ℝ≥0, 0 < a ∧ 0 < μ {ω | a ≤ X ω} := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 0 < μ (X ⁻¹' Set.Ici (1 / (k + 1))) := by
    refine exists_measure_pos_of_not_measure_iUnion_null fun h0 ↦ hzero.not_ge ?_
    have hcompl : μ {ω | X ω = 0}ᶜ = 0 := by
      refine measure_mono_null (fun ω (hω : X ω ≠ 0) ↦ ?_) h0
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (pos_iff_ne_zero.2 hω)
      exact Set.mem_iUnion.2 ⟨k, hk.le⟩
    simpa [hcompl] using measure_univ_le_add_compl (μ := μ) {ω | X ω = 0}
  exact ⟨1 / (k + 1), by positivity, hk⟩

/-- A probability measure on a space with measurable singletons is determined by its values on
singletons when those have total mass one, even if the space is uncountable. -/
theorem ext_of_singleton_of_tsum_eq_one {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] {w : β → ℝ≥0∞} (hw : ∑' b, w b = 1)
    {μ ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ b, μ {b} = w b) (hν : ∀ b, ν {b} = w b) : μ = ν := by
  have hS : (Function.support w).Countable :=
    Summable.countable_support_ennreal (by rw [hw]; exact ENNReal.one_ne_top)
  have key : ∀ (m : Measure β) [IsProbabilityMeasure m], (∀ b, m {b} = w b) →
      ∀ t : Set β, MeasurableSet t → m t = ∑' b : ↥(t ∩ Function.support w), w b := by
    intro m _ hm t _
    have hsum {s : Set β} (hs : s.Countable) : m s = ∑' b : s, w b := by
      simpa [hm] using (tsum_measure_preimage_singleton (μ := m) hs (f := id)
        fun _ _ ↦ measurableSet_singleton _).symm
    have hSm : m (Function.support w) = 1 := by
      rw [hsum hS, tsum_subtype_eq_of_support_subset subset_rfl, hw]
    have hts : m t = m (t ∩ Function.support w) := by
      rw [← measure_inter_add_sdiff t hS.measurableSet,
        measure_mono_null (fun x (hx : x ∈ t \ Function.support w) => hx.2)
          ((prob_compl_eq_zero_iff hS.measurableSet).2 hSm), add_zero]
    rw [hts, hsum (hS.mono Set.inter_subset_right)]
  refine Measure.ext fun t ht => ?_
  rw [key μ hμ t ht, key ν hν t ht]

/-- On a countable space, two probability measures are equal as soon as they agree on all singletons
but one: the mass of the remaining point is one minus the mass of the others. Singletons need not be
measurable. -/
theorem ext_of_singleton_of_ne {β : Type*} [MeasurableSpace β] [Countable β] {μ ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a : β) (h : ∀ b ≠ a, μ {b} = ν {b}) :
    μ = ν := by
  -- On a measurable set without `a`, both measures restrict to the same measure.
  have key {s : Set β} (hs : MeasurableSet s) (ha : a ∉ s) : μ s = ν s := by
    have hrestrict : μ.restrict s = ν.restrict s := ext_of_singleton fun b ↦ by
      rw [restrict_apply' hs, restrict_apply' hs]
      by_cases hb : b ∈ s
      · rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hb)]
        exact h b (ne_of_mem_of_not_mem hb ha)
      · simp [Set.singleton_inter_eq_empty.2 hb]
    simpa using congrArg (· Set.univ) hrestrict
  ext s hs
  by_cases ha : a ∈ s
  · rw [← compl_compl s, prob_compl_eq_one_sub hs.compl, prob_compl_eq_one_sub hs.compl,
      key hs.compl fun ha' ↦ ha' ha]
  · exact key hs ha

/-- Two partially defined random variables with values in a countable type have the same law as soon
as they take each value with the same probability. -/
theorem measure_mem_eq_of_forall_eq_some {Ω Ω' β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [Countable β] {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] {f : Ω → Option β} {g : Ω' → Option β}
    (hf : ∀ b, MeasurableSet {ω | f ω = some b}) (hg : ∀ b, MeasurableSet {ω | g ω = some b})
    (h : ∀ b, μ {ω | f ω = some b} = μ' {ω | g ω = some b}) (S : Set (Option β)) :
    μ {ω | f ω ∈ S} = μ' {ω | g ω ∈ S} := by
  let : MeasurableSpace (Option β) := ⊤
  have hf : Measurable f := Option.measurable_of_measurableSet_eq_some hf
  have hg : Measurable g := Option.measurable_of_measurableSet_eq_some hg
  have hmap : μ.map f = μ'.map g := ext_of_singleton_of_ne none fun o ho ↦ by
    obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 ho
    rw [map_apply hf (measurableSet_singleton _), map_apply hg (measurableSet_singleton _)]
    exact h b
  have hS : MeasurableSet S := .of_discrete
  have := congrArg (· S) hmap
  rwa [map_apply hf hS, map_apply hg hS] at this

end MeasureTheory.Measure

open MeasureTheory in
/-- A finite product of values of a zero-or-probability measure has norm at most one. -/
theorem Finset.norm_prod_measureReal_le_one {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : Measure α) [IsZeroOrProbabilityMeasure μ] (B : ι → Set α) :
    ‖∏ i ∈ s, μ.real (B i)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => measureReal_nonneg)]
  exact Finset.prod_le_one₀ (fun i _ => measureReal_nonneg) fun i _ => measureReal_le_one
