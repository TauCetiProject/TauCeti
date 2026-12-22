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

* `MeasureTheory.Measure.one_sub_measure_compl_le`
* `MeasureTheory.Measure.measure_singleton_add_measure_singleton_le`: the masses of two distinct
  points add up to at most one.
* `MeasureTheory.not_isProbabilityMeasure_zero`
* `MeasureTheory.Measure.ext_of_singleton_of_ne`: on a countable space, probability measures that
  agree on all singletons but one are equal.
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

end MeasureTheory

namespace MeasureTheory.Measure

open scoped ENNReal NNReal

/--
For a probability measure, `1 - μ sᶜ ≤ μ s`, with no measurability assumption
on `s`: this is `μ univ ≤ μ s + μ sᶜ` (`MeasureTheory.measure_univ_le_add_compl`) with
`μ univ = 1`.
-/
theorem one_sub_measure_compl_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) : 1 - μ sᶜ ≤ μ s :=
  tsub_le_iff_right.mpr (by simpa using measure_univ_le_add_compl (μ := μ) s)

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

/-- On a countable space with measurable singletons, two probability measures are equal as soon as
they agree on all singletons but one: the mass of the remaining point is one minus the mass of the
others. -/
theorem ext_of_singleton_of_ne {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    [Countable β] {μ ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a : β)
    (h : ∀ b ≠ a, μ {b} = ν {b}) : μ = ν := by
  have hsum (m : Measure β) : m {a}ᶜ = ∑' b : ↥({a}ᶜ : Set β), m {(b : β)} := by
    rw [← measure_biUnion (Set.to_countable _)
      (fun _ _ _ _ hne ↦ Set.disjoint_singleton.2 hne) fun _ _ ↦ measurableSet_singleton _,
      Set.biUnion_of_singleton]
  have hcompl : μ {a}ᶜ = ν {a}ᶜ := by
    rw [hsum, hsum]
    exact tsum_congr fun b ↦ h b b.property
  refine ext_of_singleton fun b ↦ ?_
  by_cases hb : b = a
  · have ha : MeasurableSet ({a}ᶜ : Set β) := (measurableSet_singleton a).compl
    rw [hb, ← compl_compl ({a} : Set β), prob_compl_eq_one_sub ha, hcompl, prob_compl_eq_one_sub ha]
  · exact h b hb

end MeasureTheory.Measure

open MeasureTheory in
/-- A finite product of values of a zero-or-probability measure has norm at most one. -/
theorem Finset.norm_prod_measureReal_le_one {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : Measure α) [IsZeroOrProbabilityMeasure μ] (B : ι → Set α) :
    ‖∏ i ∈ s, μ.real (B i)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => measureReal_nonneg)]
  exact Finset.prod_le_one₀ (fun i _ => measureReal_nonneg) fun i _ => measureReal_le_one
