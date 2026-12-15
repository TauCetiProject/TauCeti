/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.UniformOn
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.MeasureTheory.Measure.TotalVariation.Map
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Total variation distance between finite uniform laws

In a measurable space with measurable singletons, the uniform laws on two nonempty finite sets `s`
and `t` overlap exactly on `s ∩ t`, where the smaller of their masses is `1 / max #s #t`. Hence
half the total variation distance between them is `1 - #(s ∩ t) / max #s #t`. The space itself
need not be countable: both laws live on the finite set `s ∪ t`, where the distance is a sum over
points.

## Main statements

* `MeasureTheory.tvDist_uniformOn_coe_finset`: half the distance between the uniform laws on two
  nonempty finite sets `s` and `t` is `1 - #(s ∩ t) / max #s #t`.
-/

public section

namespace MeasureTheory

open ProbabilityTheory Finset in
/-- **Total variation between uniform laws.** Half the total variation distance between the
uniform laws on two nonempty finite sets `s` and `t` is `1 - #(s ∩ t) / max #s #t`: the two laws
overlap exactly on `s ∩ t`, where the smaller of their masses is `1 / max #s #t`. -/
theorem tvDist_uniformOn_coe_finset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [DecidableEq α] {s t : Finset α} (hs : s.Nonempty) (ht : t.Nonempty) :
    tvDist (uniformOn (s : Set α)) (uniformOn (t : Set α)) = 2 * (1 - #(s ∩ t) / max #s #t) := by
  -- Both laws live on the finite set `s ∪ t`: transport them to that subtype, which is countable,
  -- where the distance is a sum over points.
  set e : ↥(s ∪ t) ↪ α := Function.Embedding.subtype _
  set s' := s.subtype (· ∈ s ∪ t)
  set t' := t.subtype (· ∈ s ∪ t)
  have hs' : s'.map e = s := by rw [subtype_map, filter_true_of_mem fun _ ↦ mem_union_left t]
  have ht' : t'.map e = t := by rw [subtype_map, filter_true_of_mem fun _ ↦ mem_union_right s]
  have hcs : #s' = #s := by rw [← card_map e, hs']
  have hct : #t' = #t := by rw [← card_map e, ht']
  have hcst : #(s' ∩ t') = #(s ∩ t) := by rw [← card_map e, map_inter, hs', ht']
  have hsne : s'.Nonempty := card_pos.1 (hcs ▸ hs.card_pos)
  have htne : t'.Nonempty := card_pos.1 (hct ▸ ht.card_pos)
  have hμ : (uniformOn (s' : Set ↥(s ∪ t))).map e = uniformOn (s : Set α) := by
    rw [e.map_uniformOn_finset, hs']
  have hν : (uniformOn (t' : Set ↥(s ∪ t))).map e = uniformOn (t : Set α) := by
    rw [e.map_uniformOn_finset, ht']
  have he : MeasurableEmbedding e := .subtypeVal (s ∪ t).measurableSet
  rw [← hμ, ← hν, he.tvDist_map, ← hcst, ← hcs, ← hct]
  have hreal (u : Finset ↥(s ∪ t)) (a : ↥(s ∪ t)) : (uniformOn (u : Set ↥(s ∪ t))).real {a} =
      if a ∈ u then (#u : ℝ)⁻¹ else 0 := by
    rw [measureReal_def, uniformOn_coe_finset_apply_singleton]
    split_ifs <;> simp
  have := isProbabilityMeasure_uniformOn s'.finite_toSet (coe_nonempty.2 hsne)
  have := isProbabilityMeasure_uniformOn t'.finite_toSet (coe_nonempty.2 htne)
  rw [tvDist_eq_tsum_abs_singleton, tsum_eq_sum (s := s' ∪ t') fun a ha ↦ by
    simp only [mem_union, not_or] at ha
    simp [hreal, ha.1, ha.2]]
  -- Write `|a - b| = a + b - 2 min a b`; the minimum of the two masses is `1 / max #s' #t'` on
  -- `s' ∩ t'` and `0` elsewhere.
  have hterm (a : ↥(s ∪ t)) :
      |(uniformOn (s' : Set ↥(s ∪ t))).real {a} - (uniformOn (t' : Set ↥(s ∪ t))).real {a}| =
        (if a ∈ s' then (#s' : ℝ)⁻¹ else 0) + (if a ∈ t' then (#t' : ℝ)⁻¹ else 0) -
          2 * (if a ∈ s' ∩ t' then (max (#s' : ℝ) #t')⁻¹ else 0) := by
    rw [hreal, hreal]
    by_cases has : a ∈ s' <;> by_cases hat : a ∈ t'
    · simp only [has, hat, mem_inter, and_self, ↓reduceIte]
      rcases le_total (#s' : ℝ) #t' with h | h
      · rw [max_eq_right h, abs_of_nonneg (sub_nonneg.2 (inv_anti₀ (by simp [hsne.card_pos]) h))]
        ring
      · rw [max_eq_left h, abs_of_nonpos (sub_nonpos.2 (inv_anti₀ (by simp [htne.card_pos]) h))]
        ring
    all_goals simp [has, hat]
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_mem, sum_const,
    nsmul_eq_mul, union_inter_cancel_left, union_inter_cancel_right,
    inter_eq_right.2 inter_subset_union, Nat.cast_max]
  have hs'' : (#s' : ℝ) ≠ 0 := by simp [hsne.card_pos.ne']
  have ht'' : (#t' : ℝ) ≠ 0 := by simp [htne.card_pos.ne']
  field_simp
  ring

end MeasureTheory
