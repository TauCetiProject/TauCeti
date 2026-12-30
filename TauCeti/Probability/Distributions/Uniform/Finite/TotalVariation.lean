/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.UniformOn
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.MeasureTheory.Measure.TotalVariation.Map
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Total variation distance between finite uniform laws

The uniform law on a finite type with `n` points gives each of them mass `1 / n`, so the total
variation distance from a finite measure `ν` to it is `∑ x, |ν {x} - 1 / n|`.

In a measurable space with measurable singletons, the uniform laws on two nonempty finite sets `s`
and `t` overlap exactly on `s ∩ t`, where the smaller of their masses is `1 / max #s #t`. Hence
half the total variation distance between them is `1 - #(s ∩ t) / max #s #t`. The space itself
need not be countable: both laws live on the finite set `s ∪ t`, where the distance is a sum over
points.

On a finite group, a coset of a proper subgroup `K` has uniform mass at most `1/2`, since it has
the uniform mass `1 / [G : K]` of `K`. Hence a probability measure carried by such a coset is at
total variation distance at least `1` from the uniform law.

## Main statements

* `MeasureTheory.Measure.uniformOfFinset_univ_real_singleton`: the mass of a point under the uniform
  law on a finite type.
* `MeasureTheory.tvDist_uniformOfFinset_univ`: the distance from a finite measure on a finite type
  to the uniform law, as a sum over the points.
* `MeasureTheory.tvDist_uniformOn_coe_finset`: half the distance between the uniform laws on two
  nonempty finite sets `s` and `t` is `1 - #(s ∩ t) / max #s #t`.
* `MeasureTheory.one_le_tvDist_uniformOfFinset_univ_of_ae_mem_smul`: a probability measure carried
  by a coset of a proper subgroup of a finite group is at total variation distance at least `1`
  from the uniform law, because such a coset has uniform mass at most `1/2`.
-/

public section

namespace MeasureTheory

/-- The uniform law on a finite type gives each point mass `1 / n`, `n` the number of points. -/
@[simp]
theorem Measure.uniformOfFinset_univ_real_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (x : α) :
    (Measure.uniformOfFinset (Finset.univ : Finset α)).real {x} = (Fintype.card α : ℝ)⁻¹ := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
    TauCeti.Probability.uniformOn_univ_real_singleton]

/-- **Total variation distance to a uniform law.** On a finite type with `n` points it is
`∑ x, |ν {x} - 1 / n|`. -/
theorem tvDist_uniformOfFinset_univ {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsFiniteMeasure ν] :
    tvDist ν (Measure.uniformOfFinset Finset.univ) =
      ∑ x, |ν.real {x} - (Fintype.card α : ℝ)⁻¹| := by
  have : IsFiniteMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    infer_instance
  simp [tvDist_eq_tsum_abs_singleton]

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

open scoped Pointwise in
/-- A probability measure carried by a coset `c • K` of a proper subgroup `K` of a finite group is
at total variation distance at least `1` from the uniform law: `‖ν − U‖ ≥ 1/2` for the normalized
distance. -/
theorem one_le_tvDist_uniformOfFinset_univ_of_ae_mem_smul {G : Type*} [Group G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (ν : Measure G) [IsProbabilityMeasure ν]
    {K : Subgroup G} (hK : K ≠ ⊤) {c : G} (hν : ∀ᵐ x ∂ν, x ∈ c • (K : Set G)) :
    1 ≤ tvDist ν (Measure.uniformOfFinset Finset.univ) := by
  set U := Measure.uniformOfFinset (Finset.univ : Finset G)
  -- The coset `c • K` has the uniform mass `1 / [G : K]` of `K`, and `[G : K] ≥ 2`.
  have hU : 2 * U.real (c • (K : Set G)) ≤ 1 := by
    have hi := Subgroup.one_lt_index_of_ne_top hK
    rw [measureReal_def, measure_smul, K.measure_eq_inv_index MeasurableSet.of_discrete U,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ← div_eq_mul_inv,
      div_le_one (by norm_cast; omega)]
    exact_mod_cast hi
  have hν1 : ν.real (c • (K : Set G)) = 1 := by
    rw [measureReal_def, (ae_mem_iff_measure_eq MeasurableSet.of_discrete.nullMeasurableSet).1 hν,
      measure_univ, ENNReal.toReal_one]
  have h := abs_measureReal_sub_le_tvDist_div_two (by simp [U])
    (μ := ν) (ν := U) (c • (K : Set G))
  rw [hν1] at h
  linarith [le_abs_self (1 - U.real (c • (K : Set G)))]

end MeasureTheory
