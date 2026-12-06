/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.UniformOn
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Map
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Total variation distance and event excess on countable spaces

For two finite measures on a countable space with measurable singletons, total variation
distance is the sum of the absolute differences of their singleton masses. We give the extended
and real formulas, together with summability of the real series. No probability normalization
is required, and the formulas also cover the empty space. On a finite type, convergence of
every singleton mass therefore gives convergence in total variation.

Without any finiteness assumption on either measure, the supremum of measurable-event excesses
`⨆ A, μ A - ν A` on a countable space with measurable singletons equals the sum of the truncated
singleton differences `∑' x, (μ {x} - ν {x})`, and the positive set `{x | ν {x} < μ {x}}` attains
it whenever `ν` gives that set finite mass — in particular unconditionally on any `Fintype`.

These identities identify total variation distance between distributions on a countable state
space with the ℓ¹ distance of their point masses, and event excess with the sum of positive parts
of singleton differences. We use Mathlib's normalization: the total variation distance between
probability measures is at most two, not one.

## Main statements

* `MeasureTheory.etvDist_eq_tsum_enorm_singleton`, `MeasureTheory.tvDist_eq_tsum_abs_singleton`:
  extended and real total variation distances as singleton series;
* `MeasureTheory.tvDist_sq_le_card_mul_sum_sq`: on a finite type, the Cauchy–Schwarz bound of the
  squared total variation distance by the cardinality times the squared ℓ² distance of the
  singleton masses;
* `MeasureTheory.tendsto_tvDist_of_tendsto_measureReal_singleton`: on a finite type, convergence
  of every singleton mass gives convergence in total variation;
* `MeasureTheory.measureReal_singleton_false`: on `Bool`, the mass at `false` is the total mass
  minus the mass at `true`;
* `MeasureTheory.tvDist_eq_two_mul_abs_measureReal_true`: on `Bool`, for measures of equal total
  mass, the distance is twice the difference of the masses at `true`;
* `MeasureTheory.iSup_measure_sub_eq_tsum_singleton`,
  `MeasureTheory.measure_setOf_lt_sub_eq_tsum_singleton`: event excess on countable spaces and
  its attainment on `{x | ν {x} < μ {x}}`;
* `MeasureTheory.iSup_measure_sub_eq_sum_singleton`,
  `MeasureTheory.measure_setOf_lt_sub_eq_sum_singleton`: the corresponding finite sums on finite
  types;
* `MeasureTheory.etvDist_eq_two_mul_tsum_singleton`,
  `MeasureTheory.etvDist_eq_two_mul_sum_singleton`: for a finite measure and a measure of the same
  total mass, extended total variation distance is twice the sum of the truncated singleton
  differences;
* `MeasureTheory.tvDist_div_two_le_of_forall_one_sub_mul_le`: on a countable type, if
  `(1 - s) ν {x} ≤ μ {x}` at every point, then half the distance between the probability measures
  `μ` and `ν` is at most `s`;
* `MeasureTheory.tvDist_uniformOn_coe_finset`: in any measurable space with measurable
  singletons, half the distance between the uniform laws on two nonempty finite sets `s` and `t`
  is `1 - #(s ∩ t) / max #s #t`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Proposition 4.2 and Remark 4.3, p. 48.
-/

public section

open scoped ENNReal

namespace MeasureTheory

section TotalVariation

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- On a countable space, extended total variation distance is the sum of the extended norms
of the differences of singleton masses. -/
theorem etvDist_eq_tsum_enorm_singleton :
    etvDist μ ν = ∑' x, ‖μ.real {x} - ν.real {x}‖ₑ := by
  rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
  rw [← (μ.toSignedMeasure - ν.toSignedMeasure).variation.tsum_indicator_apply_singleton
    Set.univ MeasurableSet.univ]
  simp [VectorMeasure.variation_apply_singleton, Measure.toSignedMeasure_apply]

/-- The absolute differences of singleton masses of two finite measures form a summable family
on a countable space. -/
theorem summable_abs_measureReal_singleton_sub :
    Summable (fun x => |μ.real {x} - ν.real {x}|) := by
  have h := ENNReal.summable_toReal (etvDist_eq_tsum_enorm_singleton (μ := μ) (ν := ν) ▸
    etvDist_ne_top μ ν)
  simpa using h

/-- On a countable space, total variation distance is the ℓ¹ distance of the singleton masses.
In particular, no factor of one half occurs with Mathlib's normalization. -/
theorem tvDist_eq_tsum_abs_singleton :
    tvDist μ ν = ∑' x, |μ.real {x} - ν.real {x}| := by
  rw [tvDist, etvDist_eq_tsum_enorm_singleton, ENNReal.tsum_toReal_eq (by simp)]
  simp

end TotalVariation

/-- On a finite type, the squared total variation distance is at most the cardinality times the
sum of the squared differences of singleton masses, by the Cauchy–Schwarz inequality applied to
`tvDist_eq_tsum_abs_singleton`. -/
theorem tvDist_sq_le_card_mul_sum_sq {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν ^ 2 ≤ Fintype.card α * ∑ x, (μ.real {x} - ν.real {x}) ^ 2 := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun x => |μ.real {x} - ν.real {x}|)

open Filter Topology in
/-- On a finite space, a family of finite measures converges in total variation to a finite
measure `ν` as soon as the mass of each point converges to its mass under `ν`. -/
theorem tendsto_tvDist_of_tendsto_measureReal_singleton {α ι : Type*} [MeasurableSpace α]
    [Finite α] [MeasurableSingletonClass α] {l : Filter ι} {μ : ι → Measure α} {ν : Measure α}
    [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]
    (h : ∀ x, Tendsto (fun i ↦ (μ i).real {x}) l (𝓝 (ν.real {x}))) :
    Tendsto (fun i ↦ tvDist (μ i) ν) l (𝓝 0) := by
  cases nonempty_fintype α
  simp_rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
  simpa using tendsto_finsetSum Finset.univ fun x _ ↦ ((h x).sub_const (ν.real {x})).abs

/-- On `Bool`, the mass of a finite measure at `false` is its total mass minus its mass at
`true`. -/
theorem measureReal_singleton_false {μ : Measure Bool} [IsFiniteMeasure μ] :
    μ.real {false} = μ.real Set.univ - μ.real {true} := by
  rw [← measureReal_compl (measurableSet_singleton true), Bool.compl_singleton, Bool.not_true]

/-- On `Bool`, the total variation distance between two finite measures of the same total mass
(e.g. two probability measures) is twice the absolute difference of their masses at `true`. -/
theorem tvDist_eq_two_mul_abs_measureReal_true {μ ν : Measure Bool} [IsFiniteMeasure μ]
    (h : μ Set.univ = ν Set.univ) :
    tvDist μ ν = 2 * |μ.real {true} - ν.real {true}| := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ Set.univ⟩
  have huniv : μ.real Set.univ = ν.real Set.univ := by simp only [measureReal_def, h]
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, Fintype.sum_bool,
    measureReal_singleton_false (μ := μ), measureReal_singleton_false (μ := ν), huniv,
    show ν.real Set.univ - μ.real {true} - (ν.real Set.univ - ν.real {true}) =
      -(μ.real {true} - ν.real {true}) by ring,
    abs_neg, two_mul]

section Excess

variable {α : Type*} [MeasurableSpace α]

/-- A finite set of points where `ν {x} < μ {x}` has finite `ν`-mass. -/
private theorem measure_coe_finset_ne_top_of_forall_lt [MeasurableSingletonClass α]
    {μ ν : Measure α} {s : Finset α} (hs : ∀ x ∈ s, ν {x} < μ {x}) : ν (s : Set α) ≠ ∞ := by
  rw [← sum_measure_singleton]
  exact (ENNReal.sum_lt_top.2 fun x hx => (hs x hx).trans_le le_top).ne

section Countable

variable [Countable α] [MeasurableSingletonClass α] {μ ν : Measure α}

/-- On a countable space with measurable singletons, if `ν {x} ≤ μ {x}` on `S` and `ν S ≠ ∞`,
then `μ S - ν S` equals the sum of `μ {x} - ν {x}` over `S`. -/
private theorem measure_sub_eq_tsum_indicator_singleton {S : Set α}
    (hν : ν S ≠ ∞) (hle : ∀ x ∈ S, ν {x} ≤ μ {x}) :
    μ S - ν S = ∑' x, S.indicator (fun y => μ {y} - ν {y}) x := by
  have hsum : μ S = ν S + ∑' x, S.indicator (fun y => μ {y} - ν {y}) x := by
    rw [← μ.tsum_indicator_apply_singleton S .of_discrete,
      ← ν.tsum_indicator_apply_singleton S .of_discrete, ← tsum_add]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx]
      exact (add_tsub_cancel_of_le (hle x hx)).symm
    · simp [Set.indicator_of_notMem hx]
  rw [hsum, ENNReal.add_sub_cancel_left hν]

/-- On a countable space with measurable singletons, the positive set `{x | ν {x} < μ {x}}`
attains the sum of the truncated singleton differences `μ {x} - ν {x}` whenever `ν` gives that
set finite mass (for instance when `ν` is finite or `α` is finite). Without `hν` the left-hand
side can vanish as `∞ - ∞` while the right-hand side is `∞` (e.g. `μ = 2 • .count` and
`ν = .count` on `ℕ`). -/
theorem measure_setOf_lt_sub_eq_tsum_singleton (hν : ν {x | ν {x} < μ {x}} ≠ ∞) :
    μ {x | ν {x} < μ {x}} - ν {x | ν {x} < μ {x}} = ∑' x, (μ {x} - ν {x}) := by
  rw [measure_sub_eq_tsum_indicator_singleton hν fun _ hx => hx.le]
  refine tsum_congr fun x => ?_
  by_cases hx : ν {x} < μ {x}
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx, tsub_eq_zero_of_le (not_lt.1 hx)]

/-- On a countable space with measurable singletons, the supremum of `μ A - ν A` over
measurable events is the sum of the truncated singleton differences `μ {x} - ν {x}`. No
finiteness hypothesis on `μ` or `ν` is required. -/
theorem iSup_measure_sub_eq_tsum_singleton :
    (⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A) = ∑' x, (μ {x} - ν {x}) := by
  classical
  refine le_antisymm (iSup₂_le fun A hA => tsub_le_iff_left.2 ?_) ?_
  · rw [← μ.tsum_indicator_apply_singleton A hA, ← ν.tsum_indicator_apply_singleton A hA,
      ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem hx, le_add_tsub]
    · simp [Set.indicator_of_notMem hx]
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun t => ?_
    let B : Finset α := t.filter fun x => ν {x} < μ {x}
    have hB : ∀ x ∈ B, ν {x} < μ {x} := fun _ hx => (Finset.mem_filter.1 hx).2
    have hsum : ∑ x ∈ t, (μ {x} - ν {x}) = μ (B : Set α) - ν (B : Set α) := by
      rw [← Finset.sum_filter_of_ne (p := fun x => ν {x} < μ {x}) fun x _ hne =>
          not_le.1 fun hle => hne (tsub_eq_zero_of_le hle),
        sum_eq_tsum_indicator,
        measure_sub_eq_tsum_indicator_singleton (measure_coe_finset_ne_top_of_forall_lt hB)
          fun x hx => (hB x hx).le]
    rw [hsum]
    exact le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) => μ A - ν A)
      (B : Set α) .of_discrete

/-- On a countable space with measurable singletons, for a finite measure `μ` and a measure `ν` of
the same total mass (e.g. two probability measures), extended total variation distance is twice the
sum of the truncated singleton differences `μ {x} - ν {x}`. -/
theorem etvDist_eq_two_mul_tsum_singleton [IsFiniteMeasure μ] (h : μ Set.univ = ν Set.univ) :
    etvDist μ ν = 2 * ∑' x, (μ {x} - ν {x}) := by
  rw [etvDist_eq_two_mul_iSup_sub h, iSup_measure_sub_eq_tsum_singleton]

end Countable

section Fintype

variable [Fintype α] [MeasurableSingletonClass α] {μ ν : Measure α}

/-- On a finite type with measurable singletons, the positive set `{x | ν {x} < μ {x}}` attains
the sum of the truncated singleton differences `μ {x} - ν {x}`. No finiteness hypothesis on `μ`
or `ν` is required, since `ν` is finite at every point where `ν {x} < μ {x}`. -/
theorem measure_setOf_lt_sub_eq_sum_singleton :
    μ {x | ν {x} < μ {x}} - ν {x | ν {x} < μ {x}} = ∑ x, (μ {x} - ν {x}) := by
  classical
  have hν : ν {x | ν {x} < μ {x}} ≠ ∞ := by
    rw [← Finset.coe_filter_univ]
    exact measure_coe_finset_ne_top_of_forall_lt fun _ hx => (Finset.mem_filter.1 hx).2
  rw [measure_setOf_lt_sub_eq_tsum_singleton hν, tsum_fintype]

/-- On a finite type with measurable singletons, the largest excess `μ A - ν A` over measurable
events is `∑ x, (μ {x} - ν {x})`. For probability measures this is the finite-space excess
identity of Levin–Peres–Wilmer, Proposition 4.2 and Remark 4.3; here no finiteness or
normalization hypothesis is needed. -/
theorem iSup_measure_sub_eq_sum_singleton :
    (⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A) = ∑ x, (μ {x} - ν {x}) := by
  rw [iSup_measure_sub_eq_tsum_singleton, tsum_fintype]

/-- On a finite type with measurable singletons, for a finite measure `μ` and a measure `ν` of the
same total mass (e.g. two probability measures), extended total variation distance is twice the
sum of the truncated singleton differences `μ {x} - ν {x}`; see Levin–Peres–Wilmer,
Proposition 4.2 and Remark 4.3. -/
theorem etvDist_eq_two_mul_sum_singleton [IsFiniteMeasure μ] (h : μ Set.univ = ν Set.univ) :
    etvDist μ ν = 2 * ∑ x, (μ {x} - ν {x}) := by
  rw [etvDist_eq_two_mul_tsum_singleton h, tsum_fintype]

end Fintype

end Excess

section Overlap

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  {μ ν : Measure α}

/-- **Total variation from a pointwise minorization.** On a countable type, if the probability
measure `μ` dominates `(1 - s) • ν` at every point, then half the total variation distance between
`μ` and the probability measure `ν` is at most `s`. The hypothesis forces `0 ≤ s`. -/
theorem tvDist_div_two_le_of_forall_one_sub_mul_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℝ} (h : ∀ x, (1 - s) * ν.real {x} ≤ μ.real {x}) :
    tvDist μ ν / 2 ≤ s := by
  -- Summing the pointwise bound over the points of a measurable set gives `(1 - s) • ν ≤ μ`.
  refine tvDist_div_two_le_of_smul_le <| Measure.le_iff.2 fun A hA ↦ ?_
  rw [← Measure.tsum_indicator_apply_singleton _ A hA,
    ← Measure.tsum_indicator_apply_singleton μ A hA]
  refine tsum_le_tsum fun x ↦ Set.indicator_le_indicator ?_
  rw [smul_apply, smul_eq_mul, ← ofReal_measureReal, ← ofReal_measureReal,
    ← ENNReal.ofReal_mul' measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x)

end Overlap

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
