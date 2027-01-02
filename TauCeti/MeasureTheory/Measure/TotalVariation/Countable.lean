/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import TauCeti.Analysis.Convex.StdSimplex.Dense
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Domination
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Map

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
* `MeasureTheory.tvDist_le_card_mul_of_forall_abs_sub_le`: on a finite type, the bound of the
  distance by the number of points times a bound on the differences of the point masses;
* `MeasureTheory.tvDist_sq_le_card_mul_sum_sq`: on a finite type, the Cauchy–Schwarz bound of the
  squared total variation distance by the cardinality times the squared ℓ² distance of the
  singleton masses;
* `MeasureTheory.sum_abs_sub_measureReal_sq_le`: on a finite type, the bound of the squared
  `ℓ¹` distance from a function `p` to the point masses of `ν` by the total mass of `ν` times the
  chi-squared sum `Σ_x ν {x} (p x / ν {x} - 1) ^ 2`, when `p` vanishes where `ν` does;
* `MeasureTheory.tvDist_sq_le_measureReal_univ_mul_sum_sq_div`: on a finite type, the bound of the
  squared total variation distance by the total mass of `ν` times the chi-squared sum
  `Σ_x (μ {x} - ν {x}) ^ 2 / ν {x}`, when `μ` charges no point of `ν`-mass zero;
* `MeasureTheory.tendsto_tvDist_of_tendsto_measureReal_singleton`: on a finite type, convergence
  of every singleton mass gives convergence in total variation;
* `MeasureTheory.tvDist_eq_two_mul_abs_measureReal_true`: on `Bool`, for measures of equal total
  mass, the distance is twice the difference of the masses at `true`;
* `MeasureTheory.tvDist_eq_two_mul_abs_measureReal_const_true`: the same on the maps from a type
  with one element to `Bool`, at the constant map `true`;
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
* `MeasureTheory.Measure.exists_rat_tvDist_lt`: on a finite type, every probability measure is
  within any `ε > 0` of a probability measure whose singleton masses are positive rational numbers;
* `MeasureTheory.tvDist_eq_two_mul_measureReal_sub_of_forall_singleton_le`: on a countable type, if
  the finite measures `μ` and `ν` have the same total mass, `μ` has the larger mass at the points of
  `s` and `ν` at the points outside `s`, then the distance is `2 (μ s - ν s)`;
* `MeasureTheory.tvDist_eq_two_mul_sum_measureReal_sub_of_forall_singleton_le`: the same for a
  finite set `s`, with the distance written as `2 ∑ x ∈ s, (μ {x} - ν {x})`;
* `MeasureTheory.tvDist_eq_measureReal_univ_add_sub_two_mul_tsum_min`: on a countable type, the
  distance is the sum of the total masses minus twice the overlap `∑' x, min (μ {x}) (ν {x})`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Proposition 4.2 and Remark 4.3, p. 48.
-/

public section

open scoped ENNReal Topology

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

/-- For a finite measure on `ℕ`, the masses of the points `k + m` add up to at most the mass of
`Set.Ici m`. This bounds the tail of the singleton series of `tvDist_eq_tsum_abs_singleton`. -/
theorem tsum_measureReal_singleton_add_le (μ : Measure ℕ) [IsFiniteMeasure μ] (m : ℕ) :
    ∑' k, μ.real {k + m} ≤ μ.real (Set.Ici m) := by
  refine Real.tsum_le_of_sum_range_le (fun _ => measureReal_nonneg) fun n => ?_
  calc ∑ k ∈ Finset.range n, μ.real {k + m}
      = μ.real ↑((Finset.range n).map (addRightEmbedding m)) := by
        rw [← sum_measureReal_singleton, Finset.sum_map]
        simp only [addRightEmbedding_apply]
    _ ≤ μ.real (Set.Ici m) := by
        refine measureReal_mono fun x hx => ?_
        obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
        simp

/-- On a finite type, if the real point masses of two measures differ by at most `δ`, their real
total variation distance is at most `δ` times the number of points. Finiteness of the measures is
not needed, since the real distance is `0` if one of them is infinite. -/
theorem tvDist_le_card_mul_of_forall_abs_sub_le {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] {μ ν : Measure α} {δ : ℝ}
    (h : ∀ x, |μ.real {x} - ν.real {x}| ≤ δ) : tvDist μ ν ≤ Fintype.card α * δ := by
  have hsum : ∑ x, |μ.real {x} - ν.real {x}| ≤ Fintype.card α * δ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ δ fun x _ ↦ h x
  by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨_, _⟩ := hfin
    rwa [tvDist_eq_tsum_abs_singleton, tsum_fintype]
  · rw [tvDist, etvDist_of_not_isFiniteMeasure hfin, ENNReal.toReal_top]
    exact (Finset.sum_nonneg fun x _ ↦ abs_nonneg _).trans hsum

/-- On a finite type, the squared total variation distance is at most the cardinality times the
sum of the squared differences of singleton masses, by the Cauchy–Schwarz inequality applied to
`tvDist_eq_tsum_abs_singleton`. -/
theorem tvDist_sq_le_card_mul_sum_sq {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν ^ 2 ≤ Fintype.card α * ∑ x, (μ.real {x} - ν.real {x}) ^ 2 := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun x => |μ.real {x} - ν.real {x}|)

/-- On a finite type, if a real function `p` vanishes at every point of `ν`-mass zero, the square of
its `ℓ¹` distance `Σ_x |p x - ν {x}|` to the point masses of `ν` is at most the total mass of `ν`
times the chi-squared sum `Σ_x ν {x} (p x / ν {x} - 1) ^ 2`, by the Cauchy–Schwarz inequality. -/
theorem sum_abs_sub_measureReal_sq_le {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsFiniteMeasure ν] {p : α → ℝ}
    (hp : ∀ x, ν.real {x} = 0 → p x = 0) :
    (∑ x, |p x - ν.real {x}|) ^ 2 ≤
      ν.real Set.univ * ∑ x, ν.real {x} * (p x / ν.real {x} - 1) ^ 2 := by
  rw [← Finset.coe_univ, ← sum_measureReal_singleton]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => measureReal_nonneg)
    (fun _ _ => mul_nonneg measureReal_nonneg (sq_nonneg _)) fun x _ => le_of_eq ?_
  rw [sq_abs]
  rcases eq_or_ne (ν.real {x}) 0 with hx | hx
  · simp [hx, hp x hx]
  · field_simp

/-- On a finite type, if `μ` charges no point of `ν`-mass zero, the squared total variation
distance is at most the total mass of `ν` times the chi-squared sum
`Σ_x (μ {x} - ν {x}) ^ 2 / ν {x}`. -/
theorem tvDist_sq_le_measureReal_univ_mul_sum_sq_div {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : ∀ x, ν {x} = 0 → μ {x} = 0) :
    tvDist μ ν ^ 2 ≤ ν.real Set.univ * ∑ x, (μ.real {x} - ν.real {x}) ^ 2 / ν.real {x} := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
  refine (sum_abs_sub_measureReal_sq_le ν fun x hx =>
    (measureReal_eq_zero_iff).2 (hμν x ((measureReal_eq_zero_iff).1 hx))).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases eq_or_ne (ν.real {x}) 0 with hx | hx
  · simp [hx]
  · field_simp

section

open Filter

/-- **Discrete Scheffé lemma.** On a countable space, convergence of the singleton masses
and of the total mass gives convergence in total variation. For nonfinite inputs the
statement uses Mathlib's convention that the real distance is zero. -/
theorem tendsto_tvDist_of_tendsto_measureReal_singleton_of_tendsto_measureReal_univ {α ι : Type*}
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {l : Filter ι} {ν : ι → Measure α} {μ : Measure α}
    (hpt : ∀ x, Tendsto (fun i => (ν i).real {x}) l (𝓝 (μ.real {x})))
    (huniv : Tendsto (fun i => (ν i).real Set.univ) l (𝓝 (μ.real Set.univ))) :
    Tendsto (fun i => tvDist (ν i) μ) l (𝓝 0) := by
  classical
  by_cases hμ : IsFiniteMeasure μ
  · -- Replace nonfinite inputs by the limit without changing their real distance to it.
    let ρ (i : ι) := if IsFiniteMeasure (ν i) then ν i else μ
    have hρ (i : ι) : IsFiniteMeasure (ρ i) := by
      unfold ρ
      split <;> assumption
    have hf (x : α) : Tendsto (fun i ↦ (ρ i).real {x}) l (𝓝 (μ.real {x})) := by
      simpa only [ρ, apply_ite (fun m : Measure α ↦ m.real {x})] using
        (hpt x).if' (p := fun i ↦ IsFiniteMeasure (ν i)) tendsto_const_nhds
    have hs : Tendsto (fun i ↦ ∑' x, (ρ i).real {x}) l (𝓝 (∑' x, μ.real {x})) := by
      simp_rw [(hasSum_measureReal_singleton _).tsum_eq]
      simpa only [ρ, apply_ite (fun m : Measure α ↦ m.real Set.univ)] using
        huniv.if' (p := fun i ↦ IsFiniteMeasure (ν i)) tendsto_const_nhds
    have h := TauCeti.tendsto_tsum_norm_sub_of_tendsto_tsum
      (fun i ↦ (hasSum_measureReal_singleton (ρ i)).summable)
      (hasSum_measureReal_singleton μ).summable (fun _ _ ↦ measureReal_nonneg) hf hs
    simp_rw [Real.norm_eq_abs, ← tvDist_eq_tsum_abs_singleton] at h
    refine h.congr fun i ↦ ?_
    by_cases hi : IsFiniteMeasure (ν i)
    · simp [ρ, hi]
    · simp [ρ, hi, tvDist_of_not_isFiniteMeasure_left hi]
  · simpa only [tvDist_of_not_isFiniteMeasure_right hμ] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := l))

/-- **Sharpness check (total-mass convergence is necessary in discrete Scheffé).** The Dirac
measures `Measure.dirac n` converge pointwise on every singleton to the zero measure `0`, yet
`tvDist (Measure.dirac n) 0 = 1` does not tend to `0`. -/
example :
    (∀ x : ℕ, Tendsto (fun n : ℕ => (Measure.dirac n).real {x}) atTop
      (𝓝 ((0 : Measure ℕ).real {x}))) ∧
    ¬ Tendsto (fun n : ℕ => tvDist (Measure.dirac n) (0 : Measure ℕ)) atTop (𝓝 0) := by
  constructor
  · intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop x] with n hn
    simp [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton x), hn.ne']
  · have htv (n : ℕ) : tvDist (Measure.dirac n) (0 : Measure ℕ) = 1 := by
      rw [tvDist_eq_tsum_abs_singleton, tsum_eq_single n]
      · simp [measureReal_def]
      · intro x hx
        simp [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton x), hx]
    simp_rw [htv]
    intro h
    have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
    norm_num at h01

end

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

/-- On the maps from a type with one element to `Bool`, the total variation distance between two
finite measures of the same total mass (e.g. two probability measures) is twice the absolute
difference of their masses at the constant map `true`. -/
theorem tvDist_eq_two_mul_abs_measureReal_const_true {ι : Type*} [Unique ι]
    {μ ν : Measure (ι → Bool)} [IsFiniteMeasure μ] (h : μ Set.univ = ν Set.univ) :
    tvDist μ ν = 2 * |μ.real {fun _ ↦ true} - ν.real {fun _ ↦ true}| := by
  let e := MeasurableEquiv.funUnique ι Bool
  have hsingle (ρ : Measure (ι → Bool)) : (ρ.map e).real {true} = ρ.real {fun _ ↦ true} := by
    rw [map_measureReal_apply e.measurable (measurableSet_singleton _)]
    congr 1
    ext v
    simp [e, funext_iff, Unique.forall_iff]
  have hmap : μ.map e Set.univ = ν.map e Set.univ := by
    simp only [e.map_apply, Set.preimage_univ, h]
  rw [← e.tvDist_map, tvDist_eq_two_mul_abs_measureReal_true hmap, hsingle, hsingle]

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

omit [MeasurableSingletonClass α] in
/-- **Total variation from a pointwise minorization.** On a countable type, if the probability
measure `μ` dominates `(1 - s) • ν` at every point, then half the total variation distance between
`μ` and the probability measure `ν` is at most `s`. The hypothesis forces `0 ≤ s`. -/
theorem tvDist_div_two_le_of_forall_one_sub_mul_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℝ} (h : ∀ x, (1 - s) * ν.real {x} ≤ μ.real {x}) :
    tvDist μ ν / 2 ≤ s := tvDist_div_two_le_of_smul_le <|
  Measure.ofReal_smul_le_of_forall_mul_measureReal_le (fun _ ↦ measure_ne_top _ _) h

/-- On a countable type, let `μ` and `ν` be finite measures of the same total mass, and let `s` be a
set with `ν {x} ≤ μ {x}` at every point of `s` and `μ {x} ≤ ν {x}` at every point outside `s`. Then
the total variation distance is twice the difference of the masses of `s`. -/
theorem tvDist_eq_two_mul_measureReal_sub_of_forall_singleton_le [IsFiniteMeasure μ]
    (h : μ Set.univ = ν Set.univ) {s : Set α} (hs : ∀ x ∈ s, ν.real {x} ≤ μ.real {x})
    (hsc : ∀ x ∉ s, μ.real {x} ≤ ν.real {x}) :
    tvDist μ ν = 2 * (μ.real s - ν.real s) := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ Set.univ⟩
  have key {ρ τ : Measure α} [IsFiniteMeasure ρ] [IsFiniteMeasure τ] {t : Set α}
      (ht : ∀ x ∈ t, ρ.real {x} ≤ τ.real {x}) : ρ.restrict t ≤ τ.restrict t := by
    refine Measure.le_iff_singleton.2 fun x ↦ ?_
    by_cases hx : x ∈ t
    · have hx' : ({x} : Set α) ⊆ t := Set.singleton_subset_iff.2 hx
      rw [Measure.restrict_eq_self _ hx', Measure.restrict_eq_self _ hx']
      exact (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 (ht x hx)
    · simp [hx]
  -- `s` is a Hahn decomposition set for `ν` and `μ`, and such a set attains half the distance.
  have hH : IsHahnDecomposition ν μ s := ⟨s.to_countable.measurableSet, key hs, key hsc⟩
  rw [tvDist_comm, ← mul_div_cancel₀ (tvDist ν μ) two_ne_zero,
    hH.measureReal_sub_eq_tvDist_div_two h.symm]

/-- The finite-set form of
`MeasureTheory.tvDist_eq_two_mul_measureReal_sub_of_forall_singleton_le`: on a countable type, let
`μ` and `ν` be finite measures of the same total mass, and let `s` be a finite set with
`ν {x} ≤ μ {x}` at every point of `s` and `μ {x} ≤ ν {x}` at every point outside `s`. Then the total
variation distance is twice the sum over `s` of the differences of the point masses. -/
theorem tvDist_eq_two_mul_sum_measureReal_sub_of_forall_singleton_le [IsFiniteMeasure μ]
    (h : μ Set.univ = ν Set.univ) {s : Finset α} (hs : ∀ x ∈ s, ν.real {x} ≤ μ.real {x})
    (hsc : ∀ x ∉ s, μ.real {x} ≤ ν.real {x}) :
    tvDist μ ν = 2 * ∑ x ∈ s, (μ.real {x} - ν.real {x}) := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ Set.univ⟩
  rw [tvDist_eq_two_mul_measureReal_sub_of_forall_singleton_le h (s := s) hs hsc,
    ← sum_measureReal_singleton, ← sum_measureReal_singleton, Finset.sum_sub_distrib]

/-- **Total variation and overlap on a countable space.** For two finite measures on a countable
type with measurable singletons, the total variation distance is the sum of the two total masses
minus twice the overlap `∑' x, min (μ {x}) (ν {x})` of their point masses. No equality of the
total masses is needed. For probability measures it reads
`tvDist μ ν / 2 = 1 - ∑' x, min (μ {x}) (ν {x})`, the case of the counting measure in Scheffé's
identity `integral_min_rnDeriv_eq_one_sub_tvDist_div_two`. -/
theorem tvDist_eq_measureReal_univ_add_sub_two_mul_tsum_min [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    tvDist μ ν = μ.real Set.univ + ν.real Set.univ - 2 * ∑' x, min (μ.real {x}) (ν.real {x}) := by
  -- Pointwise, `2 min a b = a + b - |a - b|`; sum this over the points.
  have h := ((hasSum_measureReal_singleton μ).add (hasSum_measureReal_singleton ν)).sub
    (summable_abs_measureReal_singleton_sub (μ := μ) (ν := ν)).hasSum
  have hmin (a b : ℝ) : a + b - |a - b| = 2 * min a b := by
    rw [abs_sub_comm, ← two_nsmul_inf_eq_add_sub_abs_sub, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [hmin] at h
  rw [tvDist_eq_tsum_abs_singleton, ← tsum_mul_left, h.tsum_eq]
  ring

end Overlap

section RationalWeights

variable {α : Type*} [MeasurableSpace α]

/-- On a finite type, the sum of the Dirac masses with positive rational weights gives every point
a positive rational mass, whether or not points are measurable. -/
private theorem Measure.exists_rat_measureReal_singleton_sum_smul_dirac [Fintype α] {w : α → ℚ}
    (hw : ∀ x, 0 < w x) (x : α) :
    ∃ q : ℚ, 0 < q ∧ (∑ y, ENNReal.ofReal (w y) • dirac y : Measure α).real {x} = q := by
  have hw' (y : α) : (0 : ℝ) ≤ w y := by exact_mod_cast (hw y).le
  -- The mass that `dirac y` gives to `{x}` is `0` or `1`, whether or not `{x}` is measurable.
  choose b hb using fun y ↦ show ∃ b : ℚ, 0 ≤ b ∧ (dirac y {x}).toReal = b by
    rcases dirac_apply_eq_zero_or_one (a := y) (s := {x}) with h | h
    exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]
  have hbx : b x = 1 := by
    rw [← Rat.cast_inj (α := ℝ), ← (hb x).2, dirac_apply_of_mem (Set.mem_singleton x)]
    simp
  refine ⟨∑ y, w y * b y, Finset.sum_pos' (fun y _ ↦ mul_nonneg (hw y).le (hb y).1)
    ⟨x, Finset.mem_univ x, by simp [hbx, hw x]⟩, ?_⟩
  rw [measureReal_def, FunLike.coe_sum, Finset.sum_apply, ENNReal.toReal_sum fun y _ ↦ by
    simp [ENNReal.mul_eq_top]]
  simp [hb, hw', -dirac_apply]

/-- **Positive rational weights.** On a finite type, every probability measure is approximated in
total variation by probability measures giving every point a positive rational mass, including the
points of mass `0`. Any σ-algebra is allowed; if `{x}` is not measurable, its mass is the outer
one. -/
theorem Measure.exists_rat_tvDist_lt [Finite α] (μ : Measure α) [IsProbabilityMeasure μ] {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ν : Measure α, IsProbabilityMeasure ν ∧ (∀ x, ∃ q : ℚ, 0 < q ∧ ν.real {x} = q) ∧
      tvDist μ ν < ε := by
  have := Fintype.ofFinite α
  obtain ⟨c, hc⟩ := μ.exists_eq_sum_smul_dirac
  rw [Measure.sum_fintype] at hc
  have hc1 : ∑ x, c x = 1 := by simpa using (congrArg (· Set.univ) hc).symm
  have hctop (x : α) : c x ≠ ∞ :=
    ENNReal.sum_ne_top.1 (hc1 ▸ ENNReal.one_ne_top) x (Finset.mem_univ x)
  have hsum : ∑ x, (c x).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun x _ ↦ hctop x, hc1, ENNReal.toReal_one]
  -- Positive rational weights are dense in the simplex, so some of them lose less than the
  -- proportion `ε / 4` of each nonzero mass.
  obtain ⟨w, hw0, hw1, hw⟩ : ∃ w : α → ℚ, (∀ x, 0 < w x) ∧ ∑ x, w x = 1 ∧
      ∀ x, (1 - ε / 4) * (c x).toReal ≤ w x := by
    have hnear : ∀ᶠ p : α → ℝ in 𝓝 fun x ↦ (c x).toReal,
        ∀ x, 0 < (c x).toReal → (1 - ε / 4) * (c x).toReal < p x :=
      Filter.eventually_all.2 fun x ↦ Filter.eventually_imp_distrib_left.2 fun hx ↦
        (continuous_apply x).continuousAt.eventually_const_lt (by nlinarith)
    obtain ⟨_, ⟨k, hk, rfl⟩, hkc⟩ := ((mem_closure_iff_frequently.1 <|
      TauCeti.stdSimplex_subset_closure_natCast_div_sum α <|
        Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.2
          ⟨fun x ↦ ENNReal.toReal_nonneg, hsum⟩).and_eventually hnear).exists
    have : Nonempty α :=
      Finset.univ_nonempty_iff.1 (Finset.nonempty_of_sum_ne_zero (hsum.trans_ne one_ne_zero))
    obtain ⟨hw0, hw1⟩ := TauCeti.mem_openStdSimplex_iff_sum_eq_one.1
      (TauCeti.natCast_div_sum_mem_openStdSimplex (R := ℚ) hk)
    refine ⟨_, hw0, hw1, fun x ↦ ?_⟩
    rcases ENNReal.toReal_nonneg.eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact_mod_cast (hw0 x).le
    · simpa using (hkc x h).le
  have hw0' (x : α) : (0 : ℝ) ≤ w x := by exact_mod_cast (hw0 x).le
  let ν : Measure α := ∑ x, ENNReal.ofReal (w x) • dirac x
  have hν : IsProbabilityMeasure ν := by
    have h1 : ∑ x, (w x : ℝ) = 1 := by exact_mod_cast hw1
    simpa only [ν, Measure.sum_fintype, id] using
      HasSum.isProbabilityMeasure_sum_dirac (d := id) hw0' (h1 ▸ hasSum_fintype _)
  have hle : ENNReal.ofReal (1 - ε / 4) • μ ≤ ν := by
    rw [hc, Finset.smul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [smul_smul, ← ENNReal.ofReal_toReal (hctop x), ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
    gcongr
    exact hw x
  refine ⟨ν, hν, exists_rat_measureReal_singleton_sum_smul_dirac hw0, ?_⟩
  rw [tvDist_comm]
  linarith [tvDist_div_two_le_of_smul_le hle]

end RationalWeights

end MeasureTheory
