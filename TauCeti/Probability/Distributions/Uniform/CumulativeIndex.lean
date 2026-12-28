/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Drawing from finitely many weights with one uniform level

Let `ι` be a nonempty finite linear order and `p : ι → ℝ` a family of weights. For a level `t`,
`cumulativeIndex p t` is the least index `i` whose cumulative weight `∑ j ≤ i, p j` exceeds `t`,
and the greatest index if there is none. For nonnegative weights and a level in
`[0, ∑ i, p i)`, it is `i` exactly when `t` lies in the interval
`[∑ j < i, p j, ∑ j ≤ i, p j)`, of length `p i`. So if the weights sum to `1` and the level is
uniform on `(0, 1]`, the index `i` is drawn with probability `p i`: this is inverse transform
sampling for a law on finitely many points, the standard way to draw from it with a single uniform
variable.

## Main definitions

* `TauCeti.Probability.cumulativeIndex p t`: the least index whose cumulative weight exceeds `t`.

## Main results

* `TauCeti.Probability.cumulativeIndex_eq_iff'`: the value of the index at any level.
* `TauCeti.Probability.cumulativeIndex_eq_iff`: for nonnegative weights and a level in
  `[0, ∑ i, p i)`, the index is `i` exactly on `[∑ j < i, p j, ∑ j ≤ i, p j)`.
* `TauCeti.Probability.measurable_cumulativeIndex`: the index is a measurable function of the
  level.
* `TauCeti.Probability.uniformMeasure_cumulativeIndex`: for nonnegative weights summing to `1`, a
  uniform level gives the index `i` with probability `p i`.

## References

* L. Devroye, *Non-Uniform Random Variate Generation*, Springer, 1986, Chapter III, §2 (the
  inversion method for discrete laws).
-/

public section

noncomputable section

open MeasureTheory Finset

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

/-- The least index `i` whose cumulative weight `∑ j ≤ i, p j` exceeds the level `t`, and the
greatest index if no cumulative weight exceeds `t`. -/
def cumulativeIndex (p : ι → ℝ) (t : ℝ) : ι :=
  if h : ∃ i, t < ∑ j with j ≤ i, p j then
    ({i | t < ∑ j with j ≤ i, p j} : Finset ι).min' ⟨h.choose, by simpa using h.choose_spec⟩
  else univ.max' univ_nonempty

/-- The least index whose cumulative weight exceeds `t` is `i` exactly when the cumulative weight
up to `i` exceeds `t` and no smaller index has this property, or when no cumulative weight exceeds
`t` and `i` is the greatest index. -/
theorem cumulativeIndex_eq_iff' {p : ι → ℝ} {t : ℝ} {i : ι} :
    cumulativeIndex p t = i ↔
      (t < ∑ j with j ≤ i, p j ∧ ∀ k < i, ∑ j with j ≤ k, p j ≤ t) ∨
        ((∀ k, ∑ j with j ≤ k, p j ≤ t) ∧ i = univ.max' univ_nonempty) := by
  rw [cumulativeIndex]
  split_ifs with h
  · obtain ⟨k₀, hk₀⟩ := h
    have hnot : ¬ ∀ k, ∑ j with j ≤ k, p j ≤ t := fun hle => (hle k₀).not_gt hk₀
    simp only [hnot, false_and, or_false]
    constructor
    · rintro rfl
      refine ⟨(mem_filter.1 (min'_mem ({i | t < ∑ j with j ≤ i, p j} : Finset ι) _)).2,
        fun k hk => le_of_not_gt fun htk => ?_⟩
      exact (min'_le _ k (by simpa using htk)).not_gt hk
    · rintro ⟨hi, hlt⟩
      refine le_antisymm (min'_le _ i (by simpa using hi)) (le_min' _ _ _ fun k hk => ?_)
      exact le_of_not_gt fun hki => (by simpa using hk : t < _).not_ge (hlt k hki)
  · simp only [not_exists, not_lt] at h
    simp only [h, implies_true, true_and]
    exact ⟨fun h' => Or.inr h'.symm,
      fun h' => h'.elim (fun h'' => ((h i).not_gt h''.1).elim) Eq.symm⟩

/-- **The interval of an index.** For nonnegative weights and a level `t ∈ [0, ∑ i, p i)`, the
least index whose cumulative weight exceeds `t` is `i` exactly when
`∑ j < i, p j ≤ t < ∑ j ≤ i, p j`. -/
theorem cumulativeIndex_eq_iff {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {t : ℝ}
    (ht : t ∈ Set.Ico 0 (∑ i, p i)) {i : ι} :
    cumulativeIndex p t = i ↔ t ∈ Set.Ico (∑ j with j < i, p j) (∑ j with j ≤ i, p j) := by
  -- Every index `k < i` has cumulative weight at most the weight strictly before `i`.
  have hmono (k : ι) (hk : k < i) : ∑ j with j ≤ k, p j ≤ ∑ j with j < i, p j :=
    sum_le_sum_of_subset_of_nonneg (fun j => by simpa using fun hj => hj.trans_lt hk)
      fun j _ _ => hp j
  rw [cumulativeIndex_eq_iff', Set.mem_Ico]
  constructor
  · rintro (⟨hi, hlt⟩ | ⟨hle, -⟩)
    · refine ⟨?_, hi⟩
      -- The weight strictly before `i` is the cumulative weight of the predecessor of `i`.
      rcases ({j | j < i} : Finset ι).eq_empty_or_nonempty with hemp | hne
      · simp [hemp, ht.1]
      · have hk : ({j | j < i} : Finset ι).max' hne < i := (mem_filter.1 (max'_mem _ hne)).2
        have hset : ({j | j ≤ ({j | j < i} : Finset ι).max' hne} : Finset ι) =
            ({j | j < i} : Finset ι) := by
          ext j
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun hj => hj.trans_lt hk, fun hj => le_max' _ j (by simpa using hj)⟩
        simpa [hset] using hlt _ hk
    · have htop : ∑ j with j ≤ univ.max' univ_nonempty, p j = ∑ j, p j := by
        rw [filter_true_of_mem fun j _ => le_max' _ j (mem_univ j)]
      exact ((hle _).trans_lt (htop ▸ ht.2)).false.elim
  · rintro ⟨hlo, hhi⟩
    exact Or.inl ⟨hhi, fun k hk => (hmono k hk).trans hlo⟩

/-- The least index whose cumulative weight exceeds the level is a measurable function of the
level. -/
@[fun_prop]
theorem measurable_cumulativeIndex [MeasurableSpace ι] (p : ι → ℝ) :
    Measurable (cumulativeIndex p) := by
  refine measurable_to_countable' fun i => ?_
  have hset : cumulativeIndex p ⁻¹' {i} =
      (Set.Iio (∑ j with j ≤ i, p j) ∩ ⋂ k, ⋂ (_ : k < i), Set.Ici (∑ j with j ≤ k, p j)) ∪
        ((⋂ k, Set.Ici (∑ j with j ≤ k, p j)) ∩ {_t | i = univ.max' univ_nonempty}) := by
    ext t
    simpa using cumulativeIndex_eq_iff' (p := p) (t := t) (i := i)
  rw [hset]
  exact (measurableSet_Iio.inter (MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => measurableSet_Ici)).union
      ((MeasurableSet.iInter fun k => measurableSet_Ici).inter (.const _))

/-- **Inverse transform sampling for finitely many weights.** For nonnegative weights summing to
`1`, a level drawn uniformly from `(0, 1]` gives the index `i` with probability `p i`. -/
theorem uniformMeasure_cumulativeIndex {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (i : ι) : uniformMeasure 0 1 {t | cumulativeIndex p t = i} = ENNReal.ofReal (p i) := by
  have hle : ∑ j with j ≤ i, p j ≤ 1 :=
    hsum ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => hp j
  have hlo : 0 ≤ ∑ j with j < i, p j := sum_nonneg fun j _ => hp j
  have hsplit : ∑ j with j ≤ i, p j = ∑ j with j < i, p j + p i := by
    rw [show ({j | j ≤ i} : Finset ι) = insert i ({j | j < i} : Finset ι) by
      ext j; simp [le_iff_lt_or_eq, or_comm], sum_insert (by simp), add_comm]
  -- On the levels in `[0, 1)` the index is `i` exactly on an interval of length `p i`.
  have hset : {t | cumulativeIndex p t = i} ∩ Set.Ico 0 1 =
      Set.Ico (∑ j with j < i, p j) (∑ j with j ≤ i, p j) := by
    ext t
    constructor
    · rintro ⟨hti, ht⟩
      exact (cumulativeIndex_eq_iff hp (hsum ▸ ht)).1 hti
    · intro ht
      have ht' : t ∈ Set.Ico (0 : ℝ) 1 := ⟨hlo.trans ht.1, ht.2.trans_le hle⟩
      exact ⟨(cumulativeIndex_eq_iff hp (hsum ▸ ht')).2 ht, ht'⟩
  rw [uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    measure_congr (Filter.EventuallyEqSet.rfl.inter Ico_ae_eq_Ioc.symm), hset,
    Real.volume_Ico, hsplit, add_sub_cancel_left]

end TauCeti.Probability
