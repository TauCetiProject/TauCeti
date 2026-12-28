/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OptimalStopping.Secretary.RelativeRanks
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.OrderStatistic.Ranks
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import Mathlib.Probability.HasLaw
import TauCeti.Probability.Independence.Basic

/-!
# The relative ranks of independent, identically distributed qualities

Candidates `0, 1, 2, …` arrive one at a time with qualities `X 0, X 1, …` in a linear order,
larger being better. `TauCeti.countAbove X s i ω` is the number of `j ∈ s` whose quality `X j ω`
exceeds `X i ω`. For `s = {0, …, i - 1}` it is the relative rank of candidate `i`, the number of
earlier candidates better than it. For any sequence of qualities, the last candidate of
relative rank zero among the first `n` is the last occurrence of the maximum when `n > 0`.

If `X 0, …, X (n - 1)` are independent and identically distributed and their common law has no
atoms, the relative ranks `countAbove X {0, …, i - 1} i`, `i < n`, are independent and the `i`-th
is uniform on `{0, …, i}`; that is, they satisfy `TauCeti.IsRelativeRanks`, the hypothesis of the
classical secretary problem. This is how qualities without ties feed into that problem.

The proof goes through the full ranks of the sample. Almost surely the observations are distinct,
and then their ranks are `σ + 1` for a permutation `σ` of `Fin n`, each `σ` with probability
`(n!)⁻¹` (`MeasureTheory.Measure.measure_rank_eq_perm`). The relative ranks of the sample are
those of `σ`, and every vector `r` with `r i ≤ i` is the vector of relative ranks of exactly one
permutation (`TauCeti.existsUnique_perm_card_filter_Iio_lt_eq`). So the vector of relative ranks is
uniform on those `n!` vectors (`MeasureTheory.Measure.measure_card_filter_Iio_lt_eq`), which is the
product of the uniform laws on `{0, …, i}`.

## Main definitions

* `TauCeti.countAbove X s i ω`: the number of `j ∈ s` with `X i ω < X j ω`.

## Main results

* `TauCeti.countAbove_range_eq_card` expresses a relative rank as a count over `Fin n`.
* `TauCeti.measurable_countAbove`: `countAbove X s i` is measurable when the qualities are.
* `TauCeti.countAbove_lt_countAbove_iff`: over a set containing `i`, fewer indices are above
  `X i ω` than above `X j ω` exactly when `X j ω < X i ω`; `TauCeti.countAbove_le_countAbove_iff` is
  the non-strict version, over a set containing `j`.
* `TauCeti.countAbove_eq_zero_iff`, `TauCeti.countAbove_eq_card_sub_one_iff`: no index of `s` is
  above `X i ω` exactly when `X i ω` is a greatest value on `s`; if the values are distinct and
  `i ∈ s`, all the other indices are above it exactly when it is the least.
* `TauCeti.ae_injOn_Iio_of_identDistrib`: i.i.d. qualities without atoms are almost surely distinct.
* `TauCeti.secretaryReward_countAbove_eq_one_iff` characterizes the winner as the last
  candidate of maximal quality, even in the presence of ties.
* `TauCeti.measure_forall_countAbove_eq`: for i.i.d. qualities without atoms, the relative ranks
  of the first `n` candidates take each vector `r` with `r i ≤ i` with probability `(n!)⁻¹`.
* `TauCeti.isRelativeRanks_countAbove`: the relative ranks are independent and the `i`-th is
  uniform on `{0, …, i}`.

## References

* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2, §2.1, p. 2.2, and §2.2,
  p. 2.4: the relative ranks of a uniformly random order are independent and uniform.
-/

public section

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal

namespace TauCeti

variable {Ω α : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder α]

/-- The number of indices `j ∈ s` whose value `X j ω` is larger than `X i ω`. For
`s = {0, …, i - 1}` this is the relative rank of candidate `i` (`0` means relatively best); for
`s = {0, …, n - 1}` it is the number of candidates better than `i`. -/
noncomputable def countAbove (X : ℕ → Ω → α) (s : Finset ℕ) (i : ℕ) (ω : Ω) : ℕ :=
  #{j ∈ s | X i ω < X j ω}

/-- `countAbove X s i ω` counts the `j ∈ s` with `X i ω < X j ω`. -/
theorem countAbove_def (X : ℕ → Ω → α) (s : Finset ℕ) (i : ℕ) (ω : Ω) :
    countAbove X s i ω = #{j ∈ s | X i ω < X j ω} :=
  (rfl)

/-- No index of the empty set is above `X i ω`. -/
@[simp]
theorem countAbove_empty (X : ℕ → Ω → α) (i : ℕ) (ω : Ω) : countAbove X ∅ i ω = 0 := by
  simp [countAbove_def]

/-- Adding a new index `j` to `s` raises `countAbove X s i ω` by one exactly when
`X i ω < X j ω`. -/
@[simp]
theorem countAbove_insert (X : ℕ → Ω → α) {s : Finset ℕ} {j : ℕ} (hj : j ∉ s) (i : ℕ) (ω : Ω) :
    countAbove X (insert j s) i ω = countAbove X s i ω + if X i ω < X j ω then 1 else 0 := by
  rw [countAbove_def, countAbove_def, filter_insert]
  split_ifs with h
  · exact card_insert_of_notMem fun hj' ↦ hj (mem_filter.1 hj').1
  · rfl

/-- `countAbove X s i ω = 0` exactly when no `X j ω` with `j ∈ s` exceeds `X i ω`; for
`s = {0, …, i - 1}` this says that candidate `i` is relatively best. -/
theorem countAbove_eq_zero_iff {X : ℕ → Ω → α} {s : Finset ℕ} {i : ℕ} {ω : Ω} :
    countAbove X s i ω = 0 ↔ ∀ j ∈ s, X j ω ≤ X i ω := by
  simp [countAbove_def, filter_eq_empty_iff]

/-- Comparing the counts of two indices over the same set `s ∋ i` compares their values: fewer
indices of `s` are above `X i ω` than above `X j ω` exactly when `X j ω < X i ω`. -/
theorem countAbove_lt_countAbove_iff {X : ℕ → Ω → α} {s : Finset ℕ} {i j : ℕ} {ω : Ω}
    (hi : i ∈ s) : countAbove X s i ω < countAbove X s j ω ↔ X j ω < X i ω := by
  simp only [countAbove_def]
  refine ⟨fun h ↦ not_le.1 fun hij ↦ h.not_ge ?_, fun h ↦ card_lt_card ?_⟩
  · exact card_le_card (monotone_filter_right _ fun k _ hk ↦ hij.trans_lt hk)
  · rw [Finset.ssubset_iff_of_subset (monotone_filter_right _ fun k _ hk ↦ h.trans hk)]
    exact ⟨i, by simp [hi, h], by simp⟩

/-- Comparing the counts of two indices over the same set `s ∋ j` compares their values: at most as
many indices of `s` are above `X i ω` as above `X j ω` exactly when `X j ω ≤ X i ω`. -/
theorem countAbove_le_countAbove_iff {X : ℕ → Ω → α} {s : Finset ℕ} {i j : ℕ} {ω : Ω}
    (hj : j ∈ s) : countAbove X s i ω ≤ countAbove X s j ω ↔ X j ω ≤ X i ω := by
  rw [← not_lt, countAbove_lt_countAbove_iff hj, not_lt]

/-- If the values `X j ω`, `j ∈ s`, are pairwise distinct and `i ∈ s`, then all the other indices of
`s` are above `X i ω` exactly when `X i ω` is the least of these values. -/
theorem countAbove_eq_card_sub_one_iff {X : ℕ → Ω → α} {s : Finset ℕ} {i : ℕ} {ω : Ω}
    (hinj : Set.InjOn (X · ω) s) (hi : i ∈ s) :
    countAbove X s i ω = #s - 1 ↔ ∀ j ∈ s, X i ω ≤ X j ω := by
  have hsub : {j ∈ s | X i ω < X j ω} ⊆ s.erase i := fun j hj ↦ by
    obtain ⟨hjs, hj⟩ := mem_filter.1 hj
    exact mem_erase.2 ⟨fun h ↦ (h ▸ hj).false, hjs⟩
  rw [countAbove_def, ← card_erase_of_mem hi]
  refine ⟨fun h j hj ↦ ?_, fun h ↦ congrArg card (hsub.antisymm fun j hj ↦ ?_)⟩
  · rcases eq_or_ne j i with rfl | hji
    · exact le_rfl
    · have hmem := mem_erase.2 ⟨hji, hj⟩
      rw [← eq_of_subset_of_card_le hsub h.ge] at hmem
      exact (mem_filter.1 hmem).2.le
  · obtain ⟨hji, hj⟩ := mem_erase.1 hj
    exact mem_filter.2 ⟨hj, (h j hj).lt_of_ne fun e ↦ hji (hinj hj hi e.symm)⟩

/-- The relative rank of candidate `i` is at most `i`. -/
theorem countAbove_range_le (X : ℕ → Ω → α) (i : ℕ) (ω : Ω) :
    countAbove X (range i) i ω ≤ i :=
  (card_filter_le _ _).trans (card_range i).le

/-- The relative rank of candidate `i < n`, read off the tuple of the first `n` qualities. -/
theorem countAbove_range_eq_card (X : ℕ → Ω → α) {n : ℕ} (i : Fin n) (ω : Ω) :
    countAbove X (range i) i ω = #{j ∈ Iio i | X i ω < X ((j : Fin n) : ℕ) ω} := by
  rw [countAbove_def, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, filter_map, card_map]
  simp only [Function.comp_def, Fin.valEmbedding_apply]

/-- Stopping at `i` earns one exactly when it is the last occurrence of the maximum among
the first `n` qualities. A tie with an earlier candidate is allowed, since only strictly
better candidates contribute to the relative rank. -/
theorem secretaryReward_countAbove_eq_one_iff (X : ℕ → Ω → α) {n i : ℕ} {ω : Ω} :
    secretaryReward n (fun j ↦ countAbove X (range j) j) i ω = 1 ↔
      i < n ∧ (∀ j < i, X j ω ≤ X i ω) ∧ ∀ j ∈ Ioo i n, X j ω < X i ω := by
  rw [secretaryReward_def, lastSuccessReward_apply_eq_one_iff]
  simp only [Set.mem_ofPred_eq, countAbove_eq_zero_iff, mem_range, mem_Ioo]
  refine and_congr_right fun _ ↦ and_congr_right fun hi ↦ ?_
  constructor
  · intro h j hj
    -- Each later candidate is beaten by an earlier one. Follow these comparisons back to
    -- the first `i + 1` candidates, all of whom are at most as good as candidate `i`.
    simp only [not_forall, not_le] at h
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      obtain ⟨k, hkj, hlt⟩ := h j hj
      apply hlt.trans_le
      rcases lt_trichotomy k i with hki | rfl | hik
      · exact hi k hki
      · exact le_rfl
      · exact (ih k hkj ⟨hik, hkj.trans hj.2⟩).le
  · exact fun h j hj hmax ↦ (h j hj).not_ge (hmax i hj.1)

section Measurable

variable [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α]
  [MeasurableSpace α] [OpensMeasurableSpace α]

/-- `countAbove X s i` is measurable when the qualities are. -/
theorem measurable_countAbove {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i)) (s : Finset ℕ)
    (i : ℕ) : Measurable (countAbove X s i) := by
  simp_rw [funext (countAbove_def X s i), card_filter]
  exact Finset.measurable_sum _ fun j _ ↦
    Measurable.ite (measurableSet_lt (hX i) (hX j)) measurable_const measurable_const

end Measurable

/-! ### The law of the relative ranks -/

section Law

variable [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α]
  [MeasurableSpace α] [OpensMeasurableSpace α] {n : ℕ}

variable {X : ℕ → Ω → α}

/-- If `X 0, …, X (n - 1)` are independent and identically distributed and their common law has no
atoms, then almost surely no two of them are equal. -/
theorem ae_injOn_Iio_of_identDistrib (hind : iIndepFun (fun i : Fin n ↦ X i) μ)
    (hid : ∀ i < n, IdentDistrib (X i) (X 0) μ μ) (hcont : ∀ x, μ {ω | X 0 ω = x} = 0) :
    ∀ᵐ ω ∂μ, Set.InjOn (X · ω) (Set.Iio n) := by
  have := hind.isProbabilityMeasure
  have hne : ∀ᵐ ω ∂μ, ∀ i j : Fin n, i ≠ j → X i ω ≠ X j ω := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      Filter.eventually_imp_distrib_left.2 fun hij ↦ ?_
    have : NullSingletonClass (μ.map (X j)) := ⟨fun x ↦ by
      rw [(hid j j.isLt).map_eq, Measure.map_apply_of_aemeasurable
        (hid j j.isLt).aemeasurable_snd (measurableSet_singleton x)]
      exact hcont x⟩
    have hindep : IndepFun (X i) (X j) μ := hind.indepFun hij
    exact hindep.ae_ne (hid i i.isLt).aemeasurable_fst (hid j j.isLt).aemeasurable_fst
  filter_upwards [hne] with ω hω i hi j hj hij
  by_contra h
  exact hω ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using h) hij

/-- **The law of the relative ranks.** If `X 0, …, X (n - 1)` are measurable, independent and
identically distributed, and the law of `X 0` has no atoms, then the relative ranks of the first
`n` candidates take each vector `r` with `r i ≤ i` for every `i` with probability `(n!)⁻¹`, and
other vectors with probability `0`. -/
theorem measure_forall_countAbove_eq (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun (fun i : Fin n ↦ X i) μ) (hid : ∀ i < n, IdentDistrib (X i) (X 0) μ μ)
    (hcont : ∀ x, μ {ω | X 0 ω = x} = 0) (r : Fin n → ℕ) :
    μ {ω | ∀ i : Fin n, countAbove X (range i) i ω = r i} =
      if ∀ i, r i ≤ i then ((n.factorial : ℝ≥0∞))⁻¹ else 0 := by
  have := hind.isProbabilityMeasure
  set P := μ.map (X 0)
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have : NullSingletonClass P := ⟨fun x ↦ by
    rw [Measure.map_apply (hX 0) (measurableSet_singleton x)]
    exact hcont x⟩
  have hY : Measurable fun ω (i : Fin n) ↦ X i ω := Measurable.of_eval fun i ↦ hX i
  have hmeas : MeasurableSet {y : Fin n → α | ∀ i, #{j ∈ Iio i | y i < y j} = r i} := by
    have : {y : Fin n → α | ∀ i, #{j ∈ Iio i | y i < y j} = r i} =
        (fun y i ↦ #{j ∈ Iio i | rank y i < rank y j}) ⁻¹' {r} := by
      ext y
      simp [funext_iff, rank_lt_rank_iff]
    rw [this]
    exact ((measurable_of_countable fun s : Fin n → ℕ ↦ fun i ↦ #{j ∈ Iio i | s i < s j}).comp
      measurable_ranks) (measurableSet_singleton r)
  have hlaw : HasLaw (fun ω (i : Fin n) ↦ X i ω) (Measure.pi fun _ ↦ P) μ :=
    hind.hasLaw_pi fun i ↦ ⟨(hX i).aemeasurable, (hid i i.isLt).map_eq⟩
  rw [← P.measure_card_filter_Iio_lt_eq r, ← hlaw.map_eq, Measure.map_apply hY hmeas]
  congr 1
  ext ω
  exact forall_congr' fun i ↦ by rw [countAbove_range_eq_card]

/-- **The relative ranks of i.i.d. qualities are independent and uniform.** If
`X 0, …, X (n - 1)` are measurable, independent and identically distributed, and the law of `X 0`
has no atoms, then the relative ranks `countAbove X {0, …, i - 1} i` are independent and the
`i`-th is uniform on `{0, …, i}`. -/
theorem isRelativeRanks_countAbove (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun (fun i : Fin n ↦ X i) μ) (hid : ∀ i < n, IdentDistrib (X i) (X 0) μ μ)
    (hcont : ∀ x, μ {ω | X 0 ω = x} = 0) :
    IsRelativeRanks μ n fun i ↦ countAbove X (range i) i := by
  classical
  have := hind.isProbabilityMeasure
  set R : Ω → Fin n → ℕ := fun ω i ↦ countAbove X (range i) i ω
  have hR : Measurable R := Measurable.of_eval fun i ↦ measurable_countAbove hX _ _
  -- The uniform law on `{0, …, i}`.
  set ν : Fin n → Measure ℕ := fun i ↦ uniformOn (range ((i : ℕ) + 1) : Set ℕ)
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    isProbabilityMeasure_uniformOn (finite_toSet _) (by simp)
  have hν (i : Fin n) (k : ℕ) : ν i {k} = if k ≤ i then ((i : ℝ≥0∞) + 1)⁻¹ else 0 := by
    simpa [ν, Nat.lt_succ_iff] using uniformOn_coe_finset_apply_singleton (range ((i : ℕ) + 1)) k
  -- The vector of relative ranks has law `Measure.pi ν`.
  have hlaw : μ.map R = Measure.pi ν := by
    refine Measure.ext_of_singleton fun r ↦ ?_
    rw [Measure.map_apply hR (measurableSet_singleton r), Measure.pi_singleton]
    have hpre : R ⁻¹' {r} = {ω | ∀ i : Fin n, countAbove X (range i) i ω = r i} := by
      ext ω
      simp [R, funext_iff]
    rw [hpre, measure_forall_countAbove_eq hX hind hid hcont r]
    simp only [hν]
    split_ifs with hr
    · rw [prod_ite_of_true fun i _ ↦ hr i, ← ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr
        (by simp), ← prod_range_add_one_eq_factorial,
        ← Fin.prod_univ_eq_prod_range (fun i ↦ i + 1)]
      push_cast
      simp
    · push Not at hr
      obtain ⟨i, hi⟩ := hr
      exact (prod_eq_zero (mem_univ i) (by simp [hi.not_ge])).symm
  have hmarg (i : Fin n) : μ.map (fun ω ↦ countAbove X (range i) i ω) = ν i := by
    have h := (measurePreserving_eval ν i).map_eq
    rwa [← hlaw, Measure.map_map (measurable_pi_apply i) hR] at h
  refine ⟨(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ hR.eval.aemeasurable).2 ?_, ?_⟩
  · exact hlaw.trans (congrArg Measure.pi (funext fun i ↦ (hmarg i).symm))
  · intro i hi k hk
    have := congrArg (· {k}) (hmarg ⟨i, hi⟩)
    simp only [hν, hk, ↓reduceIte] at this
    rwa [Measure.map_apply (measurable_countAbove hX _ _) (measurableSet_singleton k)] at this

end Law

end TauCeti
