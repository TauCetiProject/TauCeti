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
import TauCeti.Data.Fin.Tuple.RelativeRank
import TauCeti.Probability.Distributions.OrderStatistic.Ranks

/-!
# The relative ranks of independent, identically distributed qualities

Candidates `0, 1, 2, …` arrive one at a time with qualities `X 0, X 1, …` in a linear order,
larger being better. `TauCeti.countAbove X s i ω` is the number of `j ∈ s` whose quality `X j ω`
exceeds `X i ω`. For `s = {0, …, i - 1}` it is the relative rank of candidate `i`, the number of
earlier candidates better than it.

If `X 0, …, X (n - 1)` are independent and identically distributed and their common law has no
atoms, the relative ranks `countAbove X {0, …, i - 1} i`, `i < n`, are independent and the `i`-th
is uniform on `{0, …, i}`; that is, they satisfy `TauCeti.IsRelativeRanks`, the hypothesis of the
classical secretary problem. This is how qualities without ties feed into that problem.

The proof goes through the full ranks of the sample. Almost surely the observations are distinct,
and then their ranks are `σ + 1` for a permutation `σ` of `Fin n`, each `σ` with probability
`(n!)⁻¹` (`MeasureTheory.Measure.measure_rank_eq_perm`). The relative ranks of the sample are
those of `σ`, and every vector `r` with `r i ≤ i` is the vector of relative ranks of exactly one
permutation (`TauCeti.existsUnique_perm_card_filter_Iio_lt_eq`). So the vector of relative ranks is
uniform on those `n!` vectors, which is the product of the uniform laws on `{0, …, i}`.

## Main definitions

* `TauCeti.countAbove X s i ω`: the number of `j ∈ s` with `X i ω < X j ω`.

## Main results

* `TauCeti.measurable_countAbove`: `countAbove X s i` is measurable when the qualities are.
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

/-- The relative rank of candidate `i` is at most `i`. -/
theorem countAbove_range_le (X : ℕ → Ω → α) (i : ℕ) (ω : Ω) :
    countAbove X (range i) i ω ≤ i :=
  (card_filter_le _ _).trans (card_range i).le

/-- The relative rank of candidate `i < n`, read off the tuple of the first `n` qualities. -/
private theorem countAbove_range_eq_card (X : ℕ → Ω → α) {n : ℕ} (i : Fin n) (ω : Ω) :
    countAbove X (range i) i ω = #{j ∈ Iio i | X i ω < X ((j : Fin n) : ℕ) ω} := by
  rw [countAbove_def, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, filter_map, card_map]
  simp only [Function.comp_def, Fin.valEmbedding_apply]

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

/-- For an i.i.d. sample from a probability law `P` without atoms, the relative ranks of the
sample take each vector `r` with `r i ≤ i` with probability `(n!)⁻¹`, and other vectors with
probability `0`. -/
private theorem measure_pi_card_filter_eq (P : Measure α) [IsProbabilityMeasure P]
    [NullSingletonClass P] (r : Fin n → ℕ) :
    (Measure.pi fun _ : Fin n ↦ P) {y | ∀ i, #{j ∈ Iio i | y i < y j} = r i} =
      if ∀ i, r i ≤ i then ((n.factorial : ℝ≥0∞))⁻¹ else 0 := by
  classical
  set ρ := Measure.pi fun _ : Fin n ↦ P
  -- The relative ranks of a sample whose ranks are `σ + 1` are those of `σ`.
  let C : Equiv.Perm (Fin n) → Set (Fin n → α) := fun σ ↦ {y | ∀ i, rank y i = (σ i : ℕ) + 1}
  have hC (σ : Equiv.Perm (Fin n)) {y : Fin n → α} (hy : y ∈ C σ) (i j : Fin n) :
      y i < y j ↔ σ i < σ j := by
    rw [← rank_lt_rank_iff, hy i, hy j, add_lt_add_iff_right, Fin.val_fin_lt]
  have hCdisj : Pairwise (Function.onFun Disjoint C) := fun σ τ hστ ↦
    Set.disjoint_left.2 fun y hσ hτ ↦ hστ (Equiv.ext fun i ↦ Fin.ext (by
      have := (hσ i).symm.trans (hτ i)
      omega))
  have hCmeas (σ : Equiv.Perm (Fin n)) : MeasurableSet (C σ) := by
    simp only [C, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurable_rank i (measurableSet_singleton _)
  have hCμ (σ : Equiv.Perm (Fin n)) : ρ (C σ) = ((n.factorial : ℝ≥0∞))⁻¹ := by
    simpa [C, ρ] using P.measure_rank_eq_perm σ Set.univ
  -- Almost every sample lies in exactly one `C σ`.
  have hset : {y : Fin n → α | ∀ i, #{j ∈ Iio i | y i < y j} = r i} =ᵐ[ρ]
      ⋃ σ ∈ ({σ | ∀ i, #{j ∈ Iio i | σ i < σ j} = r i} : Finset (Equiv.Perm (Fin n))), C σ := by
    refine Filter.Eventually.set_eq ?_
    filter_upwards [P.ae_exists_perm_rank_eq (n := n)] with y ⟨σ, hσ⟩
    have hyσ : y ∈ C σ := hσ
    simp only [Set.mem_iUnion, mem_filter, mem_univ, true_and, exists_prop]
    constructor
    · intro hy
      exact ⟨σ, fun i ↦ by simpa only [hC σ hyσ] using hy i, hyσ⟩
    · rintro ⟨τ, hτ, hyτ⟩ i
      simpa only [hC τ hyτ] using hτ i
  rw [measure_congr hset, measure_biUnion_finset (fun σ _ τ _ h ↦ hCdisj h)
    (fun σ _ ↦ hCmeas σ)]
  simp only [hCμ, sum_const, nsmul_eq_mul]
  split_ifs with hr
  · obtain ⟨σ, hσ, huniq⟩ := existsUnique_perm_card_filter_Iio_lt_eq hr
    rw [card_eq_one.2 ⟨σ, by ext τ; simpa using ⟨huniq τ, fun h ↦ h ▸ hσ⟩⟩, Nat.cast_one,
      one_mul]
  · push Not at hr
    obtain ⟨i, hi⟩ := hr
    have hempty : ({σ | ∀ i, #{j ∈ Iio i | σ i < σ j} = r i} : Finset (Equiv.Perm (Fin n))) =
        ∅ := by
      refine filter_eq_empty_iff.2 fun σ _ hσ ↦ hi.not_ge ?_
      rw [← hσ i]
      exact card_filter_Iio_lt_le σ i
    rw [hempty, card_empty, Nat.cast_zero, zero_mul]

variable {X : ℕ → Ω → α}

omit [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α]
  [OpensMeasurableSpace α] in
/-- The law of the first `n` qualities is the `n`-fold product of the law of `X 0`. -/
private theorem map_eq_pi (hX : ∀ i, Measurable (X i)) (hind : iIndepFun (fun i : Fin n ↦ X i) μ)
    (hid : ∀ i < n, IdentDistrib (X i) (X 0) μ μ) :
    μ.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi fun _ : Fin n ↦ μ.map (X 0) := by
  have := hind.isProbabilityMeasure
  rw [iIndepFun.map_fun_eq_pi_map (f := fun i : Fin n ↦ X i) (fun i ↦ (hX i).aemeasurable)
    hind]
  exact congrArg Measure.pi (funext fun i ↦ (hid i i.isLt).map_eq)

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
  rw [← measure_pi_card_filter_eq P r, ← map_eq_pi hX hind hid, Measure.map_apply hY hmeas]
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
    rw [← coe_singleton, uniformOn_apply_finset, card_range]
    split_ifs with hk
    · rw [inter_singleton_of_mem (mem_range.2 (Nat.lt_succ_of_le hk)), card_singleton,
        Nat.cast_one, one_div, Nat.cast_add_one]
    · rw [inter_singleton_of_notMem (by simpa using hk), card_empty, Nat.cast_zero,
        ENNReal.zero_div]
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
