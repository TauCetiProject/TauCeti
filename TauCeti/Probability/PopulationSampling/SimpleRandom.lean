/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.PopulationSampling.Finite
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.PopulationSampling.Reindex

/-!
# The design and moments of simple random sampling without replacement

The image set of a sample without replacement from a finite type is uniformly distributed
over subsets of the prescribed size. On a finite population given by a finset, the sample
mean of a real observable is unbiased, and two sample means have an exact covariance
formula with the finite-population correction. The formulas use the native uniform
measure, expectation of a finset, covariance, and variance.

## Main results

* `TauCeti.Probability.map_sampleImage_sampleWithoutReplacement_dirac_id`: the image-set law.
* `TauCeti.Probability.integral_expect_uniformOn_powersetCard`: sample-mean unbiasedness.
* `TauCeti.Probability.covariance_expect_uniformOn_powersetCard` and
  `TauCeti.Probability.variance_expect_uniformOn_powersetCard`: exact moments.

## References

The finite-sum arguments are adapted from Colin Defant and contributors,
[Axiom Math CycleCutoff, SampleSumMean](https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/FiniteProbability/SampleSumMean.lean#L58-L100)
and [SampleSumVariance](https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/FiniteProbability/SampleSumVariance.lean#L95-L151).
The arguments use Tau Ceti's uniform measure on subsets and extend to arbitrary finite
supports and to the covariance of two observables.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- The set of values of a finite sample. Repeated occurrences contribute a single element. -/
def sampleImage {ι α : Type*} [Finite ι] (x : ι → α) : Finset α :=
  (Set.finite_range x).toFinset

/-- Membership in the sample image means that some draw takes that value. -/
@[simp] theorem sampleImage_mem_iff {ι α : Type*} [Finite ι] {x : ι → α} {a : α} :
    a ∈ sampleImage x ↔ ∃ i, x i = a := by
  simp [sampleImage, Set.mem_range]

/-- An injective sample has as many values as draws. -/
theorem sampleImage_card_of_injective {ι α : Type*} [Fintype ι] {x : ι → α}
    (hx : Function.Injective x) : (sampleImage x).card = Fintype.card ι := by
  classical
  have he : sampleImage x = univ.image x := by ext; simp
  rw [he, card_image_of_injective univ hx, card_univ]

/-- Taking the image set commutes with applying an embedding to every draw. -/
theorem sampleImage_comp_embedding {ι α β : Type*} [Finite ι] (f : α ↪ β) (x : ι → α) :
    sampleImage (f ∘ x) = (sampleImage x).map f := by
  ext b
  simp only [Function.comp_apply, sampleImage_mem_iff, mem_map]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨x i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

private theorem surjOn_sampleImage_injective {ι κ : Type*} [Fintype ι] :
    Set.SurjOn (sampleImage : (ι → κ) → Finset κ) {f | Function.Injective f}
      (Set.powersetCard κ (Fintype.card ι)) := by
  intro t ht
  classical
  have hc : Fintype.card ι = Fintype.card t := by
    rw [Fintype.card_coe, Set.powersetCard.mem_iff.mp ht]
  let e : ι ≃ t := Fintype.equivOfCardEq hc
  refine ⟨fun i ↦ (e i : κ), Subtype.val_injective.comp e.injective, ?_⟩
  ext k
  rw [sampleImage_mem_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hk ↦ ⟨e.symm ⟨k, hk⟩, by simp⟩⟩

/-- Forgetting the order of samples from the identity population gives the simple random
sampling design. With too many draws from a finite population, or positive draws from an
infinite population, both uniform measures are zero. -/
theorem map_sampleImage_sampleWithoutReplacement_dirac_id {ι κ : Type*} [Fintype ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [MeasurableSpace (Finset κ)] [MeasurableSingletonClass (Finset κ)] :
    (sampleWithoutReplacement (ι := ι) (Measure.dirac (id : κ → κ))).map sampleImage =
      uniformOn (Set.powersetCard κ (Fintype.card ι)) := by
  classical
  cases fintypeOrInfinite κ with
  | inl hκ =>
    let := hκ
    by_cases hn : Fintype.card ι ≤ Fintype.card κ
    · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hn
      let : MeasurableSpace (Equiv.Perm κ) := ⊤
      let : MeasurableSingletonClass (Equiv.Perm κ) := ⟨fun _ ↦ trivial⟩
      rw [← map_readPopulation_comp_uniformOn_perm id e,
        Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
      change ((uniformOn Set.univ : Measure (Equiv.Perm κ)).map
        (fun σ ↦ sampleImage ((σ.toEmbedding : κ → κ) ∘ e))) = _
      simp_rw [sampleImage_comp_embedding]
      rw [(sampleImage e).map_uniformOn_perm, sampleImage_card_of_injective e.injective]
    · have hs : Set.powersetCard κ (Fintype.card ι) = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun t ht ↦ hn ?_
        exact (Set.powersetCard.mem_iff.mp ht).symm.trans_le t.card_le_univ
      simp [hs, sampleWithoutReplacement_eq_zero_of_card_lt (lt_of_not_ge hn)]
  | inr hκ =>
    let := hκ
    by_cases h : Fintype.card ι = 0
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
      let x : ι → κ := isEmptyElim
      have hsel : {f : ι → κ | Function.Injective f} = Set.univ :=
        Set.eq_univ_of_forall Function.injective_of_subsingleton
      have hconst : (fun p : (ι → κ) × (κ → κ) ↦ fun i : ι ↦ p.2 (p.1 i)) =
          fun _ ↦ x := Subsingleton.elim _ _
      have hx : sampleImage x = ∅ := by ext k; simp
      have ht : Set.powersetCard κ (Fintype.card ι) = {∅} := by
        ext t
        simp [Set.powersetCard.mem_iff]
      have hmass : ((uniformOn (Set.univ : Set (ι → κ))).prod
          (Measure.dirac (id : κ → κ))) Set.univ = 1 := by
        rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ, one_mul]
      rw [sampleWithoutReplacement_def, samplePopulation_def, hsel, hconst, Measure.map_const,
        hmass, one_smul,
        Measure.map_dirac, hx, ht, ← Finset.coe_singleton,
        Finset.uniformOn_coe_finset_eq_uniformOfFinset]
      simp [Measure.uniformOfFinset]
    · have : NeZero (Fintype.card ι) := ⟨h⟩
      have ht : (Set.powersetCard κ (Fintype.card ι)).Infinite :=
        Set.infinite_coe_iff.mp inferInstance
      have hs : {f : ι → κ | Function.Injective f}.Infinite :=
        fun hf ↦ ht (hf.of_surjOn _ surjOn_sampleImage_injective)
      rw [sampleWithoutReplacement_def, uniformOn_eq_zero.mpr (Or.inl hs),
        samplePopulation_zero_left, Measure.map_zero, uniformOn_eq_zero.mpr (Or.inl ht)]

variable {α : Type*}

open scoped BigOperators

open Classical in
private theorem normalized_card_filter_powersetCard_subset {s t : Finset α}
    (ht : t ⊆ s) {n : ℕ} (hn : n ≤ s.card) :
    (#((s.powersetCard n).filter (t ⊆ ·)) : ℝ) / s.card.choose n =
      (n.choose t.card : ℝ) / s.card.choose t.card := by
  let : MeasurableSpace (Finset α) := ⊤
  let : MeasurableSingletonClass (Finset α) := ⟨fun _ ↦ trivial⟩
  have hprob := uniformOn_powersetCard_subset_eq_choose_div ht hn
  have hset : (↑(s.powersetCard n) : Set (Finset α)) ∩ {u | t ⊆ u} =
      ↑((s.powersetCard n).filter (t ⊆ ·)) := by
    ext u
    simp
  rw [← uniformOn_inter_self (s.powersetCard n).finite_toSet, hset, uniformOn_apply_finset,
    inter_eq_right.mpr (filter_subset _ _), card_powersetCard] at hprob
  simpa only [ENNReal.toReal_div, ENNReal.toReal_natCast] using congrArg ENNReal.toReal hprob

open Classical in
private theorem normalized_card_filter_mem {s : Finset α} {i : α}
    (hi : i ∈ s) {n : ℕ} (hn : n ≤ s.card) :
    (#((s.powersetCard n).filter (i ∈ ·)) : ℝ) / s.card.choose n = (n : ℝ) / s.card := by
  simpa only [singleton_subset_iff, card_singleton, Nat.choose_one_right] using
    (normalized_card_filter_powersetCard_subset (t := {i}) (singleton_subset_iff.mpr hi) hn)

open Classical in
private theorem normalized_card_filter_mem_mem {s : Finset α} {i j : α}
    (hi : i ∈ s) (hj : j ∈ s) {n : ℕ} (hn : n ≤ s.card) :
    (#((s.powersetCard n).filter (fun t ↦ i ∈ t ∧ j ∈ t)) : ℝ) / s.card.choose n =
      if i = j then (n : ℝ) / s.card else (n.choose 2 : ℝ) / s.card.choose 2 := by
  by_cases hij : i = j
  · subst j
    simpa using normalized_card_filter_mem hi hn
  · have hpair : ({i, j} : Finset α) ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
    simpa [hij, insert_subset_iff] using normalized_card_filter_powersetCard_subset hpair hn

open Classical in
private theorem sum_mul_sums_over_subset {s t : Finset α} (ht : t ⊆ s) (w z : α → ℝ) :
    (∑ i ∈ t, w i) * (∑ j ∈ t, z j) =
      ∑ i ∈ s, ∑ j ∈ s, if i ∈ t ∧ j ∈ t then w i * z j else 0 := by
  have he : s.filter (· ∈ t) = t := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr ht]
  rw [← he, sum_filter, sum_filter, sum_mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hi : i ∈ t <;> by_cases hj : j ∈ t <;> simp [hi, hj, he]

open Classical in
private theorem sum_mul_sum_with_diagonal (s : Finset α) (w z : α → ℝ) (p q : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, w i * z j * (if i = j then p else q)) =
      q * (∑ i ∈ s, w i) * (∑ i ∈ s, z i) + (p - q) * ∑ i ∈ s, w i * z i := by
  have he (i j : α) : w i * z j * (if i = j then p else q) =
      q * (w i * z j) + (if i = j then (p - q) * (w i * z i) else 0) := by
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      ring
    · simp [h, mul_comm q]
  simp_rw [he, sum_add_distrib, Finset.sum_ite_eq, ← mul_sum]
  have hdiag : (∑ i ∈ s, if i ∈ s then (p - q) * (w i * z i) else 0) =
      (p - q) * ∑ i ∈ s, w i * z i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi ↦ ite_eq_left hi
  rw [← sum_mul, hdiag]
  ring

private theorem sum_sub_expect_eq_zero (s : Finset α) (w : α → ℝ) :
    (∑ i ∈ s, (w i - 𝔼 j ∈ s, w j)) = 0 := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Finset.expect_eq_sum_div_card]
  by_cases hs : s = ∅
  · simp [hs]
  · have hs₀ : (s.card : ℝ) ≠ 0 := by
      exact_mod_cast card_ne_zero.mpr (ne_empty_iff_nonempty.mp hs)
    rw [mul_comm, div_mul_cancel₀ _ hs₀, sub_self]

private theorem expect_sub_expect_eq_sum_centered_div
    {s t : Finset α} (w : α → ℝ) {n : ℕ} (ht : t.card = n) (h0 : 0 < n) :
    (𝔼 i ∈ t, w i) - (𝔼 i ∈ s, w i) =
      (∑ i ∈ t, (w i - 𝔼 j ∈ s, w j)) / (n : ℝ) := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [Finset.expect_eq_sum_div_card t, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ht, sub_div, mul_comm (n : ℝ), mul_div_cancel_right₀ _ hnr]

private theorem choose_two_div_choose_two {n N : ℕ} :
    (n.choose 2 : ℝ) / N.choose 2 =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
  have hid (m : ℕ) : (m.choose 2 : ℝ) * 2 = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show m.choose 2 * 2 = m * (m - 1) by
      rw [Nat.choose_two_right, Nat.div_mul_cancel m.even_mul_pred_self.two_dvd])
  rw [← hid n, ← hid N, mul_div_mul_right _ _ (by norm_num)]

private theorem finite_population_correction {n N : ℕ} (hn : n ≤ N)
    (h1 : n = 1 → N ≠ 1) :
    ((n : ℝ) / N - (n.choose 2 : ℝ) / N.choose 2) / ((n : ℝ) * n) =
      ((N - n : ℕ) : ℝ) / N / n / ((N - 1 : ℕ) : ℝ) := by
  by_cases h0 : n = 0
  · simp [h0]
  have hpos := Nat.pos_of_ne_zero h0
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast h0
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (hpos.trans_le hn).ne'
  have hNr₁ : (N : ℝ) - 1 ≠ 0 := by
    have hN : 2 ≤ N := by
      by_contra hN
      have hN₁ : N = 1 := by omega
      exact h1 (by omega) hN₁
    have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [choose_two_div_choose_two, Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  field_simp [hnr, hNr, hNr₁]
  ring

section Moments

variable [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]

/-- The expected sum of the values in an attainable sample is the size of the sample times
the population mean. Zero draws and the empty population are included. -/
theorem integral_sum_uniformOn_powersetCard (s : Finset α) (w : α → ℝ)
    {n : ℕ} (hn : n ≤ s.card) :
    (∫ t, (∑ i ∈ t, w i) ∂uniformOn (s.powersetCard n : Set (Finset α))) =
      n * (𝔼 i ∈ s, w i) := by
  classical
  rw [Finset.integral_uniformOn_finset, card_powersetCard, smul_eq_mul,
    Finset.expect_eq_sum_div_card]
  have hre : (∑ t ∈ s.powersetCard n, ∑ i ∈ t, w i) =
      ∑ i ∈ s, ∑ t ∈ s.powersetCard n, if i ∈ t then w i else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp ht).1]
  rw [hre, mul_sum, ← mul_div_assoc, mul_div_right_comm, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_inv_mul,
    normalized_card_filter_mem hi hn]

/-- Under simple random sampling with a positive attainable size, the sample mean is
unbiased for the population mean. -/
theorem integral_expect_uniformOn_powersetCard (s : Finset α) (w : α → ℝ)
    {n : ℕ} (h0 : 0 < n) (hn : n ≤ s.card) :
    (∫ t, (𝔼 i ∈ t, w i) ∂uniformOn (s.powersetCard n : Set (Finset α))) =
      𝔼 i ∈ s, w i := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  calc
    _ = (∫ t, (∑ i ∈ t, w i) ∂uniformOn (s.powersetCard n : Set (Finset α))) / n := by
      rw [Finset.integral_uniformOn_finset, Finset.integral_uniformOn_finset]
      simp only [smul_eq_mul, mul_div_assoc]
      congr 1
      rw [Finset.sum_div]
      exact sum_congr rfl fun t ht ↦ by
        rw [Finset.expect_eq_sum_div_card, (mem_powersetCard.mp ht).2]
    _ = _ := by
      rw [integral_sum_uniformOn_powersetCard s w hn, mul_comm, mul_div_cancel_right₀ _ hnr]

private theorem integral_mul_sums_uniformOn_powersetCard
    (s : Finset α) (w z : α → ℝ) {n : ℕ} (hn : n ≤ s.card) :
    let p : ℝ := n / s.card
    let q : ℝ := (n.choose 2 : ℝ) / s.card.choose 2
    (∫ t, ((∑ i ∈ t, w i) * (∑ j ∈ t, z j)) ∂uniformOn (s.powersetCard n : Set (Finset α))) =
      q * (∑ i ∈ s, w i) * (∑ j ∈ s, z j) + (p - q) * ∑ i ∈ s, w i * z i := by
  classical
  dsimp only
  rw [Finset.integral_uniformOn_finset, card_powersetCard, smul_eq_mul,
    ← sum_mul_sum_with_diagonal]
  have he :
      (∑ t ∈ s.powersetCard n, (∑ i ∈ t, w i) * (∑ j ∈ t, z j)) =
        ∑ i ∈ s, ∑ j ∈ s, ∑ t ∈ s.powersetCard n, if i ∈ t ∧ j ∈ t then w i * z j else 0 := by
    calc
      _ = ∑ t ∈ s.powersetCard n, ∑ i ∈ s, ∑ j ∈ s,
          if i ∈ t ∧ j ∈ t then w i * z j else 0 :=
        sum_congr rfl fun t ht ↦ sum_mul_sums_over_subset (mem_powersetCard.mp ht).1 w z
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ ↦ sum_comm
  rw [he, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_inv_mul,
    normalized_card_filter_mem_mem hi hj hn, mul_comm]

/-- The covariance of two sample means has the finite-population correction. Natural
subtraction and total division give zero covariance for empty, full, and oversized samples. -/
theorem covariance_expect_uniformOn_powersetCard (s : Finset α) (w z : α → ℝ) (n : ℕ) :
    cov[(fun t ↦ 𝔼 i ∈ t, w i), (fun t ↦ 𝔼 i ∈ t, z i);
      uniformOn (s.powersetCard n : Set (Finset α))] =
      ((s.card - n : ℕ) : ℝ) / s.card / n *
        ((∑ i ∈ s, (w i - 𝔼 j ∈ s, w j) * (z i - 𝔼 j ∈ s, z j)) / ((s.card - 1 : ℕ) : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · simp only [powersetCard_zero, covariance, Finset.integral_uniformOn_finset, card_singleton,
      Nat.cast_one, inv_one, one_smul, sum_singleton, sub_self, zero_mul, Nat.cast_zero, div_zero]
  rcases lt_trichotomy n s.card with hlt | he | hgt
  · let w' i := w i - 𝔼 j ∈ s, w j
    let z' i := z i - 𝔼 j ∈ s, z j
    let μ := uniformOn (s.powersetCard n : Set (Finset α))
    have hew : μ[fun t ↦ 𝔼 i ∈ t, w i] = 𝔼 i ∈ s, w i :=
      integral_expect_uniformOn_powersetCard s w h0 hlt.le
    have hez : μ[fun t ↦ 𝔼 i ∈ t, z i] = 𝔼 i ∈ s, z i :=
      integral_expect_uniformOn_powersetCard s z h0 hlt.le
    rw [covariance, hew, hez]
    have he :
        (∫ t, ((𝔼 i ∈ t, w i) - (𝔼 i ∈ s, w i)) * ((𝔼 i ∈ t, z i) - (𝔼 i ∈ s, z i)) ∂μ) =
          (∫ t, (∑ i ∈ t, w' i) * (∑ i ∈ t, z' i) ∂μ) / ((n : ℝ) * n) := by
      dsimp only [μ]
      rw [Finset.integral_uniformOn_finset, Finset.integral_uniformOn_finset]
      simp only [smul_eq_mul, mul_div_assoc]
      congr 1
      rw [sum_div]
      refine sum_congr rfl fun t ht ↦ ?_
      have hcard := (mem_powersetCard.mp ht).2
      rw [expect_sub_expect_eq_sum_centered_div w hcard h0,
        expect_sub_expect_eq_sum_centered_div z hcard h0, div_mul_div_comm]
    rw [he]
    change ((∫ t, (∑ i ∈ t, w' i) * (∑ i ∈ t, z' i)
      ∂uniformOn (s.powersetCard n : Set (Finset α))) / ((n : ℝ) * n)) = _
    rw [integral_mul_sums_uniformOn_powersetCard s w' z' hlt.le]
    have hx : ∑ i ∈ s, w' i = 0 := sum_sub_expect_eq_zero s w
    rw [hx, mul_zero, zero_mul, zero_add, mul_div_right_comm,
      finite_population_correction hlt.le (by omega), div_mul_eq_mul_div, mul_div_assoc]
  · subst n
    simp only [powersetCard_self, covariance, Finset.integral_uniformOn_finset, card_singleton,
      Nat.cast_one, inv_one, one_smul, sum_singleton, sub_self, zero_mul, Nat.sub_self,
      Nat.cast_zero, zero_div]
  · have hs := powersetCard_eq_empty.mpr hgt
    simp [hs, Nat.sub_eq_zero_of_le hgt.le]

/-- The sample-mean variance is the finite-population correction times the population
variance with divisor one less than the population size, divided by the sample size. -/
theorem variance_expect_uniformOn_powersetCard (s : Finset α) (w : α → ℝ) (n : ℕ) :
    Var[(fun t ↦ 𝔼 i ∈ t, w i); uniformOn (s.powersetCard n : Set (Finset α))] =
      ((s.card - n : ℕ) : ℝ) / s.card / n *
        ((∑ i ∈ s, (w i - 𝔼 j ∈ s, w j) ^ 2) / ((s.card - 1 : ℕ) : ℝ)) := by
  rw [← covariance_self (Set.aemeasurable_uniformOn _ _),
    covariance_expect_uniformOn_powersetCard]
  simp only [pow_two]

end Moments

end TauCeti.Probability
