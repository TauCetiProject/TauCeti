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
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Algebra.BigOperators.Finset.Powerset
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

/-- The sample image, viewed as a set, is the range of the sample. -/
@[simp, norm_cast] theorem coe_sampleImage {ι α : Type*} [Finite ι] (x : ι → α) :
    (sampleImage x : Set α) = Set.range x :=
  (Set.finite_range x).coe_toFinset

/-- Membership in the sample image means that some draw takes that value. -/
@[simp] theorem mem_sampleImage {ι α : Type*} [Finite ι] {x : ι → α} {a : α} :
    a ∈ sampleImage x ↔ ∃ i, x i = a := by
  simp [sampleImage, Set.mem_range]

/-- On a fintype, the sample image is the finset image of all draw indices. -/
theorem sampleImage_eq_image {ι α : Type*} [Fintype ι] [DecidableEq α] (x : ι → α) :
    sampleImage x = univ.image x :=
  Set.Finite.toFinset_range x (Set.finite_range x)

/-- An injective sample has as many values as draws. -/
theorem card_sampleImage_of_injective {ι α : Type*} [Fintype ι] {x : ι → α}
    (hx : Function.Injective x) : (sampleImage x).card = Fintype.card ι := by
  classical
  rw [sampleImage_eq_image, card_image_of_injective univ hx, card_univ]

/-- Taking the image set commutes with applying an embedding to every draw. -/
theorem sampleImage_comp_embedding {ι α β : Type*} [Finite ι] (f : α ↪ β) (x : ι → α) :
    sampleImage (f ∘ x) = (sampleImage x).map f := by
  ext b
  simp only [Function.comp_apply, mem_sampleImage, mem_map]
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
  rw [mem_sampleImage]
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
      have hmap : sampleImage ∘ (fun (σ : Equiv.Perm κ) i ↦ id (σ (e i))) =
          fun σ ↦ (sampleImage e).map σ.toEmbedding := by
        funext σ
        exact sampleImage_comp_embedding σ.toEmbedding e
      rw [hmap, (sampleImage e).map_uniformOn_perm, card_sampleImage_of_injective e.injective]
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
      have hsample : sampleWithoutReplacement (ι := ι) (Measure.dirac (id : κ → κ)) =
          Measure.dirac x := by
        rw [sampleWithoutReplacement_def, samplePopulation_def, hsel, hconst]
        simp
      rw [hsample, Measure.map_dirac, hx, ht]
      ext A _
      simp [uniformOn_singleton, Measure.dirac_apply, Set.indicator_apply]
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
private theorem normalized_card_filter_mem_mem {s : Finset α} {i j : α}
    (hi : i ∈ s) (hj : j ∈ s) {n : ℕ} (hn : n ≤ s.card) :
    (#((s.powersetCard n).filter (fun t ↦ i ∈ t ∧ j ∈ t)) : ℝ) / s.card.choose n =
      if i = j then (n : ℝ) / s.card else (n.choose 2 : ℝ) / s.card.choose 2 := by
  by_cases hij : i = j
  · subst j
    simpa using
      (normalized_card_filter_powersetCard_subset (t := {i}) (singleton_subset_iff.mpr hi) hn)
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

private theorem expect_sub_expect_eq_sum_centered_div
    {s t : Finset α} (w : α → ℝ) {n : ℕ} (ht : t.card = n) (h0 : 0 < n) :
    (𝔼 i ∈ t, w i) - (𝔼 i ∈ s, w i) =
      (∑ i ∈ t, (w i - 𝔼 j ∈ s, w j)) / (n : ℝ) := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [Finset.expect_eq_sum_div_card t, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ht, sub_div, mul_comm (n : ℝ), mul_div_cancel_right₀ _ hnr]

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
  rw [Nat.cast_choose_two, Nat.cast_choose_two, div_div_div_cancel_right₀ two_ne_zero,
    Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  field_simp [hnr, hNr, hNr₁]
  ring

section Moments

variable [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]

private theorem integral_uniformOn_powersetCard_eq_div (s : Finset α) (n : ℕ)
    {f g : Finset α → ℝ} {c : ℝ} (h : ∀ t ∈ s.powersetCard n, f t = g t / c) :
    (∫ t, f t ∂uniformOn (s.powersetCard n : Set (Finset α))) =
      (∫ t, g t ∂uniformOn (s.powersetCard n : Set (Finset α))) / c := by
  rw [← integral_div]
  exact integral_congr_ae (ae_cond_of_forall_mem (s.powersetCard n).measurableSet h)

/-- The expected sum of the values in an attainable sample is the size of the sample times
the population mean. Zero draws and the empty population are included. -/
theorem integral_sum_uniformOn_powersetCard (s : Finset α) (w : α → ℝ)
    {n : ℕ} (hn : n ≤ s.card) :
    (∫ t, (∑ i ∈ t, w i) ∂uniformOn (s.powersetCard n : Set (Finset α))) =
      n * (𝔼 i ∈ s, w i) := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · simp [Finset.integral_uniformOn_finset, -Finset.coe_singleton]
  have hs : 0 < s.card := h0.trans_le hn
  have hchoose : s.card * (s.card - 1).choose (n - 1) = s.card.choose n * n := by
    simpa only [Nat.sub_add_cancel hs, Nat.sub_add_cancel h0] using
      Nat.add_one_mul_choose_eq (s.card - 1) (n - 1)
  have hratio : ((s.card - 1).choose (n - 1) : ℝ) / s.card.choose n = (n : ℝ) / s.card := by
    have hc : (s.card.choose n : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hn
    have hs' : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    apply (div_eq_div_iff hc hs').2
    rw [mul_comm _ (s.card : ℝ), mul_comm (n : ℝ)]
    exact_mod_cast hchoose
  rw [Finset.integral_uniformOn_finset, card_powersetCard, sum_powersetCard_sum h0, smul_eq_mul,
    nsmul_eq_mul, ← mul_assoc, ← div_eq_inv_mul, hratio, Finset.expect_eq_sum_div_card]
  ring

/-- Under simple random sampling with a positive attainable size, the sample mean is
unbiased for the population mean. -/
theorem integral_expect_uniformOn_powersetCard (s : Finset α) (w : α → ℝ)
    {n : ℕ} (h0 : 0 < n) (hn : n ≤ s.card) :
    (∫ t, (𝔼 i ∈ t, w i) ∂uniformOn (s.powersetCard n : Set (Finset α))) =
      𝔼 i ∈ s, w i := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  calc
    _ = (∫ t, (∑ i ∈ t, w i) ∂uniformOn (s.powersetCard n : Set (Finset α))) / n := by
      refine integral_uniformOn_powersetCard_eq_div s n fun t ht ↦ ?_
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
  · simp [covariance, Finset.integral_uniformOn_finset, -Finset.coe_singleton]
  rcases lt_trichotomy n s.card with hlt | he | hgt
  · let w' i := w i - 𝔼 j ∈ s, w j
    let z' i := z i - 𝔼 j ∈ s, z j
    set μ := uniformOn (s.powersetCard n : Set (Finset α)) with hμ
    have hew : μ[fun t ↦ 𝔼 i ∈ t, w i] = 𝔼 i ∈ s, w i :=
      integral_expect_uniformOn_powersetCard s w h0 hlt.le
    have hez : μ[fun t ↦ 𝔼 i ∈ t, z i] = 𝔼 i ∈ s, z i :=
      integral_expect_uniformOn_powersetCard s z h0 hlt.le
    rw [covariance, hew, hez]
    have he :
        (∫ t, ((𝔼 i ∈ t, w i) - (𝔼 i ∈ s, w i)) * ((𝔼 i ∈ t, z i) - (𝔼 i ∈ s, z i)) ∂μ) =
          (∫ t, (∑ i ∈ t, w' i) * (∑ i ∈ t, z' i) ∂μ) / ((n : ℝ) * n) := by
      rw [hμ]
      refine integral_uniformOn_powersetCard_eq_div s n fun t ht ↦ ?_
      have hcard := (mem_powersetCard.mp ht).2
      rw [expect_sub_expect_eq_sum_centered_div w hcard h0,
        expect_sub_expect_eq_sum_centered_div z hcard h0, div_mul_div_comm]
    rw [he, hμ, integral_mul_sums_uniformOn_powersetCard s w' z' hlt.le]
    have hx : ∑ i ∈ s, w' i = 0 := by
      rw [← sum_coe_sort s w']
      simpa only [w', Fintype.balance_apply, Fintype.expect_eq_sum_div_card,
        Finset.expect_eq_sum_div_card, card_univ, Fintype.card_coe, sum_coe_sort] using
        Fintype.sum_balance (fun i : s ↦ w i)
    rw [hx, mul_zero, zero_mul, zero_add, mul_div_right_comm,
      finite_population_correction hlt.le (by omega), div_mul_eq_mul_div, mul_div_assoc]
  · subst n
    simp [covariance, Finset.integral_uniformOn_finset, -Finset.coe_singleton]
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
