/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.Convex.FiniteMean
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.ODE.ExpQuadratic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Moments.Tail.Recursion

/-!
# Independence of the sample mean and the sum of squared deviations

Let `X₁, …, Xₙ`, `n ≥ 2`, be independent and identically distributed real random variables, with
sample mean `M = TauCeti.finiteMean ℝ (X · ω)` and sum of squared deviations `SS = ∑ (Xᵢ - M)²`. If
`M` and `SS` are independent, then the common law is normal. No moment is assumed.

* `TauCeti.memLp_of_indepFun_sampleMean_sumSq`: if the `Xᵢ` are pairwise independent and `M` is
  independent of `SS`, then every `Xᵢ` has finite moments of every finite order. With
  `T = ∑ |Xᵢ|` and its tail `N`, the event `T ≥ 2 n x` forces two of the `|Xᵢ|` to be at least
  `x`, or `|n M| ≥ x` together with `SS ≥ x²`; independence gives
  `N (2 n x) ≤ N x (P (SS ≥ x²) + n² N x)`, and `TauCeti.memLp_of_tail_le_mul` applies.
* `TauCeti.hasGaussianLaw_of_indepFun_sampleMean_sumSq`: the characterization itself. Expanding
  `SS` and using independence, the characteristic function `φ` of the common law satisfies
  `E[SS] φ ^ n = (n - 1) (φ' ^ 2 φ ^ (n - 2) - φ'' φ ^ (n - 1))`, which says that
  `φ'' φ - φ' ^ 2 = -σ² φ²` wherever `φ ≠ 0`. By `TauCeti.eq_cexp_of_mul_sub_sq_eq_mul_sq`,
  `φ t = exp (i m t - σ² t² / 2)`, where `m` and `σ²` are the mean and the variance.

The converse, that a normal sample has `M` independent of `SS`, is not proved here.

## References

* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics 100, Springer, 1995; revised online version of 29 October 2008 from the author's
  page (homepages.uc.edu/~brycwz). Page numbers are those of the revised version. Thm 7.4.1,
  p. 85.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]

/-- If `∑ |z k| ≥ 2 n x` for a family of `n ≥ 2` reals and `x > 0`, then either two of the
`|z k|` are at least `x`, or the sum `∑ z k` has absolute value at least `x` and the sum of squared
deviations is at least `x²`. -/
private lemma two_le_abs_or_le_abs_sum_and_sq_le (hι : 2 ≤ Fintype.card ι) (z : ι → ℝ) {x : ℝ}
    (hx : 0 < x) (h : 2 * Fintype.card ι * x ≤ ∑ k, |z k|) :
    (∃ i j, i ≠ j ∧ x ≤ |z i| ∧ x ≤ |z j|) ∨
      (x ≤ |Fintype.card ι * finiteMean ℝ z| ∧ x ^ 2 ≤ ∑ k, (z k - finiteMean ℝ z) ^ 2) := by
  classical
  by_cases h2 : ∃ i j, i ≠ j ∧ x ≤ |z i| ∧ x ≤ |z j|
  · exact Or.inl h2
  right
  push Not at h2
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn2 : (2 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hι
  -- Some index `j` has `|z j| ≥ x`, and it is the only one.
  obtain ⟨j, hj⟩ : ∃ j, x ≤ |z j| := by
    by_contra! hlt
    have : ∑ k, |z k| ≤ ∑ _k : ι, x := Finset.sum_le_sum fun k _ ↦ (hlt k).le
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith
  set s := Finset.univ.erase j
  set a := ∑ k ∈ s, |z k|
  set A := ∑ k ∈ s, z k
  have ha : a ≤ (n - 1) * x := by
    calc a ≤ ∑ _k ∈ s, x :=
          Finset.sum_le_sum fun k hk ↦ (h2 j k (Finset.ne_of_mem_erase hk).symm hj).le
      _ = (n - 1) * x := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Nat.cast_sub (by omega), Nat.cast_one]
  have hA : |A| ≤ a := Finset.abs_sum_le_sum_abs _ _
  have hsum : ∑ k, |z k| = |z j| + a := (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have hmean : n * finiteMean ℝ z = z j + A := by
    rw [← smul_eq_mul, ← sum_eq_card_smul_finiteMean]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have hzj : 2 * n * x - a ≤ |z j| := by linarith
  refine ⟨?_, ?_⟩
  · rw [hmean]
    have := abs_sub_abs_le_abs_sub (z j) (-A)
    rw [abs_neg, sub_neg_eq_add] at this
    nlinarith
  · -- The deviation of `z j` from the mean is at least `(n - 1) x ≥ x`.
    have hdev : n * ((n - 1) * x) ≤ n * |z j - finiteMean ℝ z| := by
      have hrw : n * (z j - finiteMean ℝ z) = (n - 1) * z j - A := by linear_combination -hmean
      have h1 := abs_sub_abs_le_abs_sub ((n - 1) * z j) A
      rw [← hrw, abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ n - 1),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ n)] at h1
      nlinarith [mul_le_mul_of_nonneg_left hzj (by linarith : (0 : ℝ) ≤ n - 1),
        mul_le_mul_of_nonneg_left ha (by linarith : (0 : ℝ) ≤ n)]
    have hdev' : x ≤ |z j - finiteMean ℝ z| := by
      nlinarith [le_of_mul_le_mul_left hdev (by linarith : (0 : ℝ) < n)]
    calc x ^ 2 ≤ |z j - finiteMean ℝ z| ^ 2 := pow_le_pow_left₀ hx.le hdev' 2
      _ = (z j - finiteMean ℝ z) ^ 2 := sq_abs _
      _ ≤ ∑ k, (z k - finiteMean ℝ z) ^ 2 :=
        Finset.single_le_sum (f := fun k ↦ (z k - finiteMean ℝ z) ^ 2)
          (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- For pairwise independent `X k`, the probability that two of the `|X k|` are at least `x` is
at most `n² N(x)²`, where `n` is the number of variables and `N` is the tail of `∑ |X k|`. -/
private lemma measureReal_iUnion_le_abs_le [IsFiniteMeasure P] {X : ι → Ω → ℝ}
    (hX : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) (x : ℝ) :
    P.real (⋃ i, ⋃ j, {ω | i ≠ j ∧ x ≤ |X i ω| ∧ x ≤ |X j ω|}) ≤
      Fintype.card ι ^ 2 * P.real {ω | x ≤ ∑ k, |X k ω|} ^ 2 := by
  have hmeas : MeasurableSet {y : ℝ | x ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hle (k : ι) : P.real (X k ⁻¹' {y | x ≤ |y|}) ≤ P.real {ω | x ≤ ∑ k, |X k ω|} :=
    measureReal_mono fun ω hω ↦ by
      rw [mem_preimage, mem_ofPred_eq] at hω
      exact hω.trans (Finset.single_le_sum (f := fun k ↦ |X k ω|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ k))
  have hpair (i j : ι) : P.real {ω | i ≠ j ∧ x ≤ |X i ω| ∧ x ≤ |X j ω|} ≤
      P.real {ω | x ≤ ∑ k, |X k ω|} ^ 2 := by
    by_cases hij : i = j
    · simp only [hij, ne_eq, not_true_eq_false, false_and, ofPred_false, measureReal_empty]
      positivity
    · have hset : {ω | i ≠ j ∧ x ≤ |X i ω| ∧ x ≤ |X j ω|} =
          X i ⁻¹' {y | x ≤ |y|} ∩ X j ⁻¹' {y | x ≤ |y|} := by
        ext ω
        simp [hij]
      rw [hset, measureReal_def, (hX hij).measure_inter_preimage_eq_mul _ _ hmeas hmeas,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, sq]
      exact mul_le_mul (hle i) (hle j) measureReal_nonneg measureReal_nonneg
  calc _ ≤ ∑ i, ∑ j, P.real {ω | i ≠ j ∧ x ≤ |X i ω| ∧ x ≤ |X j ω|} :=
        (measureReal_iUnion_fintype_le _).trans
          (Finset.sum_le_sum fun i _ ↦ measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _i : ι, ∑ _j : ι, P.real {ω | x ≤ ∑ k, |X k ω|} ^ 2 := by
        gcongr with i _ j _
        exact hpair i j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **The tail recursion.** If the `X k` are pairwise independent and the sample mean is
independent of the sum of squared deviations `SS`, then the tail `N` of `∑ |X k|` satisfies
`N (2 n x) ≤ N x (P (SS ≥ x²) + n² N x)` for every `x > 0`, where `n ≥ 2` is the number of
variables. -/
private lemma measureReal_two_mul_card_mul_le [IsFiniteMeasure P] (hι : 2 ≤ Fintype.card ι)
    {X : ι → Ω → ℝ} (hX : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hind : (fun ω ↦ finiteMean ℝ (X · ω)) ⟂ᵢ[P]
      fun ω ↦ ∑ i, (X i ω - finiteMean ℝ (X · ω)) ^ 2)
    {x : ℝ} (hx : 0 < x) :
    P.real {ω | 2 * Fintype.card ι * x ≤ ∑ k, |X k ω|} ≤
      P.real {ω | x ≤ ∑ k, |X k ω|} *
        (P.real {ω | x ^ 2 ≤ |∑ k, (X k ω - finiteMean ℝ (X · ω)) ^ 2|} +
          Fintype.card ι ^ 2 * P.real {ω | x ≤ ∑ k, |X k ω|}) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set M : Ω → ℝ := fun ω ↦ finiteMean ℝ (X · ω) with hM_def
  set SS : Ω → ℝ := fun ω ↦ ∑ k, (X k ω - M ω) ^ 2
  have hsub : {ω | 2 * n * x ≤ ∑ k, |X k ω|} ⊆
      (⋃ i, ⋃ j, {ω | i ≠ j ∧ x ≤ |X i ω| ∧ x ≤ |X j ω|}) ∪
        (M ⁻¹' {y | x ≤ |n * y|} ∩ SS ⁻¹' {y | x ^ 2 ≤ |y|}) := by
    intro ω hω
    rw [mem_ofPred_eq] at hω
    rcases two_le_abs_or_le_abs_sum_and_sq_le hι (X · ω) hx hω with
      ⟨i, j, hij, hi, hj⟩ | ⟨h1, h2⟩
    · exact Or.inl (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, hij, hi, hj⟩⟩)
    · exact Or.inr ⟨h1, h2.trans (le_abs_self _)⟩
  have hmean : P.real (M ⁻¹' {y | x ≤ |n * y|} ∩ SS ⁻¹' {y | x ^ 2 ≤ |y|}) ≤
      P.real {ω | x ≤ ∑ k, |X k ω|} * P.real {ω | x ^ 2 ≤ |SS ω|} := by
    rw [measureReal_def, hind.measure_inter_preimage_eq_mul {y | x ≤ |n * y|} _
      (measurableSet_le measurable_const (continuous_abs.comp
        (continuous_const.mul continuous_id)).measurable)
      (measurableSet_le measurable_const continuous_abs.measurable),
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    refine mul_le_mul_of_nonneg_right (measureReal_mono fun ω hω ↦ ?_) measureReal_nonneg
    rw [mem_preimage, mem_ofPred_eq, hM_def, hn_def, ← smul_eq_mul,
      ← sum_eq_card_smul_finiteMean] at hω
    exact hω.trans (Finset.abs_sum_le_sum_abs _ _)
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add (measureReal_iUnion_le_abs_le hX x) hmean
    _ = _ := by ring

/-- **Moments from an independent sample mean.** Let `X i`, for `i` in a finite type with at
least two elements, be pairwise independent almost everywhere measurable real random variables.
If the sample mean `M` is independent of the sum of squared deviations `∑ (X i - M)²`, then every
`X i` has finite moments of every finite order. -/
theorem memLp_of_indepFun_sampleMean_sumSq [IsFiniteMeasure P] (hι : 2 ≤ Fintype.card ι)
    {X : ι → Ω → ℝ} (hXm : ∀ i, AEMeasurable (X i) P) (hX : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hind : (fun ω ↦ finiteMean ℝ (X · ω)) ⟂ᵢ[P]
      fun ω ↦ ∑ i, (X i ω - finiteMean ℝ (X · ω)) ^ 2)
    {p : ℝ≥0∞} (hp : p ≠ ∞) (i : ι) : MemLp (X i) p P := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hTm : AEMeasurable (fun ω ↦ ∑ k, |X k ω|) P :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦ continuous_abs.measurable.comp_aemeasurable (hXm k)
  have hSSc : Continuous fun z : ι → ℝ ↦ ∑ j, (z j - finiteMean ℝ z) ^ 2 :=
    continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).sub continuous_finiteMean).pow 2
  have hSSm : AEMeasurable (fun ω ↦ ∑ k, (X k ω - finiteMean ℝ (X · ω)) ^ 2) P :=
    hSSc.measurable.comp_aemeasurable (aemeasurable_pi_iff.2 hXm)
  have hTabs (ω : Ω) : |(∑ k, |X k ω|)| = ∑ k, |X k ω| :=
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  -- Tails of almost everywhere measurable functions tend to `0`.
  have htail {Y : Ω → ℝ} (hY : AEMeasurable Y P) :
      Tendsto (fun x : ℝ ↦ P.real {ω | x ≤ |Y ω|}) atTop (𝓝 0) := by
    have := tendsto_measure_dist_ge_atTop hY.aestronglyMeasurable (0 : ℝ)
    simp only [Real.dist_eq, sub_zero] at this
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  have hB := ((htail hSSm).comp (tendsto_pow_atTop two_ne_zero)).add ((htail hTm).const_mul (n ^ 2))
  simp only [hTabs, Function.comp_def, mul_zero, add_zero] at hB
  refine (memLp_of_tail_le_mul (C := 2 * n) hTm (fun q hq _ ↦ ?_) p hp).of_le
    (hXm i).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  · obtain ⟨a, ha⟩ := eventually_atTop.1 (hB.eventually (gt_mem_nhds hq))
    refine ⟨max a 0, fun x hx ↦ ?_⟩
    simp only [hTabs]
    calc _ ≤ _ := measureReal_two_mul_card_mul_le hι hX hind ((le_max_right _ _).trans_lt hx)
      _ ≤ P.real {ω | x ≤ ∑ k, |X k ω|} * q :=
          mul_le_mul_of_nonneg_left (ha x ((le_max_left _ _).trans hx.le)).le measureReal_nonneg
      _ = _ := mul_comm _ _
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, hTabs]
    exact Finset.single_le_sum (f := fun k ↦ |X k ω|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-- For independent real random variables `X k` with common law `μ`, the expectation of
`∏ k, X k ^ m k * exp (i t X k)` factors into moments of `μ` twisted by `exp (i t x)`. -/
private lemma integral_prod_pow_mul_cexp {X : ι → Ω → ℝ} (hX : iIndepFun X P)
    (hXm : ∀ k, AEMeasurable (X k) P) {μ : Measure ℝ} (hmap : ∀ k, P.map (X k) = μ)
    (m : ι → ℕ) (t : ℝ) :
    ∫ ω, ∏ k, (X k ω : ℂ) ^ m k * cexp (t * X k ω * I) ∂P =
      ∏ k, ∫ x, (x : ℂ) ^ m k * cexp (t * x * I) ∂μ := by
  rw [hX.integral_fun_prod_comp (f := fun k (x : ℝ) ↦ (x : ℂ) ^ m k * cexp (t * x * I)) hXm
    (fun k ↦ by fun_prop)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← hmap k, integral_map (hXm k) (by fun_prop)]

/-- Let the `n = k + 2` real random variables `X l` be independent with a common law `μ` that has
a second moment, and let `φ = charFun μ` and `S = ∑ X l`. Then `E[X j X l exp (i t S)]` is
`-φ'' φ ^ (k + 1)` for `j = l` and `-φ' ^ 2 φ ^ k` for `j ≠ l`. -/
private lemma integral_mul_mul_cexp_sum [DecidableEq ι] {X : ι → Ω → ℝ} (hX : iIndepFun X P)
    (hXm : ∀ k, AEMeasurable (X k) P) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hmap : ∀ k, P.map (X k) = μ) (hμ : MemLp id 2 μ) {k : ℕ} (hk : Fintype.card ι = k + 2)
    (t : ℝ) (j l : ι) :
    ∫ ω, ((X j ω * X l ω : ℝ) : ℂ) * cexp (t * (∑ k, X k ω : ℝ) * I) ∂P =
      -if j = l then deriv (deriv (charFun μ)) t * charFun μ t ^ (k + 1)
        else deriv (charFun μ) t ^ 2 * charFun μ t ^ k := by
  set Mo : ℕ → ℂ := fun m ↦ ∫ x, (x : ℂ) ^ m * cexp (t * x * I) ∂μ with hMo
  have hM0 : Mo 0 = charFun μ t := by simp [hMo, charFun_apply_real]
  have hM1 : Mo 1 ^ 2 = -deriv (charFun μ) t ^ 2 := by
    have h := iteratedDeriv_charFun (t := t)
      (hμ.mono_exponent (by norm_num) : MemLp id ((1 : ℕ) : ℝ≥0∞) μ)
    rw [iteratedDeriv_one] at h
    rw [h, hMo]
    linear_combination (∫ x, (x : ℂ) ^ 1 * cexp (t * x * I) ∂μ) ^ 2 * I_sq
  have hM2 : Mo 2 = -deriv (deriv (charFun μ)) t := by
    have h := iteratedDeriv_charFun (t := t) (by simpa using hμ : MemLp id ((2 : ℕ) : ℝ≥0∞) μ)
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    rw [h, hMo]
    simp [I_sq]
  -- Factor the expectation by independence, then evaluate the product of the factors.
  have h := integral_prod_pow_mul_cexp hX hXm hmap
    (fun k ↦ (if k = j then 1 else 0) + (if k = l then 1 else 0)) t
  have hprod : ∏ k, Mo ((if k = j then 1 else 0) + (if k = l then 1 else 0)) =
      if j = l then Mo 2 * Mo 0 ^ (k + 1) else Mo 1 ^ 2 * Mo 0 ^ k := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    by_cases hjl : j = l
    · subst hjl
      rw [Finset.prod_congr rfl (g := fun _ ↦ Mo 0)
        (fun k hk ↦ by simp [Finset.ne_of_mem_erase hk])]
      simp [Finset.card_erase_of_mem, hk]
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hjl, Finset.mem_univ l⟩),
        Finset.prod_congr rfl (g := fun _ ↦ Mo 0) (fun k hk ↦ ?_)]
      · simp [hjl, Ne.symm hjl, Finset.card_erase_of_mem, hk, pow_two, mul_assoc]
      · simp only [Finset.mem_erase] at hk
        simp [hk.1, hk.2.1]
  rw [hprod, hM0, hM2] at h
  have hpt : ∫ ω, ((X j ω * X l ω : ℝ) : ℂ) * cexp (t * (∑ k, X k ω : ℝ) * I) ∂P =
      ∫ ω, ∏ k, (X k ω : ℂ) ^ ((if k = j then 1 else 0) + (if k = l then 1 else 0)) *
        cexp (t * X k ω * I) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [Finset.prod_mul_distrib, ← Complex.exp_sum, ofReal_sum, Finset.mul_sum,
      Finset.sum_mul, pow_add, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ,
      ite_true, ofReal_mul]
  rw [hpt, h]
  split_ifs
  · ring
  · rw [hM1]
    ring

/-- Let the `n = k + 2` real random variables `X l` be independent with a common law `μ` that has
a second moment, and let `φ = charFun μ` and `S = ∑ X l`. Then the sum of squared deviations `SS`
satisfies `E[SS exp (i t S)] = (n - 1) (φ' ^ 2 φ ^ k - φ'' φ ^ (k + 1))`. -/
private lemma integral_sumSq_mul_cexp_sum {X : ι → Ω → ℝ} (hX : iIndepFun X P)
    (hXm : ∀ k, AEMeasurable (X k) P) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hmap : ∀ k, P.map (X k) = μ) (hμ : MemLp id 2 μ) {k : ℕ} (hk : Fintype.card ι = k + 2)
    (t : ℝ) :
    ∫ ω, ((∑ j, (X j ω - finiteMean ℝ (X · ω)) ^ 2 : ℝ) : ℂ) * cexp (t * (∑ j, X j ω : ℝ) * I) ∂P =
      (k + 1) * (deriv (charFun μ) t ^ 2 * charFun μ t ^ k -
        deriv (deriv (charFun μ)) t * charFun μ t ^ (k + 1)) := by
  classical
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by rw [hk]; positivity
  have h2 (j : ι) : MemLp (X j) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hXm j)).1 (hmap j ▸ hμ)
  have hint (j l : ι) : Integrable
      (fun ω ↦ ((X j ω * X l ω : ℝ) : ℂ) * cexp (t * (∑ k, X k ω : ℝ) * I)) P := by
    have hc : Continuous fun z : ι → ℝ ↦
        ((z j * z l : ℝ) : ℂ) * cexp (t * ((∑ k, z k : ℝ) : ℂ) * I) := by fun_prop
    refine Integrable.mono' ((h2 j).integrable_mul (h2 l)).norm
      (hc.comp_aestronglyMeasurable (aemeasurable_pi_iff.2 hXm).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    simp [norm_mul, Complex.norm_exp]
  -- The sum of squared deviations is the quadratic form `∑ j, ∑ l, (δ j l - n⁻¹) X j X l`.
  set c : ι → ι → ℂ := fun j l ↦
    (((if j = l then 1 else 0) - (Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) with hc_def
  have hSS (ω : Ω) : ((∑ j, (X j ω - finiteMean ℝ (X · ω)) ^ 2 : ℝ) : ℂ) *
      cexp (t * (∑ j, X j ω : ℝ) * I) =
        ∑ j, ∑ l, c j l * (((X j ω * X l ω : ℝ) : ℂ) * cexp (t * (∑ k, X k ω : ℝ) * I)) := by
    have hq : ∑ j, (X j ω - finiteMean ℝ (X · ω)) ^ 2 = ∑ j, ∑ l,
        ((if j = l then 1 else 0) - (Fintype.card ι : ℝ)⁻¹) * (X j ω * X l ω) := by
      rw [sum_sub_finiteMean_sq _ 0, finiteMean_eq_inv_smul_sum]
      simp only [sub_zero, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum,
        ← Finset.sum_mul]
      field_simp
    simp only [hq, ofReal_sum, ofReal_mul, Finset.sum_mul, hc_def, mul_assoc]
  simp_rw [hSS]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ (hint j l).const_mul _]
  simp_rw [integral_finsetSum _ fun l _ ↦ (hint _ l).const_mul _, integral_const_mul,
    integral_mul_mul_cexp_sum hX hXm hmap hμ hk t]
  set A := deriv (deriv (charFun μ)) t * charFun μ t ^ (k + 1)
  set B := deriv (charFun μ) t ^ 2 * charFun μ t ^ k
  have hinner (j : ι) : ∑ l, c j l * -(if j = l then A else B) =
      (1 - ((k : ℂ) + 2)⁻¹) * -A + (k + 1) * (-((k : ℂ) + 2)⁻¹ * -B) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_congr rfl
      (g := fun _ ↦ -((k : ℂ) + 2)⁻¹ * -B) fun l hl ↦ ?_]
    · simp [hc_def, hk, Finset.card_erase_of_mem]
    · simp [hc_def, hk, Ne.symm (Finset.ne_of_mem_erase hl)]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, hk, nsmul_eq_mul]
  have hk2 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
  push_cast
  field_simp
  ring

/-- If the characteristic function `φ` of a probability measure `μ` on `ℝ` with a second moment
satisfies `φ'' φ - φ' ^ 2 = c φ ^ 2` wherever `φ ≠ 0`, then `μ` is the normal law with the mean
and the variance of `μ`. -/
private lemma eq_gaussianReal_of_deriv_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {c : ℂ}
    (h : ∀ t, charFun μ t ≠ 0 → deriv (deriv (charFun μ)) t * charFun μ t -
      deriv (charFun μ) t ^ 2 = c * charFun μ t ^ 2) :
    μ = gaussianReal (∫ x, x ∂μ) (variance id μ).toNNReal := by
  have hμ1 : MemLp id ((1 : ℕ) : ℝ≥0∞) μ := hμ.mono_exponent (by norm_num)
  have hμ2 : MemLp id ((2 : ℕ) : ℝ≥0∞) μ := by simpa using hμ
  have hφd : ContDiff ℝ 2 (charFun μ) := contDiff_charFun hμ2
  have hd1 : deriv (charFun μ) 0 = I * (∫ x, x ∂μ : ℝ) := by
    have h1 := iteratedDeriv_charFun_zero hμ1
    rw [iteratedDeriv_one] at h1
    rw [h1, pow_one]
    congr 1
    simp
  have hd2 : deriv (deriv (charFun μ)) 0 = -(∫ x, x ^ 2 ∂μ : ℝ) := by
    have h2 := iteratedDeriv_charFun_zero hμ2
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    rw [h2]
    simp [I_sq]
  have hφ0 : charFun μ 0 = 1 := by simp [charFun_zero]
  have hc : c = -(variance id μ : ℂ) := by
    have h0 := h 0 (by rw [hφ0]; exact one_ne_zero)
    rw [hφ0, hd1, hd2, variance_eq_sub hμ] at *
    simp only [Pi.pow_apply, id_eq] at h0 ⊢
    push_cast
    linear_combination -h0 - ((∫ x, x ∂μ : ℝ) : ℂ) ^ 2 * I_sq
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hdf' : ∀ t, HasDerivAt (deriv (charFun μ)) (deriv (deriv (charFun μ)) t) t := by
    have h' := hφd.differentiable_iteratedDeriv 1 (by norm_num)
    rw [iteratedDeriv_one] at h'
    exact fun t ↦ (h' t).hasDerivAt
  rw [eq_cexp_of_mul_sub_sq_eq_mul_sq (fun t ↦ (hφd.differentiable (by norm_num) t).hasDerivAt)
    hdf' h hφ0 hd1 t, charFun_gaussianReal, Real.coe_toNNReal _ (variance_nonneg _ _), hc]
  congr 1
  ring

/-- **Independence of the sample mean and the sum of squared deviations characterizes the
normal law.** Let `X i`, for `i` in a finite type with at least two elements, be independent and
identically distributed real random variables. If the sample mean `M` is independent of the sum
of squared deviations `∑ (X i - M)²`, then every `X i` is normal. No moment is assumed. -/
theorem hasGaussianLaw_of_indepFun_sampleMean_sumSq (hι : 2 ≤ Fintype.card ι) {X : ι → Ω → ℝ}
    (hX : iIndepFun X P) (hid : ∀ i j, IdentDistrib (X i) (X j) P P)
    (hind : (fun ω ↦ finiteMean ℝ (X · ω)) ⟂ᵢ[P]
      fun ω ↦ ∑ i, (X i ω - finiteMean ℝ (X · ω)) ^ 2) (i : ι) :
    HasGaussianLaw (X i) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 2 := ⟨_, (Nat.sub_add_cancel hι).symm⟩
  have hXm (j : ι) : AEMeasurable (X j) P := (hid j i).aemeasurable_fst
  have hXv : AEMeasurable (fun ω ↦ (X · ω)) P := aemeasurable_pi_iff.2 hXm
  set μ := P.map (X i) with hμ_def
  have hmap (j : ι) : P.map (X j) = μ := (hid j i).map_eq
  have hμ2 : MemLp id 2 μ := (memLp_map_measure_iff aestronglyMeasurable_id (hXm i)).2
    (memLp_of_indepFun_sampleMean_sumSq hι hXm (fun _ _ h ↦ hX.indepFun h) hind
      ENNReal.ofNat_ne_top i)
  set φ := charFun μ
  set SS : Ω → ℝ := fun ω ↦ ∑ j, (X j ω - finiteMean ℝ (X · ω)) ^ 2
  -- Independence of `M` and `SS`, with `∑ X j = n M`, gives `E[SS exp (i t S)] = E[SS] φ ^ n`.
  have hfac (t : ℝ) : ∫ ω, (SS ω : ℂ) * cexp (t * (∑ j, X j ω : ℝ) * I) ∂P =
      ((∫ ω, SS ω ∂P : ℝ) : ℂ) * φ t ^ (k + 2) := by
    have hSM (ω : Ω) : ∑ j, X j ω = (Fintype.card ι : ℝ) * finiteMean ℝ (X · ω) := by
      rw [← smul_eq_mul, ← sum_eq_card_smul_finiteMean]
    have hE : ∫ ω, cexp (t * (∑ j, X j ω : ℝ) * I) ∂P = φ t ^ (k + 2) := by
      have h := integral_prod_pow_mul_cexp hX hXm hmap (fun _ ↦ 0) t
      simp only [pow_zero, one_mul, Finset.prod_const, Finset.card_univ, hk,
        ← charFun_apply_real] at h
      rw [← h]
      simp [← Complex.exp_sum, Finset.mul_sum, Finset.sum_mul]
    have hSSc : Continuous fun z : ι → ℝ ↦ ∑ j, (z j - finiteMean ℝ z) ^ 2 :=
      continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).sub continuous_finiteMean).pow 2
    calc ∫ ω, (SS ω : ℂ) * cexp (t * (∑ j, X j ω : ℝ) * I) ∂P
        = ∫ ω, (fun y : ℝ ↦ cexp (t * ((Fintype.card ι : ℝ) * y : ℝ) * I))
            (finiteMean ℝ (X · ω)) * (fun y : ℝ ↦ (y : ℂ)) (SS ω) ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          simp only [hSM]
          ring
      _ = (∫ ω, cexp (t * (∑ j, X j ω : ℝ) * I) ∂P) * ∫ ω, (SS ω : ℂ) ∂P := by
          refine (hind.integral_fun_comp_mul_comp
            (f := fun y : ℝ ↦ cexp (t * ((Fintype.card ι : ℝ) * y : ℝ) * I))
            (g := fun y : ℝ ↦ (y : ℂ)) (continuous_finiteMean.measurable.comp_aemeasurable hXv)
            (hSSc.measurable.comp_aemeasurable hXv) (by fun_prop) (by fun_prop)).trans ?_
          simp only [hSM]
      _ = ((∫ ω, SS ω ∂P : ℝ) : ℂ) * φ t ^ (k + 2) := by
          rw [hE, integral_complex_ofReal, mul_comm]
  -- Hence `φ'' φ - φ' ^ 2 = -(E[SS] / (n - 1)) φ ^ 2` wherever `φ ≠ 0`.
  have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hμeq := eq_gaussianReal_of_deriv_charFun hμ2 (c := -((∫ ω, SS ω ∂P : ℝ) : ℂ) / (k + 1))
    fun t ht ↦ by
      have e := (hfac t).symm.trans (integral_sumSq_mul_cexp_sum hX hXm hmap hμ2 hk t)
      refine mul_left_cancel₀ (mul_ne_zero hk1 (pow_ne_zero k ht)) ?_
      linear_combination e + ((∫ ω, SS ω ∂P : ℝ) : ℂ) * φ t ^ (k + 2) * mul_inv_cancel₀ hk1
  exact ⟨hXm i, by rw [← hμ_def, hμeq]; infer_instance⟩

end TauCeti
