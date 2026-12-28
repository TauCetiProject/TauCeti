/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.Convex.FiniteMean
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Moments.Tail.Independent

/-!
# Independence of the sample mean and the sum of squared deviations

Let `X₁, …, Xₙ`, `n ≥ 2`, be independent and identically distributed real random variables, with
sample mean `M = TauCeti.finiteMean ℝ (X · ω)` and sum of squared deviations `SS = ∑ (Xᵢ - M)²`. If
`M` and `SS` are independent, then the common law is normal. No moment is assumed.

* `TauCeti.memLp_of_indepFun_sampleMean_sumSq`: if the `Xᵢ` are pairwise independent and `M` is
  independent of `SS`, then every `Xᵢ` has finite moments of every finite order. With
  `T = ∑ |Xᵢ|`, the event `T ≥ 2 n x` forces two of the `|Xᵢ|` to be at least `x`, or `|n M| ≥ x`
  together with `SS ≥ x²`, and `TauCeti.memLp_of_indepFun_of_le_sum_abs_imp` applies.
* `TauCeti.hasGaussianLaw_of_indepFun_sampleMean_sumSq`: the characterization itself. Expanding
  `SS` and using independence, the characteristic function `φ` of the common law satisfies
  `E[SS] φ ^ n = (n - 1) (φ' ^ 2 φ ^ (n - 2) - φ'' φ ^ (n - 1))`, which says that
  `φ'' φ - φ' ^ 2 = -σ² φ²` wherever `φ ≠ 0`, and
  `TauCeti.Probability.eq_gaussianReal_of_deriv_charFun` identifies the law as normal.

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

/-- **Moments from an independent sample mean.** Let `X i`, for `i` in a finite type with at
least two elements, be pairwise independent almost everywhere measurable real random variables.
If the sample mean `M` is independent of the sum of squared deviations `∑ (X i - M)²`, then every
`X i` has finite moments of every finite order. -/
theorem memLp_of_indepFun_sampleMean_sumSq [IsFiniteMeasure P] (hι : 2 ≤ Fintype.card ι)
    {X : ι → Ω → ℝ} (hXm : ∀ i, AEMeasurable (X i) P) (hX : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hind : (fun ω ↦ finiteMean ℝ (X · ω)) ⟂ᵢ[P]
      fun ω ↦ ∑ i, (X i ω - finiteMean ℝ (X · ω)) ^ 2)
    {p : ℝ≥0∞} (hp : p ≠ ∞) (i : ι) : MemLp (X i) p P := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hSSm : AEMeasurable (fun ω ↦ ∑ k, (X k ω - finiteMean ℝ (X · ω)) ^ 2) P :=
    (show Continuous fun z : ι → ℝ ↦ ∑ j, (z j - finiteMean ℝ z) ^ 2 by fun_prop).measurable
      |>.comp_aemeasurable (aemeasurable_pi_iff.2 hXm)
  refine memLp_of_indepFun_of_le_sum_abs_imp (C := 2 * n) hXm hX hSSm
    (hind.comp (measurable_const_mul n) measurable_id) (ae_of_all _ fun ω ↦ ?_)
    (tendsto_pow_atTop two_ne_zero) (fun x hx ↦ ae_of_all _ fun ω hω ↦ ?_) hp i
  · rw [Function.comp_apply, hn_def, ← smul_eq_mul, ← sum_eq_card_smul_finiteMean]
    exact Finset.abs_sum_le_sum_abs _ _
  · exact (two_le_abs_or_le_abs_sum_and_sq_le hι (X · ω) hx hω).imp_right fun h ↦
      ⟨h.1, h.2.trans (le_abs_self _)⟩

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
    rw [deriv_deriv_charFun hμ, neg_neg]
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
            ((show Continuous fun z : ι → ℝ ↦ ∑ j, (z j - finiteMean ℝ z) ^ 2 by fun_prop)
              |>.measurable.comp_aemeasurable hXv) (by fun_prop) (by fun_prop)).trans ?_
          simp only [hSM]
      _ = ((∫ ω, SS ω ∂P : ℝ) : ℂ) * φ t ^ (k + 2) := by
          rw [hE, integral_complex_ofReal, mul_comm]
  -- Hence `φ'' φ - φ' ^ 2 = -(E[SS] / (n - 1)) φ ^ 2` wherever `φ ≠ 0`.
  have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hμeq := Probability.eq_gaussianReal_of_deriv_charFun hμ2
    (c := -((∫ ω, SS ω ∂P : ℝ) : ℂ) / (k + 1)) fun t ht ↦ by
      have e := (hfac t).symm.trans (integral_sumSq_mul_cexp_sum hX hXm hmap hμ2 hk t)
      refine mul_left_cancel₀ (mul_ne_zero hk1 (pow_ne_zero k ht)) ?_
      linear_combination e + ((∫ ω, SS ω ∂P : ℝ) : ℂ) * φ t ^ (k + 2) * mul_inv_cancel₀ hk1
  exact ⟨hXm i, by rw [← hμ_def, hμeq]; infer_instance⟩

end TauCeti
