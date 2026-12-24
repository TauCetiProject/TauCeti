/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Stratified sampling: mean, variance, proportional and Neyman allocation

Stratified sampling estimates `∫ f dQ` by cutting the space into finitely many strata, the fibres
of a map `s : α → ι`, and sampling each stratum separately. Stratum `h` has weight
`ω_h = Q(s = h)` (`TauCeti.stratumWeight`) and receives `n h` points `X (h, j)`, `j < n h`, whose
law is `Q` conditioned on the stratum. The estimate is `∑_h ω_h (1/n_h) ∑_{j < n_h} f(X (h, j))`
(`TauCeti.stratifiedEstimator`).

Write `μ_h` and `σ_h²` for the mean and the variance of `f` under `Q[|s ⁻¹' {h}]`. If every
stratum of positive weight is sampled, the estimate has mean `∫ f dQ`, and if moreover the points
are pairwise independent and `f ∈ L²(Q)`, it has variance `∑_h ω_h² σ_h² / n_h`. Strata of weight
zero may be left without points; they could not receive any, as their conditional law is the zero
measure.

With `N` points in all, two allocations are compared with this formula:

* **proportional**, `n_h = N ω_h`: the variance is `(1/N) ∑_h ω_h σ_h²`, which is the variance
  `Var_Q(f) / N` of `N` independent points of law `Q`, less the variance `∑_h ω_h (μ_h - μ)²`
  between the strata divided by `N`;
* **Neyman's**, `n_h` proportional to `ω_h σ_h`: the variance is `(∑_h ω_h σ_h)² / N`, and no
  allocation of `N` points does better.

## Main results

* `TauCeti.integral_stratifiedEstimator`: the estimate is unbiased, without independence.
* `TauCeti.variance_stratifiedEstimator`: its variance is `∑_h ω_h² σ_h² / n_h`.
* `TauCeti.variance_eq_sum_stratumWeight_mul_add`: the variance of `f` is the sum of the parts
  within and between the strata.
* `TauCeti.variance_stratifiedEstimator_of_proportional`,
  `TauCeti.variance_stratifiedEstimator_le_of_proportional`: proportional allocation never loses
  against plain sampling, and the exact gain.
* `TauCeti.sq_sum_le_variance_stratifiedEstimator`,
  `TauCeti.variance_stratifiedEstimator_eq_sq_sum_iff`: Neyman's lower bound, attained exactly
  when `n_h ∑_k ω_k σ_k = N ω_h σ_h` for every `h`.

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, chapter 8 (Variance reduction),
  §8.4 (Stratification), (8.6)–(8.9), (8.13), (8.14), (8.17) and (8.18), pp. 10–14; file
  `Ch-var-basic.pdf` at artowen.su.domains/mc.
* J. Neyman, *On the two different aspects of the representative method: the method of stratified
  sampling and the method of purposive selection*, J. Roy. Statist. Soc. 97 (1934), 558–625.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti

variable {α Ω ι : Type*} [MeasurableSpace α] {mΩ : MeasurableSpace Ω} {Q : Measure α}
  {P : Measure Ω} {s : α → ι} {f : α → ℝ}

/-- The weight `ω_h = Q(s = h)` of the stratum `h` of a stratum map `s`. -/
noncomputable def stratumWeight (Q : Measure α) (s : α → ι) (h : ι) : ℝ :=
  Q.real (s ⁻¹' {h})

theorem stratumWeight_def (Q : Measure α) (s : α → ι) (h : ι) :
    stratumWeight Q s h = Q.real (s ⁻¹' {h}) := (rfl)

theorem stratumWeight_nonneg (Q : Measure α) (s : α → ι) (h : ι) : 0 ≤ stratumWeight Q s h :=
  measureReal_nonneg

/-- For a finite measure `Q`, the weight of a stratum times the conditional mean of `f` on it is the
integral of `f` over the stratum. -/
theorem stratumWeight_mul_integral_cond [IsFiniteMeasure Q] (s : α → ι) (f : α → ℝ) (h : ι) :
    stratumWeight Q s h * ∫ x, f x ∂Q[|s ⁻¹' {h}] = ∫ x in s ⁻¹' {h}, f x ∂Q := by
  rw [← Q.toNNReal_smul_integral_cond_eq_setIntegral _ f (measure_ne_top _ _), NNReal.smul_def,
    smul_eq_mul, stratumWeight_def, measureReal_def, ENNReal.coe_toNNReal_eq_toReal]

variable [Fintype ι]

/-- **The law of total expectation over strata**: the conditional means of an integrable `f`,
weighted by the strata, sum to `∫ f dQ`. -/
theorem sum_stratumWeight_mul_integral_cond [IsFiniteMeasure Q]
    (hs : ∀ h, MeasurableSet (s ⁻¹' {h})) (hf : Integrable f Q) :
    ∑ h, stratumWeight Q s h * ∫ x, f x ∂Q[|s ⁻¹' {h}] = ∫ x, f x ∂Q := by
  simp_rw [stratumWeight_mul_integral_cond]
  rw [← integral_iUnion_fintype hs (pairwise_disjoint_fiber s) fun _ ↦ hf.integrableOn,
    ← Set.preimage_iUnion, Set.iUnion_of_singleton, Set.preimage_univ, setIntegral_univ]

/-- The weights of the strata of a probability measure sum to `1`. -/
theorem sum_stratumWeight [IsProbabilityMeasure Q] (hs : ∀ h, MeasurableSet (s ⁻¹' {h})) :
    ∑ h, stratumWeight Q s h = 1 := by
  have h1 := sum_measureReal_preimage_singleton (μ := Q) (f := s) univ fun h _ ↦ hs h
  simpa [stratumWeight_def] using h1

/-- **Decomposition of the variance over strata**: the variance of `f` is the weighted sum of its
variances within the strata plus the variance `∑_h ω_h (μ_h - μ)²` between them (Owen, (8.9)). -/
theorem variance_eq_sum_stratumWeight_mul_add [IsProbabilityMeasure Q]
    (hs : ∀ h, MeasurableSet (s ⁻¹' {h})) (hf : MemLp f 2 Q) :
    Var[f; Q] = ∑ h, stratumWeight Q s h * Var[f; Q[|s ⁻¹' {h}]] +
      ∑ h, stratumWeight Q s h * (∫ x, f x ∂Q[|s ⁻¹' {h}] - ∫ x, f x ∂Q) ^ 2 := by
  have hsq : Integrable (fun x ↦ (f x - ∫ y, f y ∂Q) ^ 2) Q :=
    (hf.sub (memLp_const _)).integrable_sq
  rw [variance_eq_integral hf.aemeasurable, ← sum_add_distrib,
    ← sum_stratumWeight_mul_integral_cond hs hsq]
  refine sum_congr rfl fun h _ ↦ ?_
  rcases eq_or_ne (Q (s ⁻¹' {h})) 0 with h0 | h0
  · simp [stratumWeight_def, measureReal_def, h0]
  have := cond_isProbabilityMeasure h0
  have hfh : MemLp f 2 Q[|s ⁻¹' {h}] := (hf.restrict _).smul_measure (ENNReal.inv_ne_top.2 h0)
  rw [← mul_add, ← integral_sub_sq_eq_variance_add hfh]

/-- The stratified estimate `∑_h ω_h (1/n_h) ∑_{j < n_h} f(X (h, j))` of `∫ f dQ`, from `n h` points
`X (h, j)` in stratum `h` of the map `s`. A stratum with `n h = 0` contributes `0`. -/
noncomputable def stratifiedEstimator (Q : Measure α) (s : α → ι) (f : α → ℝ) (n : ι → ℕ)
    (X : ι × ℕ → Ω → α) (ω : Ω) : ℝ :=
  ∑ h, stratumWeight Q s h * ((n h : ℝ)⁻¹ * ∑ j ∈ range (n h), f (X (h, j) ω))

theorem stratifiedEstimator_def (Q : Measure α) (s : α → ι) (f : α → ℝ) (n : ι → ℕ)
    (X : ι × ℕ → Ω → α) (ω : Ω) :
    stratifiedEstimator Q s f n X ω =
      ∑ h, stratumWeight Q s h * ((n h : ℝ)⁻¹ * ∑ j ∈ range (n h), f (X (h, j) ω)) := (rfl)

variable {n : ι → ℕ} {X : ι × ℕ → Ω → α}

omit [Fintype ι] in
/-- The value of `f` at a sampled point inherits the moments of `f` under `Q`. -/
private theorem memLp_comp_stratum {p : ENNReal} (hf : MemLp f p Q)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P) [IsProbabilityMeasure P]
    {k : ι × ℕ} (hk : k.2 < n k.1) : MemLp (fun ω ↦ f (X k ω)) p P := by
  refine (hX k hk).memLp_comp ((hf.restrict _).smul_measure (ENNReal.inv_ne_top.2 fun h0 ↦ ?_))
  have := (hX k hk).isProbabilityMeasure_iff.1 ‹_›
  exact IsProbabilityMeasure.ne_zero Q[|s ⁻¹' {k.1}] (cond_eq_zero_of_meas_eq_zero h0)

/-- **Stratified sampling is unbiased**: if every stratum of nonzero weight receives a point, the
estimate has mean `∫ f dQ` (Owen, (8.7)). The points need not be independent. -/
theorem integral_stratifiedEstimator [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (hs : ∀ h, MeasurableSet (s ⁻¹' {h})) (hf : Integrable f Q)
    (hn : ∀ h, stratumWeight Q s h ≠ 0 → n h ≠ 0)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P) :
    ∫ ω, stratifiedEstimator Q s f n X ω ∂P = ∫ x, f x ∂Q := by
  have hi (h : ι) (j : ℕ) (hj : j ∈ range (n h)) : Integrable (fun ω ↦ f (X (h, j) ω)) P :=
    memLp_one_iff_integrable.1
      (memLp_comp_stratum (memLp_one_iff_integrable.2 hf) hX (mem_range.1 hj))
  simp_rw [stratifiedEstimator_def]
  rw [integral_finsetSum _ fun h _ ↦
    ((integrable_finsetSum _ (hi h)).const_mul _).const_mul _,
    ← sum_stratumWeight_mul_integral_cond hs hf]
  refine sum_congr rfl fun h _ ↦ ?_
  rcases eq_or_ne (stratumWeight Q s h) 0 with h0 | h0
  · simp [h0]
  have hval (j : ℕ) (hj : j ∈ range (n h)) :
      ∫ ω, f (X (h, j) ω) ∂P = ∫ x, f x ∂Q[|s ⁻¹' {h}] :=
    (hX (h, j) (mem_range.1 hj)).integral_comp
      (hf.aestronglyMeasurable.mono_ac cond_absolutelyContinuous)
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ (hi h), sum_congr rfl hval,
    sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (hn h h0))]

/-- **The variance of stratified sampling**: for pairwise independent points and `f ∈ L²(Q)`, the
estimate has variance `∑_h ω_h² σ_h² / n_h` (Owen, (8.8)). Strata without points contribute `0` to
both sides, so nothing is assumed on `n`. -/
theorem variance_stratifiedEstimator [IsProbabilityMeasure P] (hf : MemLp f 2 Q)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P)
    (hindep : {k : ι × ℕ | k.2 < n k.1}.Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    Var[stratifiedEstimator Q s f n X; P] =
      ∑ h, stratumWeight Q s h ^ 2 * Var[f; Q[|s ⁻¹' {h}]] / n h := by
  set c : ι → ℝ := fun h ↦ stratumWeight Q s h * (n h : ℝ)⁻¹ with hc
  have hsum : stratifiedEstimator Q s f n X =
      ∑ k ∈ univ.sigma fun h ↦ range (n h), fun ω ↦ c k.1 * f (X (k.1, k.2) ω) := by
    ext ω
    simp only [stratifiedEstimator_def, Finset.sum_apply, sum_sigma, hc, ← mul_sum, mul_assoc]
  have hfm (h : ι) : AEMeasurable f Q[|s ⁻¹' {h}] :=
    hf.aemeasurable.mono_ac cond_absolutelyContinuous
  have hfX (k : ι × ℕ) (hk : k.2 < n k.1) : AEMeasurable (fun x ↦ c k.1 * f x) (P.map (X k)) := by
    rw [(hX k hk).map_eq]
    exact (hfm k.1).const_mul _
  rw [hsum, IndepFun.variance_sum
    (fun k hk ↦ (memLp_comp_stratum (k := (k.1, k.2)) hf hX (by simpa using hk)).const_mul _)
    fun k hk l hl hkl ↦ ?_, sum_sigma]
  · refine sum_congr rfl fun h _ ↦ ?_
    have hval (j : ℕ) (hj : j ∈ range (n h)) :
        Var[fun ω ↦ c h * f (X (h, j) ω); P] = c h ^ 2 * Var[f; Q[|s ⁻¹' {h}]] := by
      rw [variance_const_mul, ← (hX (h, j) (mem_range.1 hj)).variance_comp (hfm h),
        Function.comp_def]
    rw [sum_congr rfl hval, sum_const, card_range, nsmul_eq_mul, hc]
    rcases eq_or_ne (n h) 0 with h0 | h0
    · simp [h0]
    · field_simp
  · have hk' : k.2 < n k.1 := by simpa using hk
    have hl' : l.2 < n l.1 := by simpa using hl
    exact (hindep (x := (k.1, k.2)) hk' (y := (l.1, l.2)) hl' fun h ↦ hkl (Sigma.ext
      (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))).comp₀
      (hX (k.1, k.2) hk').aemeasurable (hX (l.1, l.2) hl').aemeasurable
      (hfX (k.1, k.2) hk') (hfX (l.1, l.2) hl')

/-! ### Proportional allocation -/

/-- **The variance under proportional allocation** `n_h = N ω_h` is the within-strata variance
`∑_h ω_h σ_h²` divided by `N` (Owen, (8.13)). -/
theorem variance_stratifiedEstimator_of_proportional [IsProbabilityMeasure P] {N : ℝ}
    (hprop : ∀ h, (n h : ℝ) = N * stratumWeight Q s h) (hf : MemLp f 2 Q)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P)
    (hindep : {k : ι × ℕ | k.2 < n k.1}.Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    Var[stratifiedEstimator Q s f n X; P] =
      (∑ h, stratumWeight Q s h * Var[f; Q[|s ⁻¹' {h}]]) / N := by
  rw [variance_stratifiedEstimator hf hX hindep, sum_div]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [hprop h]
  rcases eq_or_ne (stratumWeight Q s h) 0 with h0 | h0
  · simp [h0]
  · rw [pow_two, mul_assoc, mul_comm N, mul_div_mul_left _ _ h0]

/-- **The gain of proportional allocation** over `N` independent points of law `Q`, whose mean has
variance `Var_Q(f) / N`, is the variance `∑_h ω_h (μ_h - μ)²` between the strata divided by `N`
(Owen, (8.14)). -/
theorem variance_div_sub_variance_stratifiedEstimator_of_proportional [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {N : ℝ} (hs : ∀ h, MeasurableSet (s ⁻¹' {h}))
    (hprop : ∀ h, (n h : ℝ) = N * stratumWeight Q s h) (hf : MemLp f 2 Q)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P)
    (hindep : {k : ι × ℕ | k.2 < n k.1}.Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    Var[f; Q] / N - Var[stratifiedEstimator Q s f n X; P] =
      (∑ h, stratumWeight Q s h * (∫ x, f x ∂Q[|s ⁻¹' {h}] - ∫ x, f x ∂Q) ^ 2) / N := by
  rw [variance_stratifiedEstimator_of_proportional hprop hf hX hindep,
    variance_eq_sum_stratumWeight_mul_add hs hf, ← sub_div, add_sub_cancel_left]

/-- **Proportional allocation never loses against plain sampling**: with `n_h = N ω_h` points in
stratum `h`, the variance is at most the variance `Var_Q(f) / N` of the mean of `N` independent
points of law `Q`. -/
theorem variance_stratifiedEstimator_le_of_proportional [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {N : ℝ} (hs : ∀ h, MeasurableSet (s ⁻¹' {h}))
    (hprop : ∀ h, (n h : ℝ) = N * stratumWeight Q s h) (hf : MemLp f 2 Q)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P)
    (hindep : {k : ι × ℕ | k.2 < n k.1}.Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    Var[stratifiedEstimator Q s f n X; P] ≤ Var[f; Q] / N := by
  have hN : N = ∑ h, (n h : ℝ) := by
    rw [sum_congr rfl fun h _ ↦ hprop h, ← mul_sum, sum_stratumWeight hs, mul_one]
  rw [← sub_nonneg,
    variance_div_sub_variance_stratifiedEstimator_of_proportional hs hprop hf hX hindep, hN]
  exact div_nonneg (sum_nonneg fun h _ ↦ mul_nonneg (stratumWeight_nonneg Q s h) (sq_nonneg _))
    (sum_nonneg fun h _ ↦ Nat.cast_nonneg _)

/-! ### Neyman allocation -/

/-- The defect in the Cauchy–Schwarz inequality `(∑ a_h)² / ∑ n_h ≤ ∑ a_h² / n_h` as a sum of
squares, when `a_h` vanishes wherever `n_h` does. -/
private theorem sum_sq_div_eq_sq_sum_div_add (n : ι → ℕ) {a : ι → ℝ}
    (ha : ∀ h, a h ≠ 0 → n h ≠ 0) :
    ∑ h, a h ^ 2 / n h = (∑ h, a h) ^ 2 / (∑ h, n h : ℕ) +
      ∑ h, n h * (a h / n h - (∑ k, a k) / (∑ k, n k : ℕ)) ^ 2 := by
  set A := ∑ h, a h with hA
  set N : ℝ := ((∑ h, n h : ℕ) : ℝ) with hN
  have hterm (t : ℝ) (h : ι) : (n h : ℝ) * (a h / n h - t) ^ 2 =
      a h ^ 2 / n h - 2 * t * a h + t ^ 2 * n h := by
    rcases eq_or_ne (n h) 0 with h0 | h0
    · simp [h0, not_not.1 fun h1 ↦ ha h h1 h0]
    · field_simp
      ring
  rw [sum_congr rfl fun h _ ↦ hterm _ h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← hA, ← Nat.cast_sum, ← hN]
  rcases eq_or_ne N 0 with h0 | h0
  · simp [h0]
  · field_simp
    ring

/-- Equality in the Cauchy–Schwarz inequality `(∑ a_h)² / ∑ n_h ≤ ∑ a_h² / n_h`. -/
private theorem sum_sq_div_eq_sq_sum_div_iff (n : ι → ℕ) {a : ι → ℝ}
    (ha : ∀ h, a h ≠ 0 → n h ≠ 0) :
    ∑ h, a h ^ 2 / n h = (∑ h, a h) ^ 2 / (∑ h, n h : ℕ) ↔
      ∀ h, (n h : ℝ) * ∑ k, a k = (∑ k, n k : ℕ) * a h := by
  rw [sum_sq_div_eq_sq_sum_div_add n ha, add_eq_left,
    sum_eq_zero_iff_of_nonneg fun h _ ↦ by positivity]
  refine forall_congr' fun h ↦ ?_
  rcases eq_or_ne (n h) 0 with h0 | h0
  · simp [h0, not_not.1 fun h1 ↦ ha h h1 h0]
  have hN : ((∑ k, n k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun h1 ↦
    h0 (sum_eq_zero_iff.1 h1 h (mem_univ h))
  have h0' : (n h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
  simp only [mem_univ, true_imp_iff, mul_eq_zero, h0', false_or, pow_eq_zero_iff two_ne_zero,
    sub_eq_zero]
  rw [div_eq_div_iff h0' hN, eq_comm, mul_comm (n h : ℝ), mul_comm _ (a h)]

variable (hn : ∀ h, stratumWeight Q s h ≠ 0 → n h ≠ 0)

include hn in
/-- **Neyman's lower bound**: if every stratum of nonzero weight receives a point, no allocation of
`∑_h n_h` points gives the stratified estimate a variance below `(∑_h ω_h σ_h)² / ∑_h n_h`
(Owen, (8.18)). -/
theorem sq_sum_le_variance_stratifiedEstimator [IsProbabilityMeasure P] (hf : MemLp f 2 Q)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P)
    (hindep : {k : ι × ℕ | k.2 < n k.1}.Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    (∑ h, stratumWeight Q s h * √Var[f; Q[|s ⁻¹' {h}]]) ^ 2 / (∑ h, n h : ℕ) ≤
      Var[stratifiedEstimator Q s f n X; P] := by
  have hsq (h : ι) : stratumWeight Q s h ^ 2 * Var[f; Q[|s ⁻¹' {h}]] =
      (stratumWeight Q s h * √Var[f; Q[|s ⁻¹' {h}]]) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _)]
  simp_rw [variance_stratifiedEstimator hf hX hindep, hsq]
  rw [sum_sq_div_eq_sq_sum_div_add n fun h h0 ↦ hn h (left_ne_zero_of_mul h0)]
  exact le_add_of_nonneg_right (sum_nonneg fun h _ ↦ by positivity)

include hn in
/-- **Neyman allocation is optimal, and only it**: if every stratum of nonzero weight receives a
point, the variance equals the lower bound `(∑_h ω_h σ_h)² / N`, `N = ∑_h n_h`, if and only if
`n_h ∑_k ω_k σ_k = N ω_h σ_h` for every `h` (Owen, (8.17)). -/
theorem variance_stratifiedEstimator_eq_sq_sum_iff [IsProbabilityMeasure P] (hf : MemLp f 2 Q)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P)
    (hindep : {k : ι × ℕ | k.2 < n k.1}.Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    Var[stratifiedEstimator Q s f n X; P] =
        (∑ h, stratumWeight Q s h * √Var[f; Q[|s ⁻¹' {h}]]) ^ 2 / (∑ h, n h : ℕ) ↔
      ∀ h, (n h : ℝ) * ∑ k, stratumWeight Q s k * √Var[f; Q[|s ⁻¹' {k}]] =
        (∑ k, n k : ℕ) * (stratumWeight Q s h * √Var[f; Q[|s ⁻¹' {h}]]) := by
  have hsq (h : ι) : stratumWeight Q s h ^ 2 * Var[f; Q[|s ⁻¹' {h}]] =
      (stratumWeight Q s h * √Var[f; Q[|s ⁻¹' {h}]]) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _)]
  simp_rw [variance_stratifiedEstimator hf hX hindep, hsq]
  exact sum_sq_div_eq_sq_sum_div_iff n fun h h0 ↦ hn h (left_ne_zero_of_mul h0)

end TauCeti
