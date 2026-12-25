/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Statistics.Samples.EmpiricalMean
import TauCeti.Algebra.Order.BigOperators.Field
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Stratified sampling: mean, variance, proportional and Neyman allocation

Stratified sampling estimates `∫ f dQ` by cutting the space into finitely many strata, the fibres
of a map `s : α → ι`, and sampling each stratum separately. Stratum `h` has weight
`ω_h = Q(s = h)` (`MeasureTheory.Measure.stratumWeight`) and receives `n h` points `X (h, j)`,
`j < n h`, whose law is `Q` conditioned on the stratum. The estimate is
`∑_h ω_h (1/n_h) ∑_{j < n_h} f(X (h, j))` (`MeasureTheory.Measure.stratifiedEstimator`), the
weighted sum of the empirical means `TauCeti.empiricalMean` in the strata.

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

All are in the namespace `MeasureTheory.Measure`.

* `integral_stratifiedEstimator`: the estimate is unbiased, without independence.
* `variance_stratifiedEstimator`: its variance is `∑_h ω_h² σ_h² / n_h`.
* `variance_stratifiedEstimator_of_factorsThrough`: the variance is zero for an observable that is
  constant on each stratum.
* `sum_stratumWeight`: the weights of the strata of a finite measure sum to its total mass.
* `variance_eq_sum_stratumWeight_mul_add`: the variance of `f` is the sum of the parts within and
  between the strata.
* `variance_stratifiedEstimator_of_proportional`: the variance `(1/N) ∑_h ω_h σ_h²` of proportional
  allocation.
* `variance_div_sub_variance_stratifiedEstimator_of_proportional`: its exact gain
  `(1/N) ∑_h ω_h (μ_h - μ)²` over plain sampling.
* `variance_stratifiedEstimator_le_of_proportional`: it never loses against plain sampling.
* `sq_sum_le_variance_stratifiedEstimator`, `variance_stratifiedEstimator_eq_sq_sum_iff`: Neyman's
  lower bound, attained exactly when `n_h ∑_k ω_k σ_k = N ω_h σ_h` for every `h`. A stratum may be
  left without points if `ω_h σ_h = 0`.

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, chapter 8 (Variance reduction),
  §8.4 (Stratification), (8.6)–(8.9), (8.13), (8.14), (8.17) and (8.18), pp. 10–14; file
  `Ch-var-basic.pdf` at artowen.su.domains/mc.
* J. Neyman, *On the two different aspects of the representative method: the method of stratified
  sampling and the method of purposive selection*, J. Roy. Statist. Soc. 97 (1934), 558–625.
-/

public section

open ProbabilityTheory Finset TauCeti

namespace MeasureTheory.Measure

variable {α Ω ι : Type*} [MeasurableSpace α] {mΩ : MeasurableSpace Ω} {Q : Measure α}
  {P : Measure Ω} {s : α → ι} {f : α → ℝ}

/-- The weight `ω_h = Q(s = h)` of the stratum `h` of a stratum map `s`. -/
noncomputable def stratumWeight (Q : Measure α) (s : α → ι) (h : ι) : ℝ :=
  Q.real (s ⁻¹' {h})

theorem stratumWeight_def (Q : Measure α) (s : α → ι) (h : ι) :
    Q.stratumWeight s h = Q.real (s ⁻¹' {h}) := (rfl)

theorem stratumWeight_nonneg (Q : Measure α) (s : α → ι) (h : ι) : 0 ≤ Q.stratumWeight s h :=
  measureReal_nonneg

/-- For a finite measure `Q`, the weight of a stratum times the conditional mean of `f` on it is the
integral of `f` over the stratum. -/
theorem stratumWeight_mul_integral_cond [IsFiniteMeasure Q] (s : α → ι) (f : α → ℝ) (h : ι) :
    Q.stratumWeight s h * ∫ x, f x ∂Q[|s ⁻¹' {h}] = ∫ x in s ⁻¹' {h}, f x ∂Q := by
  rw [← Q.toNNReal_smul_integral_cond_eq_setIntegral _ f (measure_ne_top _ _), NNReal.smul_def,
    smul_eq_mul, stratumWeight_def, measureReal_def, ENNReal.coe_toNNReal_eq_toReal]

variable [Fintype ι]

/-- **The law of total expectation over strata**: the conditional means of an integrable `f`,
weighted by the strata, sum to `∫ f dQ`. -/
theorem sum_stratumWeight_mul_integral_cond [IsFiniteMeasure Q]
    (hs : ∀ h, MeasurableSet (s ⁻¹' {h})) (hf : Integrable f Q) :
    ∑ h, Q.stratumWeight s h * ∫ x, f x ∂Q[|s ⁻¹' {h}] = ∫ x, f x ∂Q := by
  simp_rw [stratumWeight_mul_integral_cond]
  rw [← integral_iUnion_fintype hs (pairwise_disjoint_fiber s) fun _ ↦ hf.integrableOn,
    ← Set.preimage_iUnion, Set.iUnion_of_singleton, Set.preimage_univ, setIntegral_univ]

/-- The weights of the strata of a finite measure sum to its total mass. -/
theorem sum_stratumWeight [IsFiniteMeasure Q] (hs : ∀ h, MeasurableSet (s ⁻¹' {h})) :
    ∑ h, Q.stratumWeight s h = Q.real Set.univ := by
  have h1 := sum_measureReal_preimage_singleton (μ := Q) (f := s) univ fun h _ ↦ hs h
  simpa [stratumWeight_def] using h1

/-- **Decomposition of the variance over strata**: the variance of `f` is the weighted sum of its
variances within the strata plus the variance `∑_h ω_h (μ_h - μ)²` between them (Owen, (8.9)). -/
theorem variance_eq_sum_stratumWeight_mul_add [IsFiniteMeasure Q]
    (hs : ∀ h, MeasurableSet (s ⁻¹' {h})) (hf : MemLp f 2 Q) :
    Var[f; Q] = ∑ h, Q.stratumWeight s h * Var[f; Q[|s ⁻¹' {h}]] +
      ∑ h, Q.stratumWeight s h * (∫ x, f x ∂Q[|s ⁻¹' {h}] - ∫ x, f x ∂Q) ^ 2 := by
  have hsq : Integrable (fun x ↦ (f x - ∫ y, f y ∂Q) ^ 2) Q :=
    (hf.sub (memLp_const _)).integrable_sq
  rw [variance_eq_integral hf.aemeasurable, ← sum_add_distrib,
    ← sum_stratumWeight_mul_integral_cond hs hsq]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rcases eq_or_ne (Q (s ⁻¹' {h})) 0 with h0 | h0
  · simp [stratumWeight_def, measureReal_def, h0]
  have := cond_isProbabilityMeasure h0
  have hfh : MemLp f 2 Q[|s ⁻¹' {h}] := (hf.restrict _).smul_measure (ENNReal.inv_ne_top.2 h0)
  rw [← mul_add, ← integral_sub_sq_eq_variance_add hfh]

/-- The stratified estimate `∑_h ω_h (1/n_h) ∑_{j < n_h} f(X (h, j))` of `∫ f dQ`: the empirical
means of `f` over the `n h` points `X (h, j)` in each stratum `h` of the map `s`, weighted by the
strata. A stratum with `n h = 0` contributes `0`. -/
noncomputable def stratifiedEstimator (Q : Measure α) (s : α → ι) (f : α → ℝ) (n : ι → ℕ)
    (X : ι × ℕ → Ω → α) (ω : Ω) : ℝ :=
  ∑ h, Q.stratumWeight s h * empiricalMean f fun j : Fin (n h) ↦ X (h, j) ω

theorem stratifiedEstimator_def (Q : Measure α) (s : α → ι) (f : α → ℝ) (n : ι → ℕ)
    (X : ι × ℕ → Ω → α) (ω : Ω) :
    Q.stratifiedEstimator s f n X ω =
      ∑ h, Q.stratumWeight s h * empiricalMean f fun j : Fin (n h) ↦ X (h, j) ω := (rfl)

/-- The stratified estimate as a sum over the points. -/
theorem stratifiedEstimator_eq_sum_range (Q : Measure α) (s : α → ι) (f : α → ℝ) (n : ι → ℕ)
    (X : ι × ℕ → Ω → α) (ω : Ω) :
    Q.stratifiedEstimator s f n X ω =
      ∑ h, Q.stratumWeight s h * ((n h : ℝ)⁻¹ * ∑ j ∈ range (n h), f (X (h, j) ω)) := by
  rw [stratifiedEstimator_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [empiricalMean_def, Fin.sum_univ_eq_sum_range (fun j ↦ f (X (h, j) ω)), inv_mul_eq_div]

variable {n : ι → ℕ} {X : ι × ℕ → Ω → α}

omit [Fintype ι] in
/-- The value of `f` at a sampled point inherits the moments of `f` under `Q`. -/
private theorem memLp_comp_stratum {p : ENNReal} (hf : MemLp f p Q)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P)
    {k : ι × ℕ} (hk : k.2 < n k.1) : MemLp (fun ω ↦ f (X k ω)) p P := by
  refine (hX k hk).memLp_comp ?_
  rcases eq_or_ne (Q (s ⁻¹' {k.1})) 0 with h0 | h0
  · simp [cond_eq_zero_of_meas_eq_zero h0]
  · exact (hf.restrict _).smul_measure (ENNReal.inv_ne_top.2 h0)

/-- **Stratified sampling is unbiased**: if every stratum of nonzero weight receives a point, the
estimate has mean `∫ f dQ` (Owen, (8.7)). The points need not be independent. -/
theorem integral_stratifiedEstimator [IsFiniteMeasure Q]
    (hs : ∀ h, MeasurableSet (s ⁻¹' {h})) (hf : Integrable f Q)
    (hn : ∀ h, Q.stratumWeight s h ≠ 0 → n h ≠ 0)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P) :
    ∫ ω, Q.stratifiedEstimator s f n X ω ∂P = ∫ x, f x ∂Q := by
  have hi (h : ι) (j : ℕ) (hj : j ∈ range (n h)) : Integrable (fun ω ↦ f (X (h, j) ω)) P :=
    memLp_one_iff_integrable.1
      (memLp_comp_stratum (memLp_one_iff_integrable.2 hf) hX (mem_range.1 hj))
  simp_rw [stratifiedEstimator_eq_sum_range]
  rw [integral_finsetSum _ fun h _ ↦
    ((integrable_finsetSum _ (hi h)).const_mul _).const_mul _,
    ← sum_stratumWeight_mul_integral_cond hs hf]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rcases eq_or_ne (Q.stratumWeight s h) 0 with h0 | h0
  · simp [h0]
  have hval (j : ℕ) (hj : j ∈ range (n h)) :
      ∫ ω, f (X (h, j) ω) ∂P = ∫ x, f x ∂Q[|s ⁻¹' {h}] :=
    (hX (h, j) (mem_range.1 hj)).integral_comp
      (hf.aestronglyMeasurable.mono_ac cond_absolutelyContinuous)
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ (hi h),
    Finset.sum_congr rfl hval, sum_const, card_range, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (hn h h0))]

/-- **The variance of stratified sampling**: for pairwise independent points and `f ∈ L²(Q)`, the
estimate has variance `∑_h ω_h² σ_h² / n_h` (Owen, (8.8)). Strata without points contribute `0` to
both sides, so nothing is assumed on `n`. -/
theorem variance_stratifiedEstimator (hf : MemLp f 2 Q)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P)
    (hindep : {k : ι × ℕ | k.2 < n k.1}.Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    Var[Q.stratifiedEstimator s f n X; P] =
      ∑ h, Q.stratumWeight s h ^ 2 * Var[f; Q[|s ⁻¹' {h}]] / n h := by
  set c : ι → ℝ := fun h ↦ Q.stratumWeight s h * (n h : ℝ)⁻¹ with hc
  have hsum : Q.stratifiedEstimator s f n X =
      fun ω ↦ ∑ k ∈ univ.sigma fun h ↦ range (n h), c k.1 * f (X (k.1, k.2) ω) := by
    ext ω
    simp only [stratifiedEstimator_eq_sum_range, sum_sigma, hc, ← mul_sum, mul_assoc]
  have hfm (h : ι) : AEMeasurable f Q[|s ⁻¹' {h}] :=
    hf.aemeasurable.mono_ac cond_absolutelyContinuous
  have hfX (k : ι × ℕ) (hk : k.2 < n k.1) : AEMeasurable f (P.map (X k)) :=
    (hX k hk).map_eq ▸ hfm k.1
  rw [hsum, TauCeti.Probability.variance_weighted_coordinate_sum (fun k : (_ : ι) × ℕ ↦ c k.1)
    (fun k hk ↦ memLp_comp_stratum (k := (k.1, k.2)) hf hX (by simpa using hk))
    fun k hk l hl hkl ↦ ?_, sum_sigma]
  · refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hval (j : ℕ) (hj : j ∈ range (n h)) :
        c h ^ 2 * Var[fun ω ↦ f (X (h, j) ω); P] = c h ^ 2 * Var[f; Q[|s ⁻¹' {h}]] := by
      rw [← (hX (h, j) (mem_range.1 hj)).variance_comp (hfm h), Function.comp_def]
    rw [Finset.sum_congr rfl hval, sum_const, card_range, nsmul_eq_mul, hc]
    rcases eq_or_ne (n h) 0 with h0 | h0
    · simp [h0]
    · field_simp
  · have hk' : k.2 < n k.1 := by simpa using hk
    have hl' : l.2 < n l.1 := by simpa using hl
    exact (hindep (x := (k.1, k.2)) hk' (y := (l.1, l.2)) hl' fun h ↦ hkl (Sigma.ext
      (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))).comp₀
      (hX (k.1, k.2) hk').aemeasurable (hX (l.1, l.2) hl').aemeasurable
      (hfX (k.1, k.2) hk') (hfX (l.1, l.2) hl')

/-- For an observable that is constant on each stratum the estimate has variance zero, whether or
not the points are independent. It may still be biased, if a stratum of nonzero weight receives no
point. -/
theorem variance_stratifiedEstimator_of_factorsThrough {g : ι → ℝ}
    (hf : AEMeasurable (fun x ↦ g (s x)) Q)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P) :
    Var[Q.stratifiedEstimator s (fun x ↦ g (s x)) n X; P] = 0 := by
  have hc (h : ι) : ∀ᵐ x ∂Q[|s ⁻¹' {h}], g (s x) = g h := by
    refine Measure.ae_smul_measure ?_ _
    have hm : NullMeasurableSet {x | ¬g (s x) = g h} Q :=
      hf.nullMeasurableSet_preimage (measurableSet_singleton (g h)).compl
    rw [ae_iff, Measure.restrict_apply₀ (hm.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    refine measure_mono_null (fun x hx ↦ hx.1 ?_) measure_empty
    rw [Set.mem_singleton_iff.1 (Set.mem_preimage.1 hx.2)]
  have hXc (k : ι × ℕ) (hk : k.2 < n k.1) : ∀ᵐ ω ∂P, g (s (X k ω)) = g k.1 :=
    ae_of_ae_map (hX k hk).aemeasurable ((hX k hk).map_eq ▸ hc k.1)
  by_cases hn : ∀ h, n h = 0
  · have h0 : Q.stratifiedEstimator s (fun x ↦ g (s x)) n X = 0 := by
      ext ω
      simp [stratifiedEstimator_eq_sum_range, hn]
    rw [h0, variance_zero]
  obtain ⟨h, hh⟩ := not_forall.1 hn
  have hk := hX (h, 0) (Nat.pos_of_ne_zero hh)
  have hconst : Q.stratifiedEstimator s (fun x ↦ g (s x)) n X =ᵐ[P]
      fun _ ↦ ∑ h, Q.stratumWeight s h * ((n h : ℝ)⁻¹ * ∑ _j ∈ Finset.range (n h), g h) := by
    filter_upwards [ae_all_iff.2 fun h ↦ (Finset.range (n h)).eventually_all.2 fun j hj ↦
      hXc (h, j) (Finset.mem_range.1 hj)] with ω hω
    rw [stratifiedEstimator_eq_sum_range]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [Finset.sum_congr rfl (hω h)]
  rw [variance_congr hconst]
  by_cases h0 : Q (s ⁻¹' {h}) = 0 ∨ Q (s ⁻¹' {h}) = ⊤
  · have hP : P = 0 := by
      rw [← Measure.map_eq_zero_iff hk.aemeasurable, hk.map_eq]
      rcases h0 with h0 | h0
      · exact cond_eq_zero_of_meas_eq_zero h0
      · simp [ProbabilityTheory.cond, h0]
    simp [hP]
  · have := cond_isProbabilityMeasure_of_finite (not_or.1 h0).1 (not_or.1 h0).2
    have := hk.isProbabilityMeasure_iff.2 this
    simp [variance_eq_integral aemeasurable_const]

/-! ### Proportional allocation -/

/-- **The variance under proportional allocation** `n_h = N ω_h` is the within-strata variance
`∑_h ω_h σ_h²` divided by `N` (Owen, (8.13)). -/
theorem variance_stratifiedEstimator_of_proportional {N : ℝ}
    (hprop : ∀ h, (n h : ℝ) = N * Q.stratumWeight s h) (hf : MemLp f 2 Q)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P)
    (hindep : {k : ι × ℕ | k.2 < n k.1}.Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    Var[Q.stratifiedEstimator s f n X; P] =
      (∑ h, Q.stratumWeight s h * Var[f; Q[|s ⁻¹' {h}]]) / N := by
  rw [variance_stratifiedEstimator hf hX hindep, sum_div]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [hprop h]
  rcases eq_or_ne (Q.stratumWeight s h) 0 with h0 | h0
  · simp [h0]
  · rw [pow_two, mul_assoc, mul_comm N, mul_div_mul_left _ _ h0]

/-- **The gain of proportional allocation** over `N` independent points of law `Q`, whose mean has
variance `Var_Q(f) / N`, is the variance `∑_h ω_h (μ_h - μ)²` between the strata divided by `N`
(Owen, (8.14)). -/
theorem variance_div_sub_variance_stratifiedEstimator_of_proportional
    [IsFiniteMeasure Q] {N : ℝ} (hs : ∀ h, MeasurableSet (s ⁻¹' {h}))
    (hprop : ∀ h, (n h : ℝ) = N * Q.stratumWeight s h) (hf : MemLp f 2 Q)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P)
    (hindep : {k : ι × ℕ | k.2 < n k.1}.Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    Var[f; Q] / N - Var[Q.stratifiedEstimator s f n X; P] =
      (∑ h, Q.stratumWeight s h * (∫ x, f x ∂Q[|s ⁻¹' {h}] - ∫ x, f x ∂Q) ^ 2) / N := by
  rw [variance_stratifiedEstimator_of_proportional hprop hf hX hindep,
    variance_eq_sum_stratumWeight_mul_add hs hf, ← sub_div, add_sub_cancel_left]

/-- **Proportional allocation never loses against plain sampling**: with `n_h = N ω_h` points in
stratum `h`, the variance is at most the variance `Var_Q(f) / N` of the mean of `N` independent
points of law `Q`. -/
theorem variance_stratifiedEstimator_le_of_proportional
    [IsFiniteMeasure Q] {N : ℝ} (hs : ∀ h, MeasurableSet (s ⁻¹' {h}))
    (hprop : ∀ h, (n h : ℝ) = N * Q.stratumWeight s h) (hf : MemLp f 2 Q)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P)
    (hindep : {k : ι × ℕ | k.2 < n k.1}.Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    Var[Q.stratifiedEstimator s f n X; P] ≤ Var[f; Q] / N := by
  rw [← sub_nonneg,
    variance_div_sub_variance_stratifiedEstimator_of_proportional hs hprop hf hX hindep, sum_div]
  refine sum_nonneg fun h _ ↦ ?_
  rcases (stratumWeight_nonneg Q s h).eq_or_lt with h0 | h0
  · simp [← h0]
  · have hN : 0 ≤ N := nonneg_of_mul_nonneg_left (hprop h ▸ Nat.cast_nonneg _) h0
    positivity

/-! ### Neyman allocation -/

variable (hn : ∀ h, Q.stratumWeight s h * √Var[f; Q[|s ⁻¹' {h}]] ≠ 0 → n h ≠ 0)

include hn in
/-- **Neyman's lower bound**: if every stratum with `ω_h σ_h ≠ 0` receives a point, no allocation of
`∑_h n_h` points gives the stratified estimate a variance below `(∑_h ω_h σ_h)² / ∑_h n_h`
(Owen, (8.18)). -/
theorem sq_sum_le_variance_stratifiedEstimator (hf : MemLp f 2 Q)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P)
    (hindep : {k : ι × ℕ | k.2 < n k.1}.Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    (∑ h, Q.stratumWeight s h * √Var[f; Q[|s ⁻¹' {h}]]) ^ 2 / (∑ h, n h : ℕ) ≤
      Var[Q.stratifiedEstimator s f n X; P] := by
  have hsq (h : ι) : Q.stratumWeight s h ^ 2 * Var[f; Q[|s ⁻¹' {h}]] =
      (Q.stratumWeight s h * √Var[f; Q[|s ⁻¹' {h}]]) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _)]
  simp_rw [variance_stratifiedEstimator hf hX hindep, hsq, Nat.cast_sum]
  exact sq_sum_div_le_sum_sq_div_of_nonneg _ (fun h _ ↦ Nat.cast_nonneg _)
    fun h _ h0 ↦ not_not.1 fun h1 ↦ hn h h1 (Nat.cast_eq_zero.1 h0)

include hn in
/-- **Neyman allocation is optimal, and only it**: if every stratum with `ω_h σ_h ≠ 0` receives a
point, the variance equals the lower bound `(∑_h ω_h σ_h)² / N`, `N = ∑_h n_h`, if and only if
`n_h ∑_k ω_k σ_k = N ω_h σ_h` for every `h` (Owen, (8.17)). -/
theorem variance_stratifiedEstimator_eq_sq_sum_iff (hf : MemLp f 2 Q)
    (hX : ∀ k : ι × ℕ, k.2 < n k.1 → HasLaw (X k) Q[|s ⁻¹' {k.1}] P)
    (hindep : {k : ι × ℕ | k.2 < n k.1}.Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    Var[Q.stratifiedEstimator s f n X; P] =
        (∑ h, Q.stratumWeight s h * √Var[f; Q[|s ⁻¹' {h}]]) ^ 2 / (∑ h, n h : ℕ) ↔
      ∀ h, (n h : ℝ) * ∑ k, Q.stratumWeight s k * √Var[f; Q[|s ⁻¹' {k}]] =
        (∑ k, n k : ℕ) * (Q.stratumWeight s h * √Var[f; Q[|s ⁻¹' {h}]]) := by
  have hsq (h : ι) : Q.stratumWeight s h ^ 2 * Var[f; Q[|s ⁻¹' {h}]] =
      (Q.stratumWeight s h * √Var[f; Q[|s ⁻¹' {h}]]) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _)]
  simp_rw [variance_stratifiedEstimator hf hX hindep, hsq, Nat.cast_sum]
  rw [eq_comm, sq_sum_div_eq_sum_sq_div_iff_of_nonneg _ (fun h _ ↦ Nat.cast_nonneg _)
    fun h _ h0 ↦ not_not.1 fun h1 ↦ hn h h1 (Nat.cast_eq_zero.1 h0)]
  simp only [mem_univ, true_imp_iff]

end MeasureTheory.Measure
