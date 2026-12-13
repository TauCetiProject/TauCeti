/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.TwoSeries
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
import TauCeti.Probability.CentralLimitTheorem.Lindeberg
import TauCeti.Probability.Independence.BorelCantelli

/-!
# Kolmogorov's three-series theorem

For independent real random variables, almost sure convergence can be tested using only the
probabilities of large terms and the first two moments of the remaining terms. The series of
means is tested in the given order, so conditionally convergent deterministic series are included.

The key to necessity is the bounded-summand central limit theorem
`ProbabilityTheory.HasLaw.tendstoInDistribution_sum_sub_div_sqrt_of_abs_sub_le`. If the variance
sum diverged, the centred sums divided by their standard deviations would approach the standard
Gaussian in law. But the uncentred sums with the same scaling tend to zero almost surely.
The resulting Gaussian limit for a sequence of constants is impossible.

## Main results

* `ae_exists_tendsto_partialSum_iff_of_abs_le` gives the two-series criterion for uniformly
  bounded summands.
* `ThreeSeries.truncate c` keeps observations in the closed interval `[-c, c]` and discards
  the rest.
* `ae_exists_tendsto_partialSum_iff_threeSeries` characterizes almost sure convergence by
  `ThreeSeries X c μ` for any positive `c`. In particular, the criterion is independent of the
  positive truncation level.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Theorem 2.5.8 and Example 3.4.12.
* N. Moshayedi, *Lectures on Probability Theory*, arXiv:2010.16280, Theorem 8.14.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- If the centred summands are uniformly bounded almost surely, almost sure convergence
of a series of independent random variables forces the variances to be summable. -/
theorem summable_variance_of_ae_exists_tendsto_partialSum (X : ℕ → Ω → ℝ)
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    {C : ℝ} (hC : ∀ i, ∀ᵐ ω ∂μ, |X i ω - μ[X i]| ≤ C)
    (h : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l)) :
    Summable fun i ↦ variance (X i) μ := by
  have := hind.isProbabilityMeasure
  by_contra hdiv
  have hv := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i ↦ variance_nonneg (X i) μ)).mp hdiv
  let σ (n : ℕ) := Real.sqrt (∑ i ∈ range n, variance (X i) μ)
  have hσ : Tendsto σ atTop atTop := Real.tendsto_sqrt_atTop.comp hv
  let Z (n : ℕ) (ω : Ω) := (∑ i ∈ range n, (X i ω - μ[X i])) / σ n
  have hG : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  have hZ : TendstoInDistribution Z atTop id (fun _ ↦ μ) (gaussianReal 0 1) := by
    have hclt := hG.tendstoInDistribution_sum_sub_div_sqrt_of_abs_sub_le
      (P := fun _ ↦ μ) (X := fun n (i : Fin n) ↦ X i)
      (fun _ ↦ hind.precomp Fin.val_injective) (fun _ i ↦ hX i) (fun _ i ↦ hC i)
      (by simpa only [← Fin.sum_univ_eq_sum_range] using hv)
    simpa only [Z, σ, ← Fin.sum_univ_eq_sum_range] using hclt
  -- Subtract the uncentred sum divided by σ n. Only a deterministic shift remains.
  let d (n : ℕ) (_ : Ω) := -(∑ i ∈ range n, μ[X i]) / σ n
  have hd : TendstoInMeasure μ (d - Z) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (aemeasurable_const.sub (hZ.forall_aemeasurable n)).aestronglyMeasurable) ?_
    filter_upwards [h] with ω ⟨l, hl⟩
    refine (hl.neg.div_atTop hσ).congr fun n ↦ ?_
    simp only [Pi.sub_apply, Z, d, partialSum_apply, sum_sub_distrib, ← sub_div]
    ring
  have hlim := tendstoInDistribution_of_tendstoInMeasure_sub d id hZ hd
    (fun _ ↦ aemeasurable_const)
  -- At frequency one, the norms for point masses are 1 but the Gaussian gives exp (-1/2).
  have heq : ‖charFun (gaussianReal 0 1) 1‖ = 1 := by
    have ht := (hlim.tendsto_charFun 1).norm
    rw [Measure.map_id] at ht
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n ↦ by
      simp only [d, Measure.map_const, measure_univ, one_smul, charFun_dirac,
        Complex.norm_exp_ofReal_mul_I])
  norm_num [charFun_gaussianReal, Complex.norm_exp, Real.exp_eq_one_iff] at heq

/-- **Two-series criterion for bounded summands.** A series of uniformly bounded independent
real random variables converges almost surely exactly when the means have convergent partial
sums and the variances are summable. -/
theorem ae_exists_tendsto_partialSum_iff_of_abs_le (X : ℕ → Ω → ℝ)
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    {C : ℝ} (hC : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ C) :
    (∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l)) ↔
      (∃ m, Tendsto (fun n ↦ ∑ i ∈ range n, μ[X i]) atTop (𝓝 m)) ∧
        Summable fun i ↦ variance (X i) μ := by
  have := hind.isProbabilityMeasure
  have hb (i : ℕ) : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ C := by simpa only [Real.norm_eq_abs] using hC i
  have hL2 (i : ℕ) : MemLp (X i) 2 μ :=
    MemLp.of_bound (hX i).aestronglyMeasurable C (hb i)
  refine ⟨fun h ↦ ?_, fun ⟨hm, hv⟩ ↦
    ae_exists_tendsto_partialSum_of_summable_variance X hind hL2 hm hv⟩
  have hcent (i : ℕ) : ∀ᵐ ω ∂μ, |X i ω - μ[X i]| ≤ C + C := by
    have hm : |μ[X i]| ≤ C := by
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (hb i)
    exact (hC i).mono fun ω hω ↦ (abs_sub _ _).trans (add_le_add hω hm)
  have hv := summable_variance_of_ae_exists_tendsto_partialSum X hind hX hcent h
  -- A single path where both series converge determines the limit of the means.
  obtain ⟨ω, ⟨l, hl⟩, m, hm⟩ := (h.and
    (ae_exists_tendsto_partialSum_sub_integral_of_summable_variance X hind hL2 hv)).exists
  refine ⟨⟨l - m, (hl.sub hm).congr fun n ↦ ?_⟩, hv⟩
  simp only [partialSum_apply, sum_sub_distrib, sub_sub_cancel]

namespace ThreeSeries

/-- Keep `x` when `|x| ≤ c` and return zero otherwise. For `c ≥ 0` this retains both endpoints
of `[-c, c]`. Mathlib’s `ProbabilityTheory.truncation` uses the half-open interval `(-c, c]`. -/
noncomputable def truncate (c : ℝ) : ℝ → ℝ :=
  {x : ℝ | |x| ≤ c}.indicator id

/-- The value of the closed-interval truncation. -/
theorem truncate_apply (c x : ℝ) : truncate c x = if |x| ≤ c then x else 0 := by
  simp only [truncate, Set.indicator_apply, Set.mem_ofPred_eq, id_eq]

/-- Values on or inside the boundary survive truncation. -/
@[simp] theorem truncate_of_abs_le {c x : ℝ} (h : |x| ≤ c) : truncate c x = x := by
  rw [truncate_apply, ite_eq_left h]

/-- Values strictly outside the boundary are discarded. -/
@[simp] theorem truncate_of_lt_abs {c x : ℝ} (h : c < |x|) : truncate c x = 0 := by
  rw [truncate_apply, ite_eq_right h.not_ge]

/-- Every truncation fixes zero. -/
@[simp] theorem truncate_zero (c : ℝ) : truncate c 0 = 0 := by
  simp [truncate_apply]

/-- At level zero the truncation vanishes identically. -/
@[simp] theorem truncate_zero_level : truncate 0 = 0 := by
  ext x
  simp [truncate_apply]

/-- Truncation is a measurable function of the observation. -/
@[fun_prop] theorem measurable_truncate (c : ℝ) : Measurable (truncate c) := by
  simpa only [truncate, Real.norm_eq_abs, id_eq] using
    (measurable_id : Measurable (id : ℝ → ℝ)).indicator_setOf_norm_le c

/-- Truncation at a nonnegative level bounds the absolute value by that level. -/
theorem abs_truncate_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : |truncate c x| ≤ c := by
  simpa only [truncate, Real.norm_eq_abs, id_eq] using
    norm_indicator_setOf_norm_le_le (id : ℝ → ℝ) hc x

end ThreeSeries

open ThreeSeries

/-- Kolmogorov's three conditions at level `c`. The means of the truncated variables are
summed in order, whereas both the probabilities and the variances are nonnegative. -/
def ThreeSeries (X : ℕ → Ω → ℝ) (c : ℝ) (μ : Measure Ω) : Prop :=
  (Summable fun i ↦ μ.real {ω | c < |X i ω|}) ∧
    (∃ m, Tendsto (fun n ↦ ∑ i ∈ range n, ∫ ω, truncate c (X i ω) ∂μ) atTop (𝓝 m)) ∧
      Summable fun i ↦ variance (fun ω ↦ truncate c (X i ω)) μ

/-- The three numerical tests for convergence at level `c`. -/
theorem threeSeries_iff {X : ℕ → Ω → ℝ} {c : ℝ} :
    ThreeSeries X c μ ↔
      (Summable fun i ↦ μ.real {ω | c < |X i ω|}) ∧
        (∃ m, Tendsto (fun n ↦ ∑ i ∈ range n, ∫ ω, truncate c (X i ω) ∂μ) atTop (𝓝 m)) ∧
          Summable fun i ↦ variance (fun ω ↦ truncate c (X i ω)) μ := Iff.rfl

/-- **Kolmogorov's three-series theorem.** A series of independent real random variables
converges almost surely if and only if the three conditions hold at the given positive level.
No moments of the original summands are required. -/
theorem ae_exists_tendsto_partialSum_iff_threeSeries (X : ℕ → Ω → ℝ)
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ) {c : ℝ} (hc : 0 < c) :
    (∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l)) ↔
      ThreeSeries X c μ := by
  let Y (i : ℕ) (ω : Ω) := truncate c (X i ω)
  have hYi : iIndepFun Y μ := hind.comp (fun _ ↦ truncate c) fun _ ↦ measurable_truncate c
  have hYm (i : ℕ) : AEMeasurable (Y i) μ := (measurable_truncate c).comp_aemeasurable (hX i)
  have hYb (i : ℕ) : ∀ᵐ ω ∂μ, |Y i ω| ≤ c := ae_of_all _ fun _ ↦ abs_truncate_le hc.le _
  have hbc : (Summable fun i ↦ μ.real {ω | c < |X i ω|}) ↔
      ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, |X i ω| ≤ c := by
    simpa only [Set.preimage_ofPred_eq, Set.mem_ofPred_eq, not_lt] using
      hind.summable_measureReal_preimage_iff hX (s := fun _ ↦ {x : ℝ | c < |x|})
        (fun _ ↦ measurableSet_lt measurable_const continuous_abs.measurable)
  rw [threeSeries_iff, hbc, ← ae_exists_tendsto_partialSum_iff_of_abs_le Y hYi hYm hYb]
  have hcongr (ω : Ω) (h : ∀ᶠ i in atTop, |X i ω| ≤ c) :=
    exists_tendsto_partialSum_congr (X := X) (Y := Y) (ω := ω)
      (h.mono fun _ hi ↦ (truncate_of_abs_le hi).symm)
  constructor
  · intro h
    have hsmall : ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, |X i ω| ≤ c := by
      filter_upwards [h] with ω ⟨l, hl⟩
      have hzero : Tendsto (fun i ↦ X i ω) atTop (𝓝 0) := by
        simpa only [Function.comp_def, partialSum_succ, add_sub_cancel_left, sub_self] using
          ((hl.comp (tendsto_add_atTop_nat 1)).sub hl)
      exact hzero.abs.eventually_le_const (by simpa using hc)
    exact ⟨hsmall, (hsmall.and h).mono fun ω hω ↦ (hcongr ω hω.1).mp hω.2⟩
  · rintro ⟨hsmall, h⟩
    exact (hsmall.and h).mono fun ω hω ↦ (hcongr ω hω.1).mpr hω.2

end TauCeti.Probability
