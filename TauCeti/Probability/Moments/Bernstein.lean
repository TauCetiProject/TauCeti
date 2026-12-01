/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.MaximalInequality

/-!
# Bernstein's inequality

Let `X₁, …, Xₙ` be independent real random variables with mean zero, finite second moments and
`Xᵢ ≤ b` almost surely, and put `v = ∑ᵢ E Xᵢ²`. Bernstein's inequality bounds the upper tail of
`S = ∑ᵢ Xᵢ` by `exp (-ε ^ 2 / (2 * (v + b * ε / 3)))` for every `ε ≥ 0`. For moderate `ε` this is
the Gaussian tail with the true variance `v`, rather than the worst-case variance proxy of
Hoeffding's inequality (`ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`);
for large `ε` it decays exponentially at rate `3 / (2 b)`.

## Main results

* `MeasureTheory.MemLp.mgf_le_exp_of_ae_le`: if `E X = 0`, `E X² < ∞` and `X ≤ b` almost
  surely, then `E exp (t X) ≤ exp (E X² * t ^ 2 / (2 * (1 - t * b / 3)))` for `0 ≤ t` with
  `t * b < 3`;
* `ProbabilityTheory.iIndepFun.mgf_sum_le_exp_of_ae_le`: the same bound for an independent sum,
  with `E X²` replaced by `v`;
* `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_of_ae_le`: **Bernstein's inequality** for the
  upper tail;
* `ProbabilityTheory.iIndepFun.measureReal_exists_le_sum_ge_le_exp_of_ae_le`: **Bernstein's
  maximal inequality** for partial sums of an independent sequence;
* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_abs_le`: the two-sided form
  `P(|S| ≥ ε) ≤ 2 * exp (-ε ^ 2 / (2 * (v + b * ε / 3)))` when `|Xᵢ| ≤ b`;
* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_sub_sum_integral_ge_le_of_nonneg_of_le`:
  the two-sided bound about the mean for variables in `[0, b]`, using
  `v ≤ b * ∑ᵢ E Xᵢ`.

## References

* S. Bernstein, *Theory of Probability* (in Russian), Moscow (1927).
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §2.8.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

namespace MeasureTheory.MemLp

/-- **Bernstein's moment-generating-function bound.** If `X` has mean zero, a finite second
moment and `X ≤ b` almost surely, then for `0 ≤ t` with `t * b < 3`,
`E exp (t X) ≤ exp (E X² * t ^ 2 / (2 * (1 - t * b / 3)))`. -/
theorem mgf_le_exp_of_ae_le [IsProbabilityMeasure μ] {X : Ω → ℝ} {b t : ℝ}
    (hX : MemLp X 2 μ) (hmean : μ[X] = 0) (hb : ∀ᵐ ω ∂μ, X ω ≤ b) (ht : 0 ≤ t)
    (htb : t * b < 3) :
    mgf X μ t ≤ exp ((∫ ω, X ω ^ 2 ∂μ) * t ^ 2 / (2 * (1 - t * b / 3))) := by
  have hXi : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  have hb0 : 0 ≤ b := by simpa [hmean] using integral_mono_ae hXi (integrable_const b) hb
  set k : ℝ := t ^ 2 / (2 * (1 - t * b / 3))
  -- Pointwise, `exp (t X) ≤ 1 + t X + k X²` by `Real.exp_le_one_add_add_sq_div_of_le`.
  have hpt : ∀ᵐ ω ∂μ, exp (t * X ω) ≤ 1 + t * X ω + k * X ω ^ 2 := by
    filter_upwards [hb] with ω hω
    have := exp_le_one_add_add_sq_div_of_le (mul_le_mul_of_nonneg_left hω ht)
      (mul_nonneg ht hb0) htb
    convert this using 2
    ring
  have hint₁ : Integrable (fun ω ↦ 1 + t * X ω) μ := (integrable_const 1).add (hXi.const_mul t)
  have hint : Integrable (fun ω ↦ 1 + t * X ω + k * X ω ^ 2) μ := hint₁.add (hX2.const_mul k)
  calc mgf X μ t ≤ ∫ ω, (1 + t * X ω + k * X ω ^ 2) ∂μ :=
        integral_mono_ae (integrable_exp_mul_of_le t b ht hXi.aemeasurable hb) hint hpt
    _ = 1 + k * ∫ ω, X ω ^ 2 ∂μ := by
        rw [integral_add hint₁ (hX2.const_mul k),
          integral_add (integrable_const 1) (hXi.const_mul t), integral_const_mul,
          integral_const_mul, hmean]
        simp
    _ ≤ exp (k * ∫ ω, X ω ^ 2 ∂μ) := by linarith [add_one_le_exp (k * ∫ ω, X ω ^ 2 ∂μ)]
    _ = exp ((∫ ω, X ω ^ 2 ∂μ) * t ^ 2 / (2 * (1 - t * b / 3))) := by
        congr 1
        simp only [k]
        ring

end MeasureTheory.MemLp

namespace ProbabilityTheory.iIndepFun

/-- **Bernstein's moment-generating-function bound for independent sums.** If the `Xᵢ`, `i ∈ s`,
are independent with mean zero, finite second moments and `Xᵢ ≤ b` almost surely, then for
`0 ≤ t` with `t * b < 3` the moment-generating function of `∑ i ∈ s, Xᵢ` at `t` is at most
`exp (v * t ^ 2 / (2 * (1 - t * b / 3)))`, where `v = ∑ i ∈ s, E Xᵢ²`. -/
theorem mgf_sum_le_exp_of_ae_le {ι : Type*} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {b t : ℝ} (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b) (ht : 0 ≤ t) (htb : t * b < 3) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤
      exp ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) * t ^ 2 / (2 * (1 - t * b / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hprod : mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t = ∏ i ∈ s, mgf (X i) μ t :=
    h_indep.mgf_sum_of_aemeasurable fun i hi ↦ (hX i hi).aestronglyMeasurable.aemeasurable
  rw [hprod, Finset.sum_mul, Finset.sum_div, exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ mgf_nonneg)
    (fun i hi ↦ (hX i hi).mgf_le_exp_of_ae_le (hmean i hi) (hb i hi) ht htb)

/-- **Bernstein's inequality.** Let the `Xᵢ`, `i ∈ s`, be independent with mean zero, finite
second moments and `Xᵢ ≤ b` almost surely, and let `v = ∑ i ∈ s, E Xᵢ²`. Then for `0 ≤ ε`,
`P(ε ≤ ∑ i ∈ s, Xᵢ) ≤ exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`. -/
theorem measureReal_sum_ge_le_of_ae_le {ι : Type*} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {b ε : ℝ} (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤
      exp (-ε ^ 2 / (2 * ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) + b * ε / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set v := ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  rcases hε.eq_or_lt with rfl | hε
  · simp
  rcases hv0.eq_or_lt with hv | hv
  · -- Zero variance: the sum vanishes almost surely, so the event is null.
    have hzero := TauCeti.ae_sum_eq_zero_of_sum_integral_sq_eq_zero hX hv.symm
    have hnull : μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hzero)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith
    rw [hnull]
    positivity
  -- Positive variance: some `Xᵢ` is present, so `0 ≤ b`; optimise the Chernoff bound.
  obtain ⟨j, hj⟩ : s.Nonempty := Finset.nonempty_of_sum_ne_zero hv.ne'
  have hb0 : 0 ≤ b := by
    simpa [hmean j hj] using
      integral_mono_ae ((hX j hj).integrable one_le_two) (integrable_const b) (hb j hj)
  have hD : 0 < v + b * ε / 3 := by positivity
  set t := ε / (v + b * ε / 3)
  have ht : 0 ≤ t := by positivity
  have htb : t * b < 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
    nlinarith
  have hS_le : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω ≤ s.card * b := by
    filter_upwards [(Filter.eventually_all_finset s).2 hb] with ω hω
    simpa using Finset.sum_le_card_nsmul s (fun i ↦ X i ω) b hω
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) μ :=
    Finset.aemeasurable_fun_sum s fun i hi ↦ (hX i hi).aestronglyMeasurable.aemeasurable
  calc μ.real {ω | ε ≤ ∑ i ∈ s, X i ω}
      ≤ exp (-t * ε) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t :=
        measure_ge_le_exp_mul_mgf ε ht (integrable_exp_mul_of_le t _ ht hS_meas hS_le)
    _ ≤ exp (-t * ε) * exp (v * t ^ 2 / (2 * (1 - t * b / 3))) := by
        gcongr
        exact h_indep.mgf_sum_le_exp_of_ae_le hX hmean hb ht htb
    _ = exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
        rw [← exp_add]
        congr 1
        have h3 : (1 - t * b / 3) = v / (v + b * ε / 3) := by
          simp only [t]
          field_simp
          ring
        rw [h3]
        simp only [t]
        field_simp
        ring

/-- **Bernstein's maximal inequality.** Let `X` be an independent sequence of real random
variables such that for every `i < N`, `X i` has mean zero, finite second moment, and `X i ≤ b`
almost surely, and let `v = ∑ i < N, E[X i ^ 2]`. Then for `0 ≤ t`,
`P(∃ k ≤ N, t ≤ ∑ i < k, X i) ≤ exp (-t ^ 2 / (2 * (v + b * t / 3)))`. -/
theorem measureReal_exists_le_sum_ge_le_exp_of_ae_le {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X μ) {N : ℕ} {b t : ℝ}
    (hX : ∀ i < N, MemLp (X i) 2 μ) (hmean : ∀ i < N, μ[X i] = 0)
    (hb : ∀ i < N, ∀ᵐ ω ∂μ, X i ω ≤ b) (ht : 0 ≤ t) :
    μ.real {ω | ∃ k ≤ N, t ≤ ∑ i ∈ Finset.range k, X i ω} ≤
      exp (-t ^ 2 / (2 * ((∑ i ∈ Finset.range N, ∫ ω, X i ω ^ 2 ∂μ) + b * t / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set v := ∑ i ∈ Finset.range N, ∫ ω, X i ω ^ 2 ∂μ
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [measureReal_le_one]
  rcases hv0.eq_or_lt with hv | hv_pos
  · -- Zero variance: every `X i` (`i < N`) vanishes almost surely, so every prefix sum does too.
    have hsq0 : ∀ i ∈ Finset.range N, ∫ ω, X i ω ^ 2 ∂μ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        integral_nonneg fun ω ↦ sq_nonneg _).1 hv.symm
    have hXi0 : ∀ i < N, ∀ᵐ ω ∂μ, X i ω = 0 := fun i hi ↦ by
      have h := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg (X i ω))
        (hX i hi).integrable_sq).1 (hsq0 i (Finset.mem_range.mpr hi))
      filter_upwards [h] with ω hω
      simpa using hω
    have hall : ∀ᵐ ω ∂μ, ∀ i < N, X i ω = 0 := by
      have h := (Filter.eventually_all_finset (Finset.range N)).2
        fun i hi ↦ hXi0 i (Finset.mem_range.mp hi)
      filter_upwards [h] with ω hω i hi
      exact hω i (Finset.mem_range.mpr hi)
    have hnull : μ.real {ω | ∃ k ≤ N, t ≤ ∑ i ∈ Finset.range k, X i ω} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hall)
      simp only [Set.mem_ofPred_eq, not_forall]
      obtain ⟨k, hkN, hk⟩ := hω
      by_contra! h0
      have hsum0 : ∑ i ∈ Finset.range k, X i ω = 0 :=
        Finset.sum_eq_zero fun i hi ↦ h0 i ((Finset.mem_range.mp hi).trans_le hkN)
      linarith
    rw [hnull]
    positivity
  -- Positive variance: `N ≥ 1`, so `0 ≤ b`; optimize `a = t / (v + b * t / 3)`.
  have hN0 : 0 < N := by
    by_contra h
    have hN : N = 0 := Nat.eq_zero_of_not_pos h
    subst hN
    simp [v] at hv_pos
  have hb0 : 0 ≤ b := by
    simpa [hmean 0 hN0] using
      integral_mono_ae ((hX 0 hN0).integrable one_le_two) (integrable_const b) (hb 0 hN0)
  have hD : 0 < v + b * t / 3 := by positivity
  set a := t / (v + b * t / 3)
  have ha : 0 ≤ a := by positivity
  have hab : a * b < 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
    nlinarith
  have hexp : ∀ i < N, Integrable (fun ω ↦ exp (a * X i ω)) μ := fun i hi ↦
    integrable_exp_mul_of_le a b ha (hX i hi).aestronglyMeasurable.aemeasurable (hb i hi)
  have hmgf1 : ∀ i < N, 1 ≤ mgf (X i) μ a := fun i hi ↦ by
    have hJ := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (.of_forall fun _ ↦ Set.mem_univ _) (((hX i hi).integrable one_le_two).const_mul a)
      (hexp i hi)
    simpa only [mgf, integral_const_mul, hmean i hi, mul_zero, exp_zero] using hJ
  have hmax := h_indep.measureReal_exists_le_sum_ge_le_exp_mul_mgf (t := t) hmgf1 ha
  have hbern := h_indep.mgf_sum_le_exp_of_ae_le (s := Finset.range N) (b := b) (t := a)
    (fun i hi ↦ hX i (Finset.mem_range.mp hi)) (fun i hi ↦ hmean i (Finset.mem_range.mp hi))
    (fun i hi ↦ hb i (Finset.mem_range.mp hi)) ha hab
  calc μ.real {ω | ∃ k ≤ N, t ≤ ∑ i ∈ Finset.range k, X i ω}
      ≤ exp (-a * t) * mgf (fun ω ↦ ∑ i ∈ Finset.range N, X i ω) μ a := hmax
    _ ≤ exp (-a * t) * exp (v * a ^ 2 / (2 * (1 - a * b / 3))) := by gcongr
    _ = exp (-t ^ 2 / (2 * (v + b * t / 3))) := by
        rw [← exp_add]
        congr 1
        have h3 : 1 - a * b / 3 = v / (v + b * t / 3) := by
          simp only [a]
          field_simp
          ring
        rw [h3]
        simp only [a]
        field_simp
        ring

/-- **Bernstein's inequality, two-sided form.** Let the `Xᵢ`, `i ∈ s`, be independent and
almost-everywhere measurable with mean zero and `|Xᵢ| ≤ b` almost surely, and let
`v = ∑ i ∈ s, E Xᵢ²`. Then for `0 ≤ ε`,
`P(ε ≤ |∑ i ∈ s, Xᵢ|) ≤ 2 * exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`. -/
theorem measureReal_abs_sum_ge_le_of_abs_le {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {b ε : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0) (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|} ≤
      2 * exp (-ε ^ 2 / (2 * ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) + b * ε / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hL2 : ∀ i ∈ s, MemLp (X i) 2 μ := fun i hi ↦
    MemLp.of_bound (hX i hi).aestronglyMeasurable b (by simpa using hb i hi)
  have hup : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b := fun i hi ↦ by
    filter_upwards [hb i hi] with ω hω using (le_abs_self _).trans hω
  -- The lower tail is the upper tail of the negated family.
  have hneg_indep : iIndepFun (fun i ω ↦ -X i ω) μ :=
    h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hlow := hneg_indep.measureReal_sum_ge_le_of_ae_le (s := s) (b := b)
    (fun i hi ↦ (hL2 i hi).neg) (fun i hi ↦ by simpa [integral_neg] using hmean i hi)
    (fun i hi ↦ by filter_upwards [hb i hi] with ω hω using (neg_le_abs _).trans hω) hε
  have hupper := h_indep.measureReal_sum_ge_le_of_ae_le hL2 hmean hup hε
  simp only [neg_sq, Finset.sum_neg_distrib] at hlow
  calc μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|}
      ≤ μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} + μ.real {ω | ε ≤ -∑ i ∈ s, X i ω} :=
        TauCeti.measureReal_le_abs_le_add
    _ ≤ _ := (add_le_add hupper hlow).trans (le_of_eq (by ring))

/-- The two-sided Bernstein bound for an independent sum of variables in `[0, b]`, centered by
its mean. The sum of variances is bounded by `b` times the sum of the means. -/
theorem measureReal_abs_sum_sub_sum_integral_ge_le_of_nonneg_of_le {ι : Type*} {X : ι → Ω → ℝ}
    (hind : iIndepFun X μ) {s : Finset ι} {b : ℝ≥0} {t : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h0 : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ X i ω) (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ|} ≤
      2 * exp (-t ^ 2 / (2 * (b * (∑ i ∈ s, ∫ ω, X i ω ∂μ) + b * t / 3))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hLp (i) (hi : i ∈ s) : MemLp (X i) 2 μ :=
    MemLp.of_bound (hX i hi).aestronglyMeasurable b (by
      filter_upwards [h0 i hi, hb i hi] with ω h₁ h₂
      simpa [Real.norm_eq_abs, abs_of_nonneg h₁] using h₂)
  let m (i : ι) := ∫ ω, X i ω ∂μ
  have hm0 i (hi : i ∈ s) : 0 ≤ m i := integral_nonneg_of_ae (h0 i hi)
  have hmb i (hi : i ∈ s) : m i ≤ b := by
    simpa using
      integral_mono_ae ((hLp i hi).integrable one_le_two) (integrable_const (b : ℝ)) (hb i hi)
  have hvar i (hi : i ∈ s) : ∫ ω, (X i ω - m i) ^ 2 ∂μ ≤ b * m i := by
    have hIcc : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 (b : ℝ) := (h0 i hi).and (hb i hi)
    have h := variance_le_sub_mul_sub hIcc (hX i hi)
    rw [variance_eq_integral (hX i hi), sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (hm0 i hi)) (hm0 i hi))
  have hcent : iIndepFun (fun i ω ↦ X i ω - m i) μ :=
    hind.comp (fun i z ↦ z - m i) (fun _ ↦ by fun_prop)
  have h := hcent.measureReal_abs_sum_ge_le_of_abs_le (s := s) (b := b)
    (fun i hi ↦ (hX i hi).sub_const _) (fun i hi ↦ by
      rw [integral_sub ((hLp i hi).integrable one_le_two) (integrable_const _)]
      simp [m]) (fun i hi ↦ by
      filter_upwards [h0 i hi, hb i hi] with ω h₀ h₂
      exact abs_le.2 ⟨by linarith [hmb i hi], by linarith [hm0 i hi]⟩) ht
  simp only [Finset.sum_sub_distrib] at h
  by_cases hpos : 0 < (b : ℝ) * t
  · refine h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num))
    have hsum := Finset.sum_le_sum hvar
    rw [← Finset.mul_sum] at hsum
    have hv : 0 ≤ ∑ i ∈ s, ∫ ω, (X i ω - m i) ^ 2 ∂μ :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (by nlinarith) (by gcongr)
  · have hz : (b : ℝ) * t = 0 := le_antisymm (not_lt.mp hpos) (mul_nonneg b.coe_nonneg ht)
    rcases mul_eq_zero.mp hz with hbz | htz
    · simp only [hbz, zero_mul, zero_div, add_zero, mul_zero, div_zero, exp_zero, mul_one]
      exact measureReal_le_one.trans one_le_two
    · simp only [htz, zero_pow two_ne_zero, neg_zero, zero_div, exp_zero, mul_one]
      exact measureReal_le_one.trans one_le_two

end ProbabilityTheory.iIndepFun
