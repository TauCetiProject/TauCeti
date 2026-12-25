/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Moments.Variance.Bounded
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Bernstein's inequality

Let `X₁, …, Xₙ` be independent real random variables with mean zero, finite second moments and
`Xᵢ ≤ b` almost surely, and put `v = ∑ᵢ E Xᵢ²`. Bernstein's inequality bounds the upper tail of
`S = ∑ᵢ Xᵢ` by `exp (-ε ^ 2 / (2 * (v + b * ε / 3)))` for every `ε ≥ 0`. For moderate `ε` this is
the Gaussian tail with the true variance `v`, rather than the worst-case variance proxy of
Hoeffding's inequality (`ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`);
for large `ε` it decays exponentially at rate `3 / (2 b)`.

## Main results

* `TauCeti.le_exp_neg_sq_div_of_forall_le_exp_mul_exp`: optimising the Chernoff bound with
  Bernstein's moment-generating-function bound over the parameter `t`;
* `MeasureTheory.MemLp.mgf_le_exp_of_ae_exp_le_quadratic`: if `exp (t X) ≤ 1 + t X + k X²`
  almost surely, then `E exp (t X) ≤ exp (t E X + k E X²)`;
* `MeasureTheory.MemLp.mgf_le_exp_of_ae_le`: if `E X = 0`, `E X² < ∞` and `X ≤ b` almost
  surely, then `E exp (t X) ≤ exp (E X² * t ^ 2 / (2 * (1 - t * b / 3)))` for `0 ≤ t` with
  `t * b < 3`;
* `ProbabilityTheory.iIndepFun.mgf_sum_le_exp_of_ae_le`: the same bound for an independent sum,
  with `E X²` replaced by `v`;
* `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_of_ae_le`: **Bernstein's inequality** for the
  upper tail;
* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_abs_le`: the two-sided form
  `P(|S| ≥ ε) ≤ 2 * exp (-ε ^ 2 / (2 * (v + b * ε / 3)))` when `|Xᵢ| ≤ b`;
* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_sub_sum_integral_ge_le_of_nonneg_of_le`:
  the two-sided bound about the mean for variables in `[0, b]`, using
  `v ≤ b * ∑ᵢ E Xᵢ`;
* `ProbabilityTheory.iIndepFun.measureReal_sum_le_sub_le_of_nonneg`: the lower tail
  `P(S ≤ E S - ε) ≤ exp (-ε ^ 2 / (2 * v))` for nonnegative `Xᵢ`, without an upper bound on them
  and without centering, where `v ≥ ∑ᵢ E Xᵢ²`.

## References

* S. Bernstein, *Theory of Probability* (in Russian), Moscow (1927).
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §2.8.
* A. Maurer, *A bound on the deviation probability for sums of non-negative random variables*,
  J. Inequal. Pure Appl. Math. 4 (2003), Article 15, for the lower tail of nonnegative variables.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The optimised exponent of Bernstein's inequality.** Let `0 ≤ v` and `0 ≤ ε`. If `p` is at
most the Chernoff bound `exp (-t * ε) * exp (v * t ^ 2 / (2 * (1 - t * b / 3)))` for every `0 ≤ t`
with `t * b < 3`, then `p ≤ exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`, the value of that bound at
`t = ε / (v + b * ε / 3)` when `0 < v`, and at `t = 3 / (2 * b)` when `v = 0 < b * ε`. When
`v + b * ε / 3 ≤ 0` the right side is at least `1`. -/
theorem TauCeti.le_exp_neg_sq_div_of_forall_le_exp_mul_exp {p v b ε : ℝ} (hv : 0 ≤ v)
    (hε : 0 ≤ ε)
    (h : ∀ t, 0 ≤ t → t * b < 3 → p ≤ exp (-t * ε) * exp (v * t ^ 2 / (2 * (1 - t * b / 3)))) :
    p ≤ exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  rcases le_or_gt (v + b * ε / 3) 0 with hD | hD
  · -- The right side is at least `1`, while `t = 0` gives `p ≤ 1`.
    have h0 : p ≤ 1 := by simpa using h 0 le_rfl (by norm_num)
    refine h0.trans (one_le_exp ?_)
    exact div_nonneg_of_nonpos (neg_nonpos.2 (sq_nonneg ε)) (by linarith)
  rcases hv.eq_or_lt with rfl | hv
  · -- Zero variance: `0 < b * ε`, and `t = 3 / (2 * b)` gives `exp (-3 * ε / (2 * b))`.
    have hbε : 0 < b * ε := by linarith
    have hb : 0 < b := pos_of_mul_pos_left hbε hε
    have hε0 : ε ≠ 0 := right_ne_zero_of_mul hbε.ne'
    have htb : 3 / (2 * b) * b = 3 / 2 := by field_simp
    refine (h (3 / (2 * b)) (by positivity) (by rw [htb]; norm_num)).trans_eq ?_
    rw [zero_mul, zero_div, exp_zero, mul_one]
    congr 1
    field_simp
    ring
  set D := v + b * ε / 3 with hDdef
  set t := ε / D
  have htb : t * b < 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
    nlinarith
  refine (h t (by positivity) htb).trans_eq ?_
  rw [← exp_add]
  congr 1
  -- At this `t`, `1 - t * b / 3 = v / D`.
  have h3 : 1 - t * b / 3 = v / D := by
    have htD : t * D = ε := div_mul_cancel₀ ε hD.ne'
    rw [eq_div_iff hD.ne']
    linear_combination hDdef - b / 3 * htD
  have hD0 := hD.ne'
  have hv0 := hv.ne'
  rw [h3]
  simp only [t]
  field_simp
  ring

namespace MeasureTheory.MemLp

/-- **Integrating a quadratic majorant of the exponential.** If `X` is square integrable and
`exp (t X) ≤ 1 + t X + k X²` almost surely, then
`E exp (t X) ≤ exp (t E X + k E X²)`. This is the integration step of Bernstein-type
moment-generating-function bounds, which differ only in the pointwise majorant. -/
theorem mgf_le_exp_of_ae_exp_le_quadratic [IsProbabilityMeasure μ] {X : Ω → ℝ} {t k : ℝ}
    (hX : MemLp X 2 μ) (h : ∀ᵐ ω ∂μ, exp (t * X ω) ≤ 1 + t * X ω + k * X ω ^ 2) :
    mgf X μ t ≤ exp (t * μ[X] + k * ∫ ω, X ω ^ 2 ∂μ) := by
  have hXi : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  have hint₁ : Integrable (fun ω ↦ 1 + t * X ω) μ := (integrable_const 1).add (hXi.const_mul t)
  have hint : Integrable (fun ω ↦ 1 + t * X ω + k * X ω ^ 2) μ := hint₁.add (hX2.const_mul k)
  -- The majorant also makes `exp (t X)` integrable.
  have hexp : Integrable (fun ω ↦ exp (t * X ω)) μ :=
    hint.mono' (by fun_prop) (h.mono fun ω hω ↦ by rwa [norm_of_nonneg (exp_pos _).le])
  calc mgf X μ t ≤ ∫ ω, (1 + t * X ω + k * X ω ^ 2) ∂μ := integral_mono_ae hexp hint h
    _ = 1 + (t * μ[X] + k * ∫ ω, X ω ^ 2 ∂μ) := by
        rw [integral_add hint₁ (hX2.const_mul k),
          integral_add (integrable_const 1) (hXi.const_mul t), integral_const_mul,
          integral_const_mul]
        simp [add_assoc]
    _ ≤ exp (t * μ[X] + k * ∫ ω, X ω ^ 2 ∂μ) := by
        linarith [add_one_le_exp (t * μ[X] + k * ∫ ω, X ω ^ 2 ∂μ)]

/-- **Bernstein's moment-generating-function bound.** If `X` has mean zero, a finite second
moment and `X ≤ b` almost surely, then for `0 ≤ t` with `t * b < 3`,
`E exp (t X) ≤ exp (E X² * t ^ 2 / (2 * (1 - t * b / 3)))`. -/
theorem mgf_le_exp_of_ae_le [IsProbabilityMeasure μ] {X : Ω → ℝ} {b t : ℝ}
    (hX : MemLp X 2 μ) (hmean : μ[X] = 0) (hb : ∀ᵐ ω ∂μ, X ω ≤ b) (ht : 0 ≤ t)
    (htb : t * b < 3) :
    mgf X μ t ≤ exp ((∫ ω, X ω ^ 2 ∂μ) * t ^ 2 / (2 * (1 - t * b / 3))) := by
  set k : ℝ := t ^ 2 / (2 * (1 - t * b / 3))
  have hpt : ∀ᵐ ω ∂μ, exp (t * X ω) ≤ 1 + t * X ω + k * X ω ^ 2 :=
    hb.mono fun ω hω ↦ exp_mul_le_one_add_mul_add_mul_sq_of_le hω ht htb
  calc mgf X μ t ≤ exp (t * μ[X] + k * ∫ ω, X ω ^ 2 ∂μ) :=
        hX.mgf_le_exp_of_ae_exp_le_quadratic hpt
    _ = exp ((∫ ω, X ω ^ 2 ∂μ) * t ^ 2 / (2 * (1 - t * b / 3))) := by
        rw [hmean]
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
  -- Optimise the Chernoff bound over `t`.
  refine TauCeti.le_exp_neg_sq_div_of_forall_le_exp_mul_exp hv0 hε fun t ht htb ↦ ?_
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

/-- **The lower tail of a sum of nonnegative variables.** Let the `Xᵢ`, `i ∈ s`, be independent,
square integrable and nonnegative almost surely, and let `∑ i ∈ s, E Xᵢ² ≤ v`. Then for `0 ≤ ε`,
`P(∑ i ∈ s, Xᵢ ≤ ∑ i ∈ s, E Xᵢ - ε) ≤ exp (-ε ^ 2 / (2 * v))`. Unlike in Bernstein's inequality for
the upper tail, no upper bound on the `Xᵢ` is needed. For `v = 0` the right side is `1`. -/
theorem measureReal_sum_le_sub_le_of_nonneg {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {v ε : ℝ} (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (h0 : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ X i ω) (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v) (hε : 0 ≤ ε) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ ∑ i ∈ s, μ[X i] - ε} ≤ exp (-ε ^ 2 / (2 * v)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hv0 : 0 ≤ v :=
    (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X i ω)).trans hv
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) μ :=
    Finset.aemeasurable_fun_sum s fun i hi ↦ (hX i hi).aestronglyMeasurable.aemeasurable
  -- Optimise the Chernoff bound at `-t` over `t`.
  refine (TauCeti.le_exp_neg_sq_div_of_forall_le_exp_mul_exp (b := 0) hv0 hε
    fun t ht _ ↦ ?_).trans_eq (by simp)
  have hmgf : mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ (-t) ≤
      exp (∑ i ∈ s, (-t * μ[X i] + t ^ 2 / 2 * ∫ ω, X i ω ^ 2 ∂μ)) := by
    rw [h_indep.mgf_sum_of_aemeasurable fun i hi ↦ (hX i hi).aestronglyMeasurable.aemeasurable,
      exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ ↦ mgf_nonneg) fun i hi ↦
      (hX i hi).mgf_le_exp_of_ae_exp_le_quadratic ((h0 i hi).mono fun ω hω ↦ ?_)
    refine (exp_le_one_add_add_sq_div_two_of_nonpos (by nlinarith)).trans_eq (by ring)
  have hint := TauCeti.integrable_exp_mul_of_ge (-t) 0 (neg_nonpos.2 ht) hS_meas
    (((Filter.eventually_all_finset s).2 h0).mono fun ω hω ↦ Finset.sum_nonneg hω)
  calc _ ≤ exp (- -t * (∑ i ∈ s, μ[X i] - ε)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ (-t) :=
        measure_le_le_exp_mul_mgf _ (neg_nonpos.2 ht) hint
    _ ≤ exp (- -t * (∑ i ∈ s, μ[X i] - ε)) *
          exp (∑ i ∈ s, (-t * μ[X i] + t ^ 2 / 2 * ∫ ω, X i ω ^ 2 ∂μ)) := by gcongr
    _ = exp (-t * ε + t ^ 2 / 2 * ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) := by
        rw [← exp_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring_nf
    _ ≤ exp (-t * ε + t ^ 2 / 2 * v) := by gcongr
    _ = _ := by rw [← exp_add]; ring_nf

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
    rw [← variance_eq_integral (hX i hi)]
    exact TauCeti.variance_le_mul_integral_of_ae_mem_Icc ((h0 i hi).and (hb i hi)) (hX i hi)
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
