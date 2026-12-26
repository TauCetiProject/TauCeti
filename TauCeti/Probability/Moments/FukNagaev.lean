/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Moments.Basic

/-!
# The Fuk–Nagaev inequality for nonnegative random variables

For independent nonnegative random variables `Xᵢ` (`i ∈ s`), truncation level `y > 0`, threshold
`x > 0`, and moment order `t ∈ [0, 1]`, the Fuk–Nagaev inequality controls the upper tail of the
sum on the event where every summand is at most `y`:

`P(∑ i ∈ s, X i ≥ x ∧ ∀ i ∈ s, X i ≤ y) ≤ exp (x / y) * (M / (x * y ^ (t - 1))) ^ (x / y)`,

where `M = ∑ i ∈ s, ∫ ω in {ω | X i ω ≤ y}, (X i ω) ^ t ∂P` is the sum of truncated `t`-th
moments.

The proof truncates each summand to `X'ᵢ = Xᵢ 1_{Xᵢ ≤ y}` so that the target event is contained in
`{∑ X'ᵢ ≥ x}`. By convexity of the exponential on `[0, y]` and monotonicity of `r ↦ r ^ t` on
`[0, 1]` for `t ∈ [0, 1]`, every `u ∈ [0, y]` and `l ≥ 0` satisfy
`exp (l * u) - 1 ≤ (u / y) ^ t * (exp (l * y) - 1)`. Integrating and applying `1 + z ≤ exp z`
bounds the moment-generating function of each `X'ᵢ`, independence multiplies the bounds, and
optimising the exponential Markov inequality at `l = y⁻¹ * log (1 + x * y ^ (t - 1) / M)` yields
the result.

## Main results

* `Real.exp_mul_sub_one_le_rpow_div`: pointwise convexity bound
  `exp (l * u) - 1 ≤ (u / y) ^ t * (exp (l * y) - 1)` for `0 ≤ u ≤ y`, `0 ≤ l`, and `t ∈ [0, 1]`.
* `ProbabilityTheory.mgf_trunc_le_exp_fukNagaev`: single-variable MGF bound for `X 1_{X ≤ y}`
  under a sub-probability measure `μ Set.univ ≤ 1`.
* `ProbabilityTheory.iIndepFun.mgf_sum_trunc_le_fukNagaev`: MGF bound for a finite sum of
  independent truncated nonnegative variables.
* `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_fukNagaev`: general non-identically
  distributed Fuk–Nagaev inequality for real-valued a.e. nonnegative independent variables.
* `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_fukNagaev_nnreal`: specialization to
  `ℝ≥0`-valued independent variables.
* `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_fukNagaev_identDistrib`: i.i.d.
  specialization over `Finset.range n` for `ℝ≥0`-valued variables.

## References

* D. Kh. Fuk and S. V. Nagaev, *Probability inequalities for sums of independent random variables*,
  Theory Probab. Appl. 16 (1971), 643–660.
* S. V. Nagaev, *Large deviations of sums of independent random variables*, Ann. Probab. 7 (1979),
  745–789, Theorem 1.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Real
open scoped NNReal

namespace Real

/-- Convexity and power-monotonicity bound underlying the Fuk–Nagaev inequality: for
`0 ≤ u ≤ y`, `0 < y`, `0 ≤ l`, and `t ∈ [0, 1]`,
`exp (l * u) - 1 ≤ (u / y) ^ t * (exp (l * y) - 1)`. -/
theorem exp_mul_sub_one_le_rpow_div {u y l t : ℝ} (hu0 : 0 ≤ u) (huy : u ≤ y) (hy : 0 < y)
    (hl : 0 ≤ l) (ht : t ∈ Icc (0 : ℝ) 1) :
    exp (l * u) - 1 ≤ (u / y) ^ t * (exp (l * y) - 1) := by
  set r : ℝ := u / y
  have hr0 : 0 ≤ r := div_nonneg hu0 hy.le
  have hr1 : r ≤ 1 := (div_le_one hy).2 huy
  have hconv : exp (l * u) ≤ (1 - r) * exp 0 + r * exp (l * y) := by
    have hlu : l * u = (1 - r) * 0 + r * (l * y) := by
      simp only [r, mul_zero, zero_add]
      field_simp [hy.ne']
    rw [hlu]
    exact convexOn_exp.2 (mem_univ 0) (mem_univ (l * y)) (sub_nonneg.2 hr1) hr0 (sub_add_cancel 1 r)
  have hlin : exp (l * u) - 1 ≤ r * (exp (l * y) - 1) := by
    rw [exp_zero] at hconv
    linarith
  have hr_le : r ≤ r ^ t := by
    rcases hr0.eq_or_lt with hr_eq | hr_pos
    · rw [← hr_eq]
      exact rpow_nonneg le_rfl t
    · calc
        r = r ^ (1 : ℝ) := (rpow_one r).symm
        _ ≤ r ^ t := rpow_le_rpow_of_exponent_ge hr_pos hr1 ht.2
  have hexp_nn : 0 ≤ exp (l * y) - 1 := sub_nonneg.2 (one_le_exp (mul_nonneg hl hy.le))
  exact hlin.trans (mul_le_mul_of_nonneg_right hr_le hexp_nn)

end Real

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private theorem integrable_indicator_rpow_of_nonneg {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {y t : ℝ} (hX : AEMeasurable X μ) (hnn : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable ({ω | X ω ≤ y}.indicator fun ω ↦ (X ω) ^ t) μ := by
  have hs : NullMeasurableSet {ω | X ω ≤ y} μ := nullMeasurableSet_le hX aemeasurable_const
  refine Integrable.mono' (integrable_const (y ^ t))
    ((hX.pow_const t).aestronglyMeasurable.indicator₀ hs) ?_
  filter_upwards [hnn] with ω hω
  by_cases hle : X ω ≤ y
  · have hmem : ω ∈ {ω | X ω ≤ y} := hle
    rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (rpow_nonneg hω t)]
    exact rpow_le_rpow hω hle ht.1
  · rw [Set.indicator_of_notMem hle, norm_zero]
    exact rpow_nonneg hy.le t

/-- Single-variable MGF bound for the truncated nonnegative variable `X 1_{X ≤ y}` under a
sub-probability measure `μ Set.univ ≤ 1`: for `y > 0`, `t ∈ [0, 1]`, and `l ≥ 0`,
`mgf (fun ω ↦ if X ω ≤ y then X ω else 0) μ l ≤ exp ((exp (l * y) - 1) / y ^ t * ∫_{X ≤ y} X^t)`.
-/
theorem mgf_trunc_le_exp_fukNagaev {μ : Measure Ω} {X : Ω → ℝ} {y t l : ℝ}
    (hμ : μ Set.univ ≤ 1) (hX : AEMeasurable X μ) (hnn : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) 1) (hl : 0 ≤ l) :
    mgf (fun ω ↦ if X ω ≤ y then X ω else 0) μ l ≤
      exp ((exp (l * y) - 1) / y ^ t * ∫ ω in {ω | X ω ≤ y}, (X ω) ^ t ∂μ) := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  set Y : Ω → ℝ := fun ω ↦ if X ω ≤ y then X ω else 0
  have hs : NullMeasurableSet {ω | X ω ≤ y} μ := nullMeasurableSet_le hX aemeasurable_const
  have hY_meas : AEMeasurable Y μ :=
    ((measurable_id.ite measurableSet_Iic measurable_const).comp_aemeasurable hX)
  have hY_le : ∀ᵐ ω ∂μ, Y ω ≤ y := ae_of_all _ fun ω ↦ by
    by_cases h : X ω ≤ y <;> simp [Y, h, hy.le]
  have hexp_int : Integrable (fun ω ↦ exp (l * Y ω)) μ :=
    integrable_exp_mul_of_le l y hl hY_meas hY_le
  have hind_int := integrable_indicator_rpow_of_nonneg hX hnn hy ht
  have hpt : ∀ᵐ ω ∂μ, exp (l * Y ω) ≤
      1 + (exp (l * y) - 1) / y ^ t * {ω | X ω ≤ y}.indicator (fun ω ↦ (X ω) ^ t) ω := by
    filter_upwards [hnn] with ω hω
    by_cases hle : X ω ≤ y
    · have hmem : ω ∈ {ω | X ω ≤ y} := hle
      have hconv := Real.exp_mul_sub_one_le_rpow_div hω hle hy hl ht
      rw [div_rpow hω hy.le] at hconv
      simp only [Y, hle, ↓reduceIte, Set.indicator_of_mem hmem]
      linarith [show (X ω) ^ t / y ^ t * (exp (l * y) - 1) =
        (exp (l * y) - 1) / y ^ t * (X ω) ^ t by ring]
    · simp [Y, hle]
  have hint_rhs : Integrable
      (fun ω ↦ 1 + (exp (l * y) - 1) / y ^ t * {ω | X ω ≤ y}.indicator (fun ω ↦ (X ω) ^ t) ω) μ :=
    (integrable_const 1).add (hind_int.const_mul _)
  have hmgf_le : mgf Y μ l ≤
      μ.real Set.univ + (exp (l * y) - 1) / y ^ t * ∫ ω in {ω | X ω ≤ y}, (X ω) ^ t ∂μ := by
    have h0 := integral_mono_ae hexp_int hint_rhs hpt
    rw [integral_add (integrable_const 1) (hind_int.const_mul _), integral_const, smul_eq_mul,
      mul_one, integral_const_mul, integral_indicator₀ hs] at h0
    exact h0
  have hμ1 : μ.real Set.univ ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hμ)
  have h1 : μ.real Set.univ + (exp (l * y) - 1) / y ^ t * ∫ ω in {ω | X ω ≤ y}, (X ω) ^ t ∂μ ≤
      1 + (exp (l * y) - 1) / y ^ t * ∫ ω in {ω | X ω ≤ y}, (X ω) ^ t ∂μ := by linarith
  exact (hmgf_le.trans h1).trans (by
    simpa [add_comm] using add_one_le_exp
      ((exp (l * y) - 1) / y ^ t * ∫ ω in {ω | X ω ≤ y}, (X ω) ^ t ∂μ))

namespace iIndepFun

/-- MGF bound for a finite sum of independent truncated nonnegative random variables. -/
theorem mgf_sum_trunc_le_fukNagaev {ι : Type*} {X : ι → Ω → ℝ} {μ : Measure Ω}
    (h_indep : iIndepFun X μ) {s : Finset ι}
    (hmeas : ∀ i ∈ s, AEMeasurable (X i) μ) (hnn : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ X i ω)
    {y t l : ℝ} (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) 1) (hl : 0 ≤ l) :
    mgf (fun ω ↦ ∑ i ∈ s, if X i ω ≤ y then X i ω else 0) μ l ≤
      exp ((exp (l * y) - 1) / y ^ t *
        ∑ i ∈ s, ∫ ω in {ω | X i ω ≤ y}, (X i ω) ^ t ∂μ) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let trunc : ℝ → ℝ := fun u ↦ if u ≤ y then u else 0
  have htrunc_meas : Measurable trunc := measurable_id.ite measurableSet_Iic measurable_const
  have hind_trunc : iIndepFun (fun i ω ↦ trunc (X i ω)) μ :=
    h_indep.comp (fun _ ↦ trunc) (fun _ ↦ htrunc_meas)
  have hmgf := hind_trunc.mgf_sum_le_exp_sum (s := s) (t := l)
    (fun i hi ↦ htrunc_meas.comp_aemeasurable (hmeas i hi))
    (fun i hi ↦ mgf_trunc_le_exp_fukNagaev prob_le_one (hmeas i hi) (hnn i hi) hy ht hl)
  simpa only [trunc, ← Finset.mul_sum] using hmgf

private theorem measureReal_eq_zero_of_sum_trunc_moment_eq_zero {ι : Type*} {X : ι → Ω → ℝ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : Finset ι}
    (hmeas : ∀ i ∈ s, AEMeasurable (X i) μ) (hnn : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ X i ω)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) 1)
    (hM0 : ∑ i ∈ s, ∫ ω in {ω | X i ω ≤ y}, (X i ω) ^ t ∂μ = 0) :
    μ.real {ω | x ≤ ∑ i ∈ s, X i ω ∧ ∀ i ∈ s, X i ω ≤ y} = 0 := by
  have hterm0 : ∀ i ∈ s, ∫ ω in {ω | X i ω ≤ y}, (X i ω) ^ t ∂μ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ setIntegral_nonneg_of_ae
      ((hnn i hi).mono fun ω hω ↦ rpow_nonneg hω t)).1 hM0
  have hae_coord : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ y → X i ω = 0 := by
    intro i hi
    have hs : NullMeasurableSet {ω | X i ω ≤ y} μ :=
      nullMeasurableSet_le (hmeas i hi) aemeasurable_const
    have hind_int := integrable_indicator_rpow_of_nonneg (hmeas i hi) (hnn i hi) hy ht
    have hint0 : ∫ ω, {ω | X i ω ≤ y}.indicator (fun ω ↦ (X i ω) ^ t) ω ∂μ = 0 := by
      rw [integral_indicator₀ hs]; exact hterm0 i hi
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      ((hnn i hi).mono fun ω hω ↦ Set.indicator_nonneg (fun _ _ ↦ rpow_nonneg hω t) ω)
      hind_int).1 hint0
    filter_upwards [hae0, hnn i hi] with ω hω0 hωnn hle
    have hmem : ω ∈ {ω | X i ω ≤ y} := hle
    simp only [Pi.zero_apply, Set.indicator_of_mem hmem] at hω0
    rcases ht.1.eq_or_lt with rfl | htpos
    · simp at hω0
    · exact (rpow_eq_zero hωnn htpos.ne').1 hω0
  have hnull : μ {ω | x ≤ ∑ i ∈ s, X i ω ∧ ∀ i ∈ s, X i ω ≤ y} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_)
      (ae_iff.1 ((Filter.eventually_all_finset s).2 hae_coord))
    intro hall
    have hsum0 : ∑ i ∈ s, X i ω = 0 := Finset.sum_eq_zero fun i hi ↦ hall i hi (hω.2 i hi)
    linarith [hω.1]
  rw [Measure.real, hnull, ENNReal.toReal_zero]

private theorem fukNagaev_opt_bound {x y t M : ℝ} (hx : 0 < x) (hy : 0 < y) (hM : 0 < M) :
    let l : ℝ := y⁻¹ * log (1 + x * y ^ (t - 1) / M)
    0 ≤ l ∧
      exp (-l * x) * exp ((exp (l * y) - 1) / y ^ t * M) ≤
        exp (x / y) * (M / (x * y ^ (t - 1))) ^ (x / y) := by
  intro l
  set r : ℝ := x * y ^ (t - 1) / M
  have hrpos : 0 < r := div_pos (mul_pos hx (rpow_pos_of_pos hy _)) hM
  have h1r : 1 < 1 + r := by linarith
  have hlpos : 0 ≤ l := mul_nonneg (inv_nonneg.2 hy.le) (log_nonneg h1r.le)
  have hly : l * y = log (1 + r) := by simp only [l, r]; field_simp [hy.ne']
  have hterm2 : (exp (l * y) - 1) / y ^ t * M = x / y := by
    rw [hly, exp_log (zero_lt_one.trans h1r), add_sub_cancel_left]
    have hyt : y ^ (t - 1) / y ^ t = y⁻¹ := by
      rw [← rpow_sub hy, sub_sub_cancel_left, rpow_neg_one]
    calc
      r / y ^ t * M = x * (y ^ (t - 1) / y ^ t) * (M / M) := by simp only [r]; ring
      _ = x / y := by rw [hyt, div_self hM.ne', mul_one, div_eq_mul_inv]
  have hterm1 : exp (-l * x) ≤ (M / (x * y ^ (t - 1))) ^ (x / y) := by
    have hexp : exp (-l * x) = ((1 + r)⁻¹) ^ (x / y) := by
      rw [rpow_def_of_pos (inv_pos.2 (zero_lt_one.trans h1r)), log_inv]
      congr 1; simp only [l, r]; ring
    rw [hexp]
    refine rpow_le_rpow (inv_nonneg.2 (zero_lt_one.trans h1r).le) ?_ (div_nonneg hx.le hy.le)
    rw [show M / (x * y ^ (t - 1)) = r⁻¹ by simp only [r, inv_div]]
    exact inv_anti₀ hrpos (by linarith)
  refine ⟨hlpos, ?_⟩
  rw [hterm2, mul_comm]
  exact mul_le_mul_of_nonneg_left hterm1 (exp_pos _).le

/-- **The Fuk–Nagaev inequality** for independent nonnegative real random variables (non-identically
distributed, over an arbitrary finite index set `s`). -/
theorem measureReal_sum_ge_le_fukNagaev {ι : Type*} {X : ι → Ω → ℝ} {μ : Measure Ω}
    (h_indep : iIndepFun X μ) {s : Finset ι}
    (hmeas : ∀ i ∈ s, AEMeasurable (X i) μ) (hnn : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ X i ω)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) 1) :
    μ.real {ω | x ≤ ∑ i ∈ s, X i ω ∧ ∀ i ∈ s, X i ω ≤ y} ≤
      exp (x / y) *
        ((∑ i ∈ s, ∫ ω in {ω | X i ω ≤ y}, (X i ω) ^ t ∂μ) / (x * y ^ (t - 1))) ^ (x / y) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set M : ℝ := ∑ i ∈ s, ∫ ω in {ω | X i ω ≤ y}, (X i ω) ^ t ∂μ
  have hMnn : 0 ≤ M := Finset.sum_nonneg fun i hi ↦ setIntegral_nonneg_of_ae
    ((hnn i hi).mono fun ω hω ↦ rpow_nonneg hω t)
  rcases hMnn.eq_or_lt with hM0 | hMpos
  · rw [measureReal_eq_zero_of_sum_trunc_moment_eq_zero hmeas hnn hx hy ht hM0.symm, ← hM0,
      zero_div, zero_rpow (div_pos hx hy).ne', mul_zero]
  set l : ℝ := y⁻¹ * log (1 + x * y ^ (t - 1) / M)
  have hopt := fukNagaev_opt_bound (t := t) hx hy hMpos
  let Y : ι → Ω → ℝ := fun i ω ↦ if X i ω ≤ y then X i ω else 0
  have hsub : {ω | x ≤ ∑ i ∈ s, X i ω ∧ ∀ i ∈ s, X i ω ≤ y} ⊆ {ω | x ≤ ∑ i ∈ s, Y i ω} := by
    intro ω hω
    have heq : ∑ i ∈ s, Y i ω = ∑ i ∈ s, X i ω :=
      Finset.sum_congr rfl fun i hi ↦ by simp only [Y, hω.2 i hi, ↓reduceIte]
    simpa only [mem_ofPred_eq, heq] using hω.1
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, Y i ω) μ :=
    Finset.aemeasurable_fun_sum s fun i hi ↦
      (measurable_id.ite measurableSet_Iic measurable_const).comp_aemeasurable (hmeas i hi)
  have hS_le : ∀ᵐ ω ∂μ, ∑ i ∈ s, Y i ω ≤ s.card * y := ae_of_all _ fun ω ↦ by
    calc
      ∑ i ∈ s, Y i ω ≤ ∑ _i ∈ s, y := Finset.sum_le_sum fun i _ ↦ by
        by_cases h : X i ω ≤ y <;> simp [Y, h, hy.le]
      _ = s.card * y := by rw [Finset.sum_const, nsmul_eq_mul]
  calc
    μ.real {ω | x ≤ ∑ i ∈ s, X i ω ∧ ∀ i ∈ s, X i ω ≤ y}
        ≤ μ.real {ω | x ≤ ∑ i ∈ s, Y i ω} := measureReal_mono hsub
    _ ≤ exp (-l * x) * mgf (fun ω ↦ ∑ i ∈ s, Y i ω) μ l :=
        measure_ge_le_exp_mul_mgf x hopt.1 (integrable_exp_mul_of_le l _ hopt.1 hS_meas hS_le)
    _ ≤ exp (-l * x) * exp ((exp (l * y) - 1) / y ^ t * M) :=
        mul_le_mul_of_nonneg_left (h_indep.mgf_sum_trunc_le_fukNagaev hmeas hnn hy ht hopt.1)
          (exp_pos _).le
    _ ≤ exp (x / y) * (M / (x * y ^ (t - 1))) ^ (x / y) := hopt.2

/-- **The Fuk–Nagaev inequality** for independent `ℝ≥0`-valued random variables over a finite
index set `s`. -/
theorem measureReal_sum_ge_le_fukNagaev_nnreal {ι : Type*} {X : ι → Ω → ℝ≥0} {μ : Measure Ω}
    (h_indep : iIndepFun X μ) {s : Finset ι} (hmeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) 1) :
    μ.real {ω | x ≤ ∑ i ∈ s, (X i ω : ℝ) ∧ ∀ i ∈ s, (X i ω : ℝ) ≤ y} ≤
      exp (x / y) *
        ((∑ i ∈ s, ∫ ω in {ω | (X i ω : ℝ) ≤ y}, (X i ω : ℝ) ^ t ∂μ) /
          (x * y ^ (t - 1))) ^ (x / y) :=
  (h_indep.comp (fun _ ↦ ((↑) : ℝ≥0 → ℝ))
    (fun _ ↦ NNReal.continuous_coe.measurable)).measureReal_sum_ge_le_fukNagaev
    (fun i hi ↦ NNReal.continuous_coe.measurable.comp_aemeasurable (hmeas i hi))
    (fun _ _ ↦ ae_of_all _ fun ω ↦ (X _ ω).coe_nonneg) hx hy ht

/-- **The Fuk–Nagaev inequality for i.i.d. nonnegative summands**: for independent identically
distributed `X : ℕ → Ω → ℝ≥0`, `0 < x`, `0 < y`, and `t ∈ [0, 1]`,
`P(Sₙ ≥ x, max_{i < n} X i ≤ y) ≤ e^{x / y} (n E[X^t; X ≤ y] / (x y^{t - 1}))^{x / y}`. -/
theorem measureReal_sum_ge_le_fukNagaev_identDistrib {X : ℕ → Ω → ℝ≥0} {μ : Measure Ω}
    (h_indep : iIndepFun X μ) (hid : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (n : ℕ) {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) 1) :
    μ.real {ω | x ≤ ∑ i ∈ range n, (X i ω : ℝ) ∧ ∀ i < n, (X i ω : ℝ) ≤ y} ≤
      exp (x / y) *
        ((n * ∫ ω in {ω | (X 0 ω : ℝ) ≤ y}, (X 0 ω : ℝ) ^ t ∂μ) / (x * y ^ (t - 1))) ^ (x / y) := by
  have hmeas : ∀ i ∈ range n, AEMeasurable (X i) μ := fun i _ ↦ (hid i).aemeasurable_fst
  have h := h_indep.measureReal_sum_ge_le_fukNagaev_nnreal hmeas hx hy ht
  have hevent :
      {ω | x ≤ ∑ i ∈ range n, (X i ω : ℝ) ∧ ∀ i < n, (X i ω : ℝ) ≤ y} =
        {ω | x ≤ ∑ i ∈ range n, (X i ω : ℝ) ∧ ∀ i ∈ range n, (X i ω : ℝ) ≤ y} := by
    ext ω; simp [Finset.mem_range]
  have hmoment (i : ℕ) :
      ∫ ω in {ω | (X i ω : ℝ) ≤ y}, (X i ω : ℝ) ^ t ∂μ =
        ∫ ω in {ω | (X 0 ω : ℝ) ≤ y}, (X 0 ω : ℝ) ^ t ∂μ := by
    let φ : ℝ≥0 → ℝ := fun u ↦ if (u : ℝ) ≤ y then (u : ℝ) ^ t else 0
    have hφ : Measurable φ :=
      (NNReal.continuous_coe.measurable.pow_const t).ite
        (measurableSet_Iic.preimage NNReal.continuous_coe.measurable) measurable_const
    have h1 (k : ℕ) : ∫ ω in {ω | (X k ω : ℝ) ≤ y}, (X k ω : ℝ) ^ t ∂μ = ∫ ω, φ (X k ω) ∂μ := by
      have hs : NullMeasurableSet {ω | (X k ω : ℝ) ≤ y} μ :=
        nullMeasurableSet_le
          (NNReal.continuous_coe.measurable.comp_aemeasurable (hid k).aemeasurable_fst)
          aemeasurable_const
      rw [← integral_indicator₀ hs]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      by_cases hle : (X k ω : ℝ) ≤ y <;> simp [φ, hle, Set.indicator]
    rw [h1 i, h1 0]
    exact ((hid i).comp hφ).integral_eq
  rw [hevent]
  simpa only [hmoment, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

end iIndepFun

end ProbabilityTheory
