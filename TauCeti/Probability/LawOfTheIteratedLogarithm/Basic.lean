/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Bernstein

/-!
# Normalising scale and maximal exponential bounds for the law of the iterated logarithm

This file defines the normalising function `TauCeti.iteratedLogScale v = √(2 v log log v)` for
the law of the iterated logarithm and establishes its basic monotonicity and asymptotic properties,
together with Doob's exponential maximal inequality and Bernstein's maximal inequality for partial
sums of independent random variables.

## Main declarations

* `TauCeti.iteratedLogScale`: the normalising scale `√(2 v log log v)`.
* `TauCeti.iteratedLogScale_le_iteratedLogScale`: monotonicity of `iteratedLogScale` on
  `[exp 1, ∞)`.
* `TauCeti.div_log_log_le_div_log_log`: monotonicity of `v ↦ v / log (log v)` on
  `[exp (exp 1), ∞)`.
* `ProbabilityTheory.iIndepFun.measureReal_exists_le_sum_ge_le_exp_mul_mgf`: Doob's exponential
  maximal inequality for partial sums `∑ i < k, X i` (`k ≤ N`) of independent random variables
  satisfying `1 ≤ mgf (X i) μ a`.
* `ProbabilityTheory.iIndepFun.measureReal_exists_le_sum_ge_le_exp_of_ae_le`: **Bernstein's
  maximal inequality** for partial sums of centred bounded independent random variables.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace TauCeti

/-- The normalising function `√(2 v log log v)` of the law of the iterated logarithm, using
Mathlib's totalised `Real.log` and `Real.sqrt`. On `v ≥ 0`, it is positive for `v > exp 1` and
vanishes at `v = 0` and on `[exp (-1), exp 1]`. -/
def iteratedLogScale (v : ℝ) : ℝ :=
  √(2 * v * log (log v))

/-- The defining formula of `TauCeti.iteratedLogScale`. -/
theorem iteratedLogScale_def (v : ℝ) :
    iteratedLogScale v = √(2 * v * log (log v)) := (rfl)

/-- The normalising scale `iteratedLogScale v` is always nonnegative. -/
@[simp]
theorem iteratedLogScale_nonneg (v : ℝ) : 0 ≤ iteratedLogScale v :=
  sqrt_nonneg _

/-- For `exp 1 ≤ v`, the square of `iteratedLogScale v` is `2 * v * log (log v)`. -/
theorem sq_iteratedLogScale {v : ℝ} (hv : exp 1 ≤ v) :
    iteratedLogScale v ^ 2 = 2 * v * log (log v) := by
  have hv0 : 0 ≤ v := (exp_pos 1).le.trans hv
  have hlog1 : 1 ≤ log v := by simpa using log_le_log (exp_pos 1) hv
  have hlog2 : 0 ≤ log (log v) := log_nonneg hlog1
  rw [iteratedLogScale_def, sq_sqrt (by positivity)]

/-- For `exp 1 < v`, `iteratedLogScale v` is strictly positive. -/
theorem iteratedLogScale_pos {v : ℝ} (hv : exp 1 < v) : 0 < iteratedLogScale v := by
  have hv0 : 0 < v := (exp_pos 1).trans hv
  have hlog1 : 1 < log v := by simpa using log_lt_log (exp_pos 1) hv
  have hlog2 : 0 < log (log v) := log_pos hlog1
  exact sqrt_pos.mpr (by positivity)

/-- On `[exp 1, ∞)`, `iteratedLogScale` is monotone. -/
theorem iteratedLogScale_le_iteratedLogScale {u v : ℝ} (hu : exp 1 ≤ u) (huv : u ≤ v) :
    iteratedLogScale u ≤ iteratedLogScale v := by
  have hu0 : 0 < u := (exp_pos 1).trans_le hu
  have hv0 : 0 < v := hu0.trans_le huv
  have hlogu : 1 ≤ log u := by simpa using log_le_log (exp_pos 1) hu
  have hlogv : log u ≤ log v := log_le_log hu0 huv
  have hlog2u : 0 ≤ log (log u) := log_nonneg hlogu
  have hlog2 : log (log u) ≤ log (log v) := log_le_log (by linarith) hlogv
  refine sqrt_le_sqrt ?_
  gcongr

/-- As `v → ∞`, `iteratedLogScale v → ∞`. -/
theorem tendsto_iteratedLogScale_atTop : Tendsto iteratedLogScale atTop atTop := by
  refine tendsto_sqrt_atTop.comp ?_
  have h2 : Tendsto (fun v : ℝ ↦ 2 * v) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hlog : Tendsto (fun v : ℝ ↦ log (log v)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  exact h2.atTop_mul_atTop₀ hlog

/-- For `exp (exp 1) ≤ u ≤ v`, the growth ratio `u / log (log u)` is monotone. -/
theorem div_log_log_le_div_log_log {u v : ℝ} (hu : exp (exp 1) ≤ u) (huv : u ≤ v) :
    u / log (log u) ≤ v / log (log v) := by
  have hu0 : 0 < u := (exp_pos _).trans_le hu
  have hv0 : 0 < v := hu0.trans_le huv
  have hlogu : exp 1 ≤ log u := by simpa using log_le_log (exp_pos _) hu
  have hlog2u : 1 ≤ log (log u) := by simpa using log_le_log (exp_pos 1) hlogu
  have hlogv : log u ≤ log v := log_le_log hu0 huv
  have hlog2v : 1 ≤ log (log v) := hlog2u.trans (log_le_log ((exp_pos 1).trans_le hlogu) hlogv)
  have hr : 1 ≤ v / u := (one_le_div hu0).2 huv
  -- First, `log v ≤ log u * (v / u)` since `log (v / u) ≤ v / u - 1` and `1 ≤ log u`.
  have h1 : log (v / u) ≤ v / u - 1 := log_le_sub_one_of_pos (div_pos hv0 hu0)
  have hlog1 : 1 ≤ log u := (one_le_exp zero_le_one).trans hlogu
  have h2 : log v ≤ log u * (v / u) := by
    have heq : log v = log u + log (v / u) := by
      rw [log_div hv0.ne' hu0.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_left hlog1 (sub_nonneg.2 hr)]
  -- Repeating once more gives `log (log v) ≤ log (log u) * (v / u)`.
  have h3 : log (log v) ≤ log (log u) + log (v / u) := by
    have hle := log_le_log (by linarith) h2
    rwa [log_mul (by linarith) (div_pos hv0 hu0).ne'] at hle
  have h4 : log (log v) ≤ log (log u) * (v / u) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog2u (sub_nonneg.2 hr)]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  calc u * log (log v) ≤ u * (log (log u) * (v / u)) := mul_le_mul_of_nonneg_left h4 hu0.le
    _ = v * log (log u) := by field_simp

/-- As `v → ∞`, `v / log (log v) → ∞`. -/
theorem tendsto_div_log_log_atTop : Tendsto (fun v : ℝ ↦ v / log (log v)) atTop atTop := by
  have h1 : Tendsto (fun v : ℝ ↦ log (log v) / v) atTop (𝓝 0) := by
    have hlog : Tendsto (fun v : ℝ ↦ log v / v) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using isLittleO_log_id_atTop.tendsto_div_nhds_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
    · filter_upwards [eventually_ge_atTop (exp (exp 1))] with v hv
      have hv0 : 0 < v := (exp_pos _).trans_le hv
      have hlogv : exp 1 ≤ log v := by simpa using log_le_log (exp_pos _) hv
      have hlog1 : 1 ≤ log v := (one_le_exp zero_le_one).trans hlogv
      exact div_nonneg (log_nonneg hlog1) hv0.le
    · filter_upwards [eventually_ge_atTop (exp (exp 1))] with v hv
      have hv0 : 0 < v := (exp_pos _).trans_le hv
      have hlogv : exp 1 ≤ log v := by simpa using log_le_log (exp_pos _) hv
      have hlog0 : 0 < log v := (exp_pos 1).trans_le hlogv
      have hle : log (log v) ≤ log v := (log_le_sub_one_of_pos hlog0).trans (by linarith)
      exact div_le_div_of_nonneg_right hle hv0.le
  have hpos : ∀ᶠ v : ℝ in atTop, 0 < log (log v) / v := by
    filter_upwards [eventually_gt_atTop (exp (exp 1))] with v hv
    have hv0 : 0 < v := (exp_pos _).trans hv
    have hlogv : exp 1 < log v := by simpa using log_lt_log (exp_pos _) hv
    have hlog2v : 1 < log (log v) := by simpa using log_lt_log (exp_pos 1) hlogv
    positivity
  have hinv := Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 hpos)
  refine hinv.congr' ?_
  filter_upwards with v
  simp [inv_div]

end TauCeti

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Doob's exponential maximal inequality for independent partial sums.** If the `X i`,
`i < N`, are independent, almost everywhere measurable, have `exp (a * X i)` integrable and
`1 ≤ mgf (X i) μ a` for some `a ≥ 0`, then for every real `t`,
`P(∃ k ≤ N, t ≤ ∑ i < k, X i) ≤ exp (-a * t) * mgf (∑ i < N, X i) μ a`. -/
theorem measureReal_exists_le_sum_ge_le_exp_mul_mgf {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X μ) {N : ℕ} {a t : ℝ}
    (hX : ∀ i < N, AEMeasurable (X i) μ)
    (hexp : ∀ i < N, Integrable (fun ω ↦ exp (a * X i ω)) μ)
    (hmgf : ∀ i < N, 1 ≤ mgf (X i) μ a) (ha : 0 ≤ a) :
    μ.real {ω | ∃ k ≤ N, t ≤ ∑ i ∈ Finset.range k, X i ω} ≤
      exp (-a * t) * mgf (fun ω ↦ ∑ i ∈ Finset.range N, X i ω) μ a := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  -- Replace `X i` (`i < N`) by measurable representatives and zero out `i ≥ N`.
  let Y : ℕ → Ω → ℝ := fun i ω ↦ if hi : i < N then (hX i hi).mk (X i) ω else 0
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ by
    by_cases hi : i < N
    · simpa only [Y, hi, ↓reduceDIte] using (hX i hi).measurable_mk
    · simp only [Y, hi, ↓reduceDIte]
      exact measurable_const
  have hY_ae : ∀ i < N, X i =ᵐ[μ] Y i := fun i hi ↦ by
    simpa only [Y, hi, ↓reduceDIte] using (hX i hi).ae_eq_mk
  have hY_indep : iIndepFun Y μ := by
    have h0 : iIndepFun (fun i ω ↦ if i < N then X i ω else 0) μ :=
      h_indep.comp (fun i x ↦ if i < N then x else 0) (fun i ↦ by split_ifs <;> fun_prop)
    refine h0.congr fun i ↦ ?_
    by_cases hi : i < N
    · simpa only [Y, hi, ↓reduceDIte, ↓reduceIte] using (hX i hi).ae_eq_mk
    · simp only [Y, hi, ↓reduceDIte, ↓reduceIte]
      exact EventuallyEq.rfl
  have hY_exp : ∀ i, Integrable (fun ω ↦ exp (a * Y i ω)) μ := fun i ↦ by
    by_cases hi : i < N
    · refine (hexp i hi).congr ?_
      filter_upwards [hY_ae i hi] with ω hω
      simp only [hω]
    · simp only [Y, hi, ↓reduceDIte, mul_zero, exp_zero]
      exact integrable_const 1
  have hY_mgf : ∀ i, 1 ≤ mgf (Y i) μ a := fun i ↦ by
    by_cases hi : i < N
    · have hmgf_eq : mgf (Y i) μ a = mgf (X i) μ a := by
        refine integral_congr_ae ?_
        filter_upwards [hY_ae i hi] with ω hω
        simp only [hω]
      rw [hmgf_eq]
      exact hmgf i hi
    · simp [Y, hi, mgf]
  -- Build the natural block filtration and the exponential submartingale
  -- `exp (a * ∑_{i < k} Y i)`.
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun k ↦ TauCeti.Probability.blockSigma Y (Set.Iio k)
      mono' := fun _ _ h ↦ TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio h)
      le' := fun k ↦ TauCeti.Probability.blockSigma_le _ fun i _ ↦ hY_meas i }
  let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, Y i ω
  let Z : ℕ → Ω → ℝ := fun k ω ↦ exp (a * S k ω)
  have hS_meas : ∀ k, Measurable[ℱ k] (S k) := fun k ↦
    Finset.measurable_sum (Finset.range k) fun i hi ↦
      TauCeti.Probability.measurable_blockSigma_of_mem (Finset.mem_range.mp hi)
  have hZ_adapt : StronglyAdapted ℱ Z := fun k ↦
    (measurable_exp.comp (measurable_const.mul (hS_meas k))).stronglyMeasurable
  have hZ_int : ∀ k, Integrable (Z k) μ := fun k ↦
    hY_indep.integrable_exp_mul_sum_of_aemeasurable (fun i _ ↦ (hY_meas i).aemeasurable)
      (fun i _ ↦ hY_exp i)
  have hZ_sub : Submartingale Z ℱ μ := by
    refine ⟨hZ_adapt, fun n k hnk ↦ ?_, hZ_int⟩
    let inc : Ω → ℝ := fun ω ↦ exp (a * ∑ i ∈ Finset.Ico n k, Y i ω)
    have hsplit : Z k = Z n * inc := by
      ext ω
      simp only [Z, S, inc, Pi.mul_apply, ← exp_add, ← mul_add]
      rw [← Finset.sum_range_add_sum_Ico (fun i ↦ Y i ω) hnk]
    have hinc_meas_block : Measurable[TauCeti.Probability.blockSigma Y (Set.Ici n)] inc :=
      measurable_exp.comp (measurable_const.mul (Finset.measurable_sum (Finset.Ico n k) fun i hi ↦
        TauCeti.Probability.measurable_blockSigma_of_mem
          (Set.mem_Ici.mpr (Finset.mem_Ico.mp hi).1)))
    have hdisj : Disjoint (Set.Iio n) (Set.Ici n) :=
      Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ (Set.mem_Iio.mp h1).not_ge h2
    have hinc_indep : Indep (TauCeti.Probability.blockSigma Y (Set.Ici n)) (ℱ n) μ :=
      (TauCeti.Probability.indep_blockSigma_of_disjoint hY_indep hY_meas hdisj).symm
    have hinc_int : Integrable inc μ :=
      hY_indep.integrable_exp_mul_sum_of_aemeasurable (fun i _ ↦ (hY_meas i).aemeasurable)
        (fun i _ ↦ hY_exp i)
    have hprod_int : Integrable (Z n * inc) μ := by
      simpa only [← hsplit] using hZ_int k
    have hpull : μ[Z k | ℱ n] =ᵐ[μ] Z n * μ[inc | ℱ n] := by
      rw [hsplit]
      exact condExp_mul_of_stronglyMeasurable_left (hZ_adapt n) hprod_int hinc_int
    have hce_inc : μ[inc | ℱ n] =ᵐ[μ] fun _ ↦ μ[inc] :=
      MeasureTheory.condExp_indep_eq (TauCeti.Probability.blockSigma_le _ fun i _ ↦ hY_meas i)
        (ℱ.le n) hinc_meas_block.stronglyMeasurable hinc_indep
    have hmgf_inc : 1 ≤ μ[inc] := by
      have heq : μ[inc] = mgf (fun ω ↦ ∑ i ∈ Finset.Ico n k, Y i ω) μ a := rfl
      rw [heq, hY_indep.mgf_sum_of_aemeasurable (fun i _ ↦ (hY_meas i).aemeasurable)]
      simpa using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ hY_mgf i
    filter_upwards [hpull, hce_inc] with ω h1 h2
    rw [h1, Pi.mul_apply, h2]
    exact le_mul_of_one_le_right (exp_pos _).le hmgf_inc
  -- Apply Doob's maximal inequality to `Z` at time `N` and threshold `exp (a * t)`.
  let ε : ℝ≥0 := ⟨exp (a * t), (exp_pos _).le⟩
  have hmax := maximal_ineq hZ_sub (fun k ω ↦ (exp_pos _).le) (ε := ε) N
  have hset_ae : {ω | ∃ k ≤ N, t ≤ ∑ i ∈ Finset.range k, X i ω} ≤ᵐ[μ]
      {ω | (ε : ℝ) ≤ (Finset.range (N + 1)).sup'
        Finset.nonempty_range_add_one fun k ↦ Z k ω} := by
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range N, X i ω = Y i ω :=
      (Filter.eventually_all_finset (Finset.range N)).2 fun i hi ↦
        hY_ae i (Finset.mem_range.mp hi)
    filter_upwards [hall] with ω hω ⟨k, hkN, hk⟩
    simp only [Finset.le_sup'_iff, Finset.mem_range]
    refine ⟨k, Nat.lt_succ_of_le hkN, ?_⟩
    have hsum : ∑ i ∈ Finset.range k, X i ω = S k ω :=
      Finset.sum_congr rfl fun i hi ↦
        hω i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hkN))
    simp only [Z, ε, ← hsum]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk ha)
  have hmeas_le : μ {ω | ∃ k ≤ N, t ≤ ∑ i ∈ Finset.range k, X i ω} ≤
      μ {ω | (ε : ℝ) ≤ (Finset.range (N + 1)).sup'
        Finset.nonempty_range_add_one fun k ↦ Z k ω} :=
    measure_mono_ae hset_ae
  have hRHS : ENNReal.ofReal (∫ ω in {ω | (ε : ℝ) ≤ (Finset.range (N + 1)).sup'
        Finset.nonempty_range_add_one fun k ↦ Z k ω}, Z N ω ∂μ) ≤
      ENNReal.ofReal (mgf (fun ω ↦ ∑ i ∈ Finset.range N, X i ω) μ a) := by
    refine ENNReal.ofReal_le_ofReal ?_
    refine (setIntegral_le_integral (hZ_int N) (.of_forall fun ω ↦ (exp_pos _).le)).trans_eq
      (integral_congr_ae ?_)
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range N, Y i ω = X i ω :=
      (Filter.eventually_all_finset (Finset.range N)).2 fun i hi ↦
        (hY_ae i (Finset.mem_range.mp hi)).symm
    filter_upwards [hall] with ω hω
    simp only [Z, S, Finset.sum_congr rfl fun i hi ↦ hω i hi]
  have hcomb : (ε : ℝ≥0∞) * μ {ω | ∃ k ≤ N, t ≤ ∑ i ∈ Finset.range k, X i ω} ≤
      ENNReal.ofReal (mgf (fun ω ↦ ∑ i ∈ Finset.range N, X i ω) μ a) :=
    (mul_le_mul_of_nonneg_left hmeas_le zero_le).trans (hmax.trans hRHS)
  have hreal : (ε : ℝ) * μ.real {ω | ∃ k ≤ N, t ≤ ∑ i ∈ Finset.range k, X i ω} ≤
      mgf (fun ω ↦ ∑ i ∈ Finset.range N, X i ω) μ a := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def] at h1
    exact h1.trans (ENNReal.toReal_ofReal mgf_nonneg).le
  have hexp_pos : 0 < (ε : ℝ) := exp_pos _
  have hε : (ε : ℝ) = exp (a * t) := rfl
  have hεinv : exp (-a * t) = (ε : ℝ)⁻¹ := by
    rw [hε, neg_mul, exp_neg]
  rw [hεinv]
  exact (le_inv_mul_iff₀ hexp_pos).2 (by simpa [mul_comm] using hreal)

/-- **Bernstein's maximal inequality.** Let the `X i`, `i < N`, be independent with mean zero,
finite second moments and `X i ≤ b` almost surely, and let `v = ∑ i < N, E[X i ^ 2]`. Then for
`0 ≤ t`, `P(∃ k ≤ N, t ≤ ∑ i < k, X i) ≤ exp (-t ^ 2 / (2 * (v + b * t / 3)))`. -/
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
  have hmax := h_indep.measureReal_exists_le_sum_ge_le_exp_mul_mgf (t := t)
    (fun i hi ↦ (hX i hi).aestronglyMeasurable.aemeasurable) hexp hmgf1 ha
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

end ProbabilityTheory.iIndepFun
