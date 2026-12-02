/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Moments.Basic

/-!
# Exponential maximal inequalities for independent partial sums

This file establishes Doob's exponential maximal inequality for partial sums of independent
real random variables whose moment-generating functions are at least `1` at a nonnegative tilt.

## Main declarations

* `ProbabilityTheory.iIndepFun.measureReal_exists_le_sum_ge_le_exp_mul_mgf`: Doob's exponential
  maximal inequality for partial sums `∑ i < k, X i` (`k ≤ N`) of an independent sequence `X`
  satisfying `1 ≤ mgf (X i) μ a` for `i < N` and `a ≥ 0`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Exponentiating partial sums of measurable independent increments with `1 ≤ mgf (Y i) μ a`
gives a submartingale with respect to the block filtration `k ↦ blockSigma Y (Iio k)`. -/
private theorem submartingale_exp_mul_sum {Y : ℕ → Ω → ℝ}
    (hY_indep : iIndepFun Y μ) (hY_meas : ∀ i, Measurable (Y i))
    {a : ℝ} (hY_mgf : ∀ i, 1 ≤ mgf (Y i) μ a) :
    Submartingale (fun k ω ↦ exp (a * ∑ i ∈ Finset.range k, Y i ω))
      { seq := fun k ↦ TauCeti.Probability.blockSigma Y (Set.Iio k)
        mono' := fun _ _ h ↦ TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio h)
        le' := fun k ↦ TauCeti.Probability.blockSigma_le _ fun i _ ↦ hY_meas i } μ := by
  have : IsProbabilityMeasure μ := hY_indep.isProbabilityMeasure
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun k ↦ TauCeti.Probability.blockSigma Y (Set.Iio k)
      mono' := fun _ _ h ↦ TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio h)
      le' := fun k ↦ TauCeti.Probability.blockSigma_le _ fun i _ ↦ hY_meas i }
  let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, Y i ω
  let Z : ℕ → Ω → ℝ := fun k ω ↦ exp (a * S k ω)
  have hY_exp : ∀ i, Integrable (fun ω ↦ exp (a * Y i ω)) μ := fun i ↦
    mgf_pos_iff.1 (zero_lt_one.trans_le (hY_mgf i))
  have hS_meas : ∀ k, Measurable[ℱ k] (S k) := fun k ↦
    Finset.measurable_sum (Finset.range k) fun i hi ↦
      TauCeti.Probability.measurable_blockSigma_of_mem (Finset.mem_range.mp hi)
  have hZ_adapt : StronglyAdapted ℱ Z := fun k ↦
    (measurable_exp.comp (measurable_const.mul (hS_meas k))).stronglyMeasurable
  have hZ_int : ∀ k, Integrable (Z k) μ := fun k ↦
    hY_indep.integrable_exp_mul_sum_of_aemeasurable (fun i _ ↦ (hY_meas i).aemeasurable)
      (fun i _ ↦ hY_exp i)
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

/-- **Doob's exponential maximal inequality for independent partial sums.** Let `X` be an
independent sequence of real random variables, and suppose `a ≥ 0` and `1 ≤ mgf (X i) μ a` for
every `i < N` (which forces `exp (a * X i)` to be integrable and, when `a > 0`, `X i` to be
almost everywhere measurable). Then for every real `t`,
`P(∃ k ≤ N, t ≤ ∑ i < k, X i) ≤ exp (-a * t) * mgf (∑ i < N, X i) μ a`. -/
theorem measureReal_exists_le_sum_ge_le_exp_mul_mgf {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X μ) {N : ℕ} {a t : ℝ}
    (hmgf : ∀ i < N, 1 ≤ mgf (X i) μ a) (ha : 0 ≤ a) :
    μ.real {ω | ∃ k ≤ N, t ≤ ∑ i ∈ Finset.range k, X i ω} ≤
      exp (-a * t) * mgf (fun ω ↦ ∑ i ∈ Finset.range N, X i ω) μ a := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [measureReal_le_one]
  have hexp : ∀ i < N, Integrable (fun ω ↦ exp (a * X i ω)) μ := fun i hi ↦
    mgf_pos_iff.1 (zero_lt_one.trans_le (hmgf i hi))
  have hX : ∀ i < N, AEMeasurable (X i) μ := fun i hi ↦
    Real.aemeasurable_of_aemeasurable_exp_mul ha_pos.ne' (hexp i hi).aemeasurable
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
  have hY_mgf : ∀ i, 1 ≤ mgf (Y i) μ a := fun i ↦ by
    by_cases hi : i < N
    · have hmgf_eq : mgf (Y i) μ a = mgf (X i) μ a := by
        refine integral_congr_ae ?_
        filter_upwards [hY_ae i hi] with ω hω
        simp only [hω]
      rw [hmgf_eq]
      exact hmgf i hi
    · simp [Y, hi, mgf]
  let Z : ℕ → Ω → ℝ := fun k ω ↦ exp (a * ∑ i ∈ Finset.range k, Y i ω)
  have hZ_sub := submartingale_exp_mul_sum hY_indep hY_meas hY_mgf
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
    have hsum : ∑ i ∈ Finset.range k, X i ω = ∑ i ∈ Finset.range k, Y i ω :=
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
    refine (setIntegral_le_integral (hZ_sub.integrable N)
      (.of_forall fun ω ↦ (exp_pos _).le)).trans_eq (integral_congr_ae ?_)
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range N, Y i ω = X i ω :=
      (Filter.eventually_all_finset (Finset.range N)).2 fun i hi ↦
        (hY_ae i (Finset.mem_range.mp hi)).symm
    filter_upwards [hall] with ω hω
    simp only [Finset.sum_congr rfl fun i hi ↦ hω i hi]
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

end ProbabilityTheory.iIndepFun
