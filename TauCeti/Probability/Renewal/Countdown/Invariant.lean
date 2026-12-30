/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Countdown.Basic
public import Mathlib.Probability.Kernel.Invariance
import Mathlib.Algebra.Order.Interval.Set.SuccPred
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.MeasureTheory.Measure.Interval

/-!
# The invariant tail measure of a countdown chain

The countdown chain with reset law `μ` has an invariant measure assigning mass `μ [j, ∞)`
to state `j`. Its total mass is the extended mean of the reset plus one. Consequently it
can be normalized to an invariant probability exactly when this mean is finite. This gives
the explicit equilibrium weights used for arithmetic renewal limits, without a moment
assumption in the unnormalized balance identity.

Integrating a function `h` against the tail measure averages the sums `h 0 + ⋯ + h j` over the
reset `j`. So the `n`-th moment of the tail measure is finite exactly when the reset law has a
finite moment of order `n + 1`. Every finite invariant measure is a multiple of the tail measure,
and an invariant probability gives zero the inverse of the mean of one plus the reset.

The measure is concentrated on the natural countdown states. At zero its mass is one,
including when the reset is identically zero; the normalized zero mass is the inverse
mean gap.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  second edition (1971), Chapter XI, the residual-life chain for arithmetic renewals.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- The tail measure of a countdown reset law: state `j` has mass `μ [j, ∞)`. -/
def countdownInvariantMeasure (μ : Measure ℕ) : Measure ℕ :=
  Measure.sum fun j => μ (Ici j) • dirac j

/-- Singleton masses of the countdown tail measure. -/
@[simp] theorem countdownInvariantMeasure_singleton (μ : Measure ℕ) (j : ℕ) :
    μ.countdownInvariantMeasure {j} = μ (Ici j) :=
  sum_smul_dirac_singleton

/-- Evaluation of the countdown tail measure on an arbitrary set. -/
theorem countdownInvariantMeasure_apply (μ : Measure ℕ) (s : Set ℕ) :
    μ.countdownInvariantMeasure s = ∑' j : s, μ (Ici (j : ℕ)) := by
  simpa using (tsum_measure_preimage_singleton (μ := μ.countdownInvariantMeasure)
    (f := id) (to_countable s) (fun j _ => measurableSet_singleton j)).symm

/-- The invariant tail measure depends measurably on the reset law. -/
@[fun_prop] theorem measurable_countdownInvariantMeasure :
    Measurable countdownInvariantMeasure := by
  apply Measure.measurable_measure.mpr
  intro s _
  simp_rw [countdownInvariantMeasure_apply]
  exact Measurable.tsum fun j => Measure.measurable_coe measurableSet_Ici

/-- The countdown tail measure charges only natural countdown states. -/
@[simp] theorem countdownInvariantMeasure_compl_countdownStates (μ : Measure ℕ) :
    μ.countdownInvariantMeasure μ.countdownStatesᶜ = 0 := by
  rw [countdownInvariantMeasure_apply]
  apply tsum_eq_zero_iff.mpr
  intro j
  have hj := j.property
  rw [Set.mem_compl_iff, mem_countdownStates] at hj
  exact nonpos_iff_eq_zero.mp (not_lt.mp hj)

/-- The integral of `h` against the countdown tail measure is the mean, under the reset law, of the
sum of `h` over the states `0, …, j` that the chain visits after a reset at `j`. -/
theorem lintegral_countdownInvariantMeasure (μ : Measure ℕ) (h : ℕ → ℝ≥0∞) :
    ∫⁻ k, h k ∂μ.countdownInvariantMeasure = ∫⁻ j, ∑ k ∈ Finset.range (j + 1), h k ∂μ := by
  rw [(measurable_of_countable fun j : ℕ => j + 1).aemeasurable.lintegral_sum_range_eq_tsum h,
    lintegral_countable']
  simp only [countdownInvariantMeasure_singleton, Nat.lt_succ_iff, Ici_def]

/-- The total mass is the extended mean of one plus the reset, allowing infinite means. -/
theorem countdownInvariantMeasure_univ (μ : Measure ℕ) :
    μ.countdownInvariantMeasure univ = ∫⁻ j, (j + 1 : ℝ≥0∞) ∂μ := by
  simpa using μ.lintegral_countdownInvariantMeasure 1

/-- A function `h` is integrable for the countdown tail measure exactly when the sum of `‖h‖` over
the states `0, …, j` is integrable in `j` for the reset law. -/
theorem integrable_countdownInvariantMeasure_iff {E : Type*} [NormedAddCommGroup E]
    (μ : Measure ℕ) (h : ℕ → E) :
    Integrable h μ.countdownInvariantMeasure ↔
      Integrable (fun j => ∑ k ∈ Finset.range (j + 1), ‖h k‖) μ := by
  simp only [Integrable, AEStronglyMeasurable.of_discrete, true_and, HasFiniteIntegral,
    lintegral_countdownInvariantMeasure]
  refine iff_of_eq (congrArg (· < ∞) (lintegral_congr fun j => ?_))
  rw [Real.eNorm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  simp

/-- The `n`-th moment of the countdown tail measure is finite exactly when the moment of order
`n + 1` of the reset law is. -/
theorem integrable_pow_countdownInvariantMeasure_iff (μ : Measure ℕ) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (fun k : ℕ => (k : ℝ) ^ n) μ.countdownInvariantMeasure ↔
      Integrable (fun j : ℕ => (j : ℝ) ^ (n + 1)) μ := by
  rw [integrable_countdownInvariantMeasure_iff]
  simp only [norm_pow, Real.norm_natCast]
  refine ⟨fun h => (h.const_mul (n + 1 : ℝ)).mono' .of_discrete (.of_forall fun j => ?_),
    fun h => ((h.const_mul 2).add (integrable_const 1)).mono' .of_discrete (.of_forall fun j => ?_)⟩
  · -- Compare the sum of the powers with the integral of `x ^ n` over `[0, j]`.
    have hmono : MonotoneOn (fun x : ℝ => x ^ n) (Icc 0 (0 + (j : ℕ))) :=
      fun x hx y _ hxy => pow_le_pow_left₀ hx.1 hxy n
    have hle := hmono.integral_le_sum
    simp only [zero_add, integral_pow, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at hle
    rw [div_le_iff₀' (by positivity)] at hle
    rw [Real.norm_of_nonneg (by positivity), Finset.sum_range_succ']
    refine hle.trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    calc ∑ k ∈ Finset.range (j + 1), (k : ℝ) ^ n ≤ ∑ _k ∈ Finset.range (j + 1), (j : ℝ) ^ n := by
          gcongr with k hk
          exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      _ = (j : ℝ) ^ (n + 1) + (j : ℝ) ^ n := by simp; ring
      _ ≤ 2 * (j : ℝ) ^ (n + 1) + 1 := by
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · simpa using pow_le_one₀ (n := n) le_rfl zero_le_one
          · have : (j : ℝ) ^ n ≤ (j : ℝ) ^ (n + 1) :=
              pow_le_pow_right₀ (by exact_mod_cast hj) n.le_succ
            linarith

/-- Each state has finite tail mass for finite reset laws, even with infinite first moment. -/
instance (μ : Measure ℕ) [IsFiniteMeasure μ] : SigmaFinite μ.countdownInvariantMeasure := by
  exact Measure.sigmaFinite_iff_measure_singleton_lt_top.mpr (fun j => by simp)

variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

/-- Balance for the countdown chain: reset inflow plus deterministic inflow equals the tail. -/
theorem invariant_countdownInvariantMeasure :
    μ.countdownKernel.Invariant μ.countdownInvariantMeasure := by
  apply (Measure.ext_iff_singleton).2
  intro j
  rw [Measure.bind_apply (measurableSet_singleton j) μ.countdownKernel.measurable.aemeasurable,
    lintegral_countable', tsum_eq_zero_add' (by exact CompleteLattice.summable)]
  simp only [countdownKernel_zero, countdownKernel_succ, countdownInvariantMeasure_singleton]
  have hinflow : (∑' k : ℕ, dirac k {j} * μ (Ici (k + 1))) = μ (Ici (j + 1)) := by
    rw [tsum_eq_single j]
    · simp
    · intro k hk
      simp [hk]
  rw [hinflow]
  have hzero : μ (Ici 0) = 1 := by simp
  rw [hzero, mul_one]
  rw [Ici_add_one_eq_Ioi, ← μ.measure_Ici_eq_singleton_add_Ioi]

omit [IsProbabilityMeasure μ] in
/-- Every finite invariant measure of the countdown chain is a multiple of the tail measure, the
factor being its mass at zero. The chain need not be irreducible. -/
theorem eq_smul_countdownInvariantMeasure {π : Measure ℕ} [IsFiniteMeasure π]
    (hπ : μ.countdownKernel.Invariant π) : π = π {0} • μ.countdownInvariantMeasure := by
  refine Measure.ext_of_singleton fun j => ?_
  rw [smul_apply, countdownInvariantMeasure_singleton, smul_eq_mul]
  -- Balance on `[j, ∞)`: the inflow is `π {0} * μ [j, ∞)` from zero and `π (j, ∞)` from above.
  have hbal : π (Ici j) = π {0} * μ (Ici j) + π (Ioi j) := by
    conv_lhs => rw [← hπ.def, Measure.bind_apply measurableSet_Ici
      μ.countdownKernel.measurable.aemeasurable, lintegral_countable',
      tsum_eq_zero_add' CompleteLattice.summable]
    rw [← lintegral_indicator_one measurableSet_Ioi, lintegral_countable',
      tsum_eq_zero_add' (f := fun k => (Ioi j).indicator 1 k * π {k}) CompleteLattice.summable]
    simp [mul_comm, indicator_apply]
  rw [π.measure_Ici_eq_singleton_add_Ioi] at hbal
  exact (ENNReal.add_left_inj (measure_ne_top π _)).1 hbal

omit [IsProbabilityMeasure μ] in
/-- The mass at zero of an invariant probability of the countdown chain is the inverse of the
extended mean of one plus the reset. -/
theorem apply_singleton_zero_of_invariant_countdownKernel {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ : μ.countdownKernel.Invariant π) : π {0} = (∫⁻ j, (j + 1 : ℝ≥0∞) ∂μ)⁻¹ := by
  have h := congrArg (· univ) (μ.eq_smul_countdownInvariantMeasure hπ)
  simp only [measure_univ, smul_apply, smul_eq_mul, countdownInvariantMeasure_univ] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left h.symm

omit [IsProbabilityMeasure μ] in
/-- If the countdown chain has an invariant probability, then the reset law has finite mean. -/
theorem integrable_natCast_of_invariant_countdownKernel {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ : μ.countdownKernel.Invariant π) : Integrable (fun j : ℕ => (j : ℝ)) μ := by
  have hm : ∫⁻ j, (j + 1 : ℝ≥0∞) ∂μ ≠ ∞ := fun htop => by
    have h0 := μ.apply_singleton_zero_of_invariant_countdownKernel hπ
    rw [htop, ENNReal.inv_top] at h0
    have h := μ.eq_smul_countdownInvariantMeasure hπ
    rw [h0, zero_smul] at h
    exact IsProbabilityMeasure.ne_zero π h
  refine ⟨.of_discrete, lt_of_le_of_lt (lintegral_mono fun j => ?_) hm.lt_top⟩
  simp

omit [IsProbabilityMeasure μ] in
/-- A nonzero finite invariant measure of the countdown chain charges zero. -/
theorem measureReal_singleton_zero_pos_of_invariant_countdownKernel {π : Measure ℕ}
    [IsFiniteMeasure π] [NeZero π] (hπ : μ.countdownKernel.Invariant π) : 0 < π.real {0} := by
  refine ENNReal.toReal_pos (fun h0 => NeZero.ne π ?_) (measure_ne_top π _)
  rw [μ.eq_smul_countdownInvariantMeasure hπ, h0, zero_smul]

omit [IsProbabilityMeasure μ] in
/-- The mass at zero of an invariant probability of the countdown chain is the inverse of the mean
of one plus the reset. The reset law is not assumed to be a probability, because the existence of
an invariant probability forces it to be one. -/
theorem measureReal_singleton_zero_of_invariant_countdownKernel {π : Measure ℕ}
    [IsProbabilityMeasure π] (hπ : μ.countdownKernel.Invariant π) :
    π.real {0} = (∫ j : ℕ, (j : ℝ) ∂μ + 1)⁻¹ := by
  have : IsProbabilityMeasure μ := by
    have h0 : π {0} ≠ 0 := (ENNReal.toReal_pos_iff.1
      (μ.measureReal_singleton_zero_pos_of_invariant_countdownKernel hπ)).1.ne'
    have h := congrArg (· {0}) (μ.eq_smul_countdownInvariantMeasure hπ)
    simp only [smul_apply, smul_eq_mul, countdownInvariantMeasure_singleton] at h
    exact ⟨by simpa using (ENNReal.mul_eq_left h0 (measure_ne_top π _)).1 h.symm⟩
  have hint := μ.integrable_natCast_of_invariant_countdownKernel hπ
  rw [measureReal_def, μ.apply_singleton_zero_of_invariant_countdownKernel hπ, ENNReal.toReal_inv,
    show ∫ j : ℕ, (j : ℝ) ∂μ + 1 = ∫ j : ℕ, ((j : ℝ) + 1) ∂μ by
      rw [integral_add hint (integrable_const 1)]; simp,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun j => by positivity) .of_discrete]
  congr 3 with j
  rw [ENNReal.ofReal_add (by positivity) zero_le_one]
  simp

omit [IsProbabilityMeasure μ] in
/-- Finite mean is exactly finiteness of the total invariant tail mass. -/
theorem isFiniteMeasure_countdownInvariantMeasure_iff :
    IsFiniteMeasure μ.countdownInvariantMeasure ↔ ∫⁻ j, (j + 1 : ℝ≥0∞) ∂μ < ∞ := by
  rw [← countdownInvariantMeasure_univ]
  exact ⟨fun _ => measure_lt_top _ _, fun h => ⟨h⟩⟩

/-- Scaling the tail measure by the inverse mean gives a probability exactly for finite mean.
For infinite mean the inverse is zero, so this scaling is the zero measure instead. -/
theorem isProbabilityMeasure_inv_mean_smul_countdownInvariantMeasure_iff :
    IsProbabilityMeasure ((∫⁻ j, (j + 1 : ℝ≥0∞) ∂μ)⁻¹ • μ.countdownInvariantMeasure) ↔
      ∫⁻ j, (j + 1 : ℝ≥0∞) ∂μ ≠ ∞ := by
  constructor
  · intro h htop
    have hmass := h.measure_univ
    simp [htop] at hmass
  · intro hμ
    constructor
    rw [smul_apply, smul_eq_mul, countdownInvariantMeasure_univ]
    apply ENNReal.inv_mul_cancel _ hμ
    have hpos : 1 ≤ ∫⁻ j, (j + 1 : ℝ≥0∞) ∂μ := by
      calc
        1 = ∫⁻ _ : ℕ, (1 : ℝ≥0∞) ∂μ := by simp
        _ ≤ _ := lintegral_mono fun j => le_add_left le_rfl
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one hpos)

/-- The normalized tail measure satisfies the stationarity equation. -/
theorem invariant_inv_mean_smul_countdownInvariantMeasure :
    μ.countdownKernel.Invariant
      ((∫⁻ j, (j + 1 : ℝ≥0∞) ∂μ)⁻¹ • μ.countdownInvariantMeasure) := by
  rw [Kernel.Invariant, Measure.comp_smul, μ.invariant_countdownInvariantMeasure.def]

omit [IsProbabilityMeasure μ] in
/-- The total invariant mass for a positive integer gap law is its extended first moment. -/
theorem countdownInvariantMeasure_map_pred_univ (hμ : μ {0} = 0) :
    (μ.map Nat.pred).countdownInvariantMeasure univ = ∫⁻ j, (j : ℝ≥0∞) ∂μ := by
  rw [countdownInvariantMeasure_univ,
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  apply lintegral_congr_ae
  have hpos : ∀ᵐ n ∂μ, n ≠ 0 := by
    apply ae_iff.mpr
    simpa using hμ
  filter_upwards [hpos] with n hn
  norm_cast
  exact Nat.succ_pred_eq_of_ne_zero hn

end MeasureTheory.Measure
