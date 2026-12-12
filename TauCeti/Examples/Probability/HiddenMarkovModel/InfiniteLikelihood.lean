/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Forward
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# A countable hidden Markov model with infinite likelihood

State `s : ℕ` has initial mass `2⁻¹ ^ (s + 1)`. Its emission law is uniform on the closed
interval from zero to the reciprocal of `2 ^ (s + 1) - 1`, with Lebesgue measure on `[0, 1]`
as common reference. At zero each weighted density equals `1 - 2⁻¹ ^ (s + 1)`, so their sum
is infinite. At a positive observation only finitely many of the intervals contribute.
The exceptional singleton has reference measure zero.
-/

public section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Examples.HMMInfiniteLikelihood

/-- The state with index n has probability 2⁻⁽ⁿ⁺¹⁾. -/
noncomputable def prior : PMF ℕ :=
  ⟨fun s ↦ (2⁻¹ : ℝ≥0∞) ^ (s + 1), by
    apply CompleteLattice.summable.hasSum_iff.mpr
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- The geometric mass of state s. -/
@[simp] theorem prior_apply (s : ℕ) : prior s = (2⁻¹ : ℝ≥0∞) ^ (s + 1) := (rfl)

/-- Height of the emission density in hidden state s. -/
private def height (s : ℕ) : ℝ≥0 := 2 ^ (s + 1) - 1

private theorem one_le_height (s : ℕ) : 1 ≤ height s := by
  have h : (2 : ℝ≥0) ≤ 2 ^ (s + 1) := le_self_pow (by norm_num) (by omega)
  unfold height
  rw [le_tsub_iff_left ((by norm_num : (1 : ℝ≥0) ≤ 2).trans h)]
  simpa only [one_add_one_eq_two] using h

private theorem height_pos (s : ℕ) : 0 < height s := zero_lt_one.trans_le (one_le_height s)

/-- Uniform emission on the closed interval of reciprocal length. -/
noncomputable def emission (s : ℕ) (y : ℝ) : ℝ≥0 :=
  (Icc (0 : ℝ) (height s : ℝ)⁻¹).indicator (fun _ ↦ height s) y

/-- Each emission density is measurable. -/
theorem measurable_emission (s : ℕ) : Measurable (emission s) :=
  measurable_const.indicator measurableSet_Icc

/-- Each conditional emission integrates to one under the common reference measure. -/
theorem lintegral_emission (s : ℕ) :
    ∫⁻ y, (emission s y : ℝ≥0∞) ∂volume.restrict (Icc (0 : ℝ) 1) = 1 := by
  have hsub : Icc (0 : ℝ) (height s : ℝ)⁻¹ ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc_right ((inv_le_one₀ (by exact_mod_cast height_pos s)).2
      (by exact_mod_cast one_le_height s))
  simp_rw [emission, ENNReal.coe_indicator]
  rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict_of_subset hsub]
  have hpos : 0 < (height s : ℝ) := by exact_mod_cast height_pos s
  simpa [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_inv_of_pos hpos] using
    (ENNReal.mul_inv_cancel (by exact_mod_cast (height_pos s).ne' : (height s : ℝ≥0∞) ≠ 0)
      ENNReal.coe_ne_top)

private theorem pow_le_height (s : ℕ) : (2 : ℝ≥0)^s ≤ height s := by
  have h : (1 : ℝ≥0) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  unfold height
  rw [pow_succ, mul_two, le_tsub_iff_left (h.trans (le_add_of_nonneg_right zero_le))]
  gcongr

private theorem emission_zero (s : ℕ) : emission s 0 = height s := by simp [emission]

/-- Exact contribution of the hidden state at the shared endpoint. -/
theorem prior_mul_emission_zero (s : ℕ) :
    prior s * (emission s 0 : ℝ≥0∞) = 1 - (2⁻¹ : ℝ≥0∞) ^ (s + 1) := by
  rw [prior_apply, emission_zero, height, ENNReal.coe_sub]
  push_cast
  rw [ENNReal.mul_sub, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel (by positivity) (by finiteness)]
  · simp
  · intros
    finiteness

/-- At the shared endpoint every state's weighted density is at least one half. -/
private theorem half_le_prior_mul_emission_zero (s : ℕ) :
    (2⁻¹ : ℝ≥0∞) ≤ prior s * (emission s 0 : ℝ≥0∞) := by
  rw [prior_mul_emission_zero]
  calc
    (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := by norm_num
    _ ≤ _ := by
      apply tsub_le_tsub_left
      rw [pow_succ]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (by norm_num))

/-- The mixture likelihood density is infinite at zero. -/
private theorem tsum_prior_emission_zero : ∑' s, prior s * (emission s 0 : ℝ≥0∞) = ∞ := by
  apply top_unique
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := (2⁻¹ : ℝ≥0∞)) (by simp)]
  exact tsum_le_tsum half_le_prior_mul_emission_zero

/-- At one half only the initial interval contributes. -/
@[simp] theorem emission_half (s : ℕ) :
    emission s 2⁻¹ = if s = 0 then 1 else 0 := by
  cases s with
  | zero =>
    have hh : height 0 = 1 := by
      unfold height
      rw [tsub_eq_iff_eq_add_of_le (by norm_num)]
      norm_num
    norm_num [emission, hh, Set.indicator, Set.mem_Icc]
  | succ n =>
    have hfour : (4 : ℝ≥0) ≤ 2 ^ (n + 1 + 1) := by
      calc
        (4 : ℝ≥0) = 1 * 2 * 2 := by norm_num
        _ ≤ 2 ^ n * 2 * 2 := by
          gcongr
          exact one_le_pow₀ (by norm_num)
        _ = _ := by rw [pow_succ 2 (n + 1), pow_succ 2 n]
    have hthree : (3 : ℝ≥0) ≤ height (n + 1) := by
      calc
        (3 : ℝ≥0) = 4 - 1 := by
          symm
          rw [tsub_eq_iff_eq_add_of_le (by norm_num)]
          norm_num
        _ ≤ _ := tsub_le_tsub_right hfour 1
    have hh : (3 : ℝ) ≤ (height (n + 1) : ℝ) := by exact_mod_cast hthree
    have hpos : 0 < (height (n + 1) : ℝ) := by linarith
    have hlt : (height (n + 1) : ℝ)⁻¹ < 1 / 2 :=
      (inv_lt_comm₀ hpos (by norm_num)).2 (by norm_num; linarith)
    rw [one_div] at hlt
    simp [emission, not_le.mpr hlt]

/-- Every strictly positive observation lies in only finitely many emission intervals. -/
theorem finite_support_emission_of_pos {y : ℝ} (hy : 0 < y) :
    (Function.support (fun s ↦ emission s y)).Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt y⁻¹
  apply (Set.finite_lt_nat N).subset
  intro s hs
  rw [Set.mem_ofPred_eq]
  by_contra! h
  have hpow : (s : ℝ) ≤ 2^s := by exact_mod_cast s.lt_two_pow_self.le
  have hh : (2 : ℝ)^s ≤ (height s : ℝ) := by exact_mod_cast pow_le_height s
  have hNs : N ≤ s := by simpa using h
  have hlarge : y⁻¹ < (height s : ℝ) := hN.trans_le ((by exact_mod_cast hNs : (N : ℝ) ≤ s).trans
    (hpow.trans hh))
  have hout : (height s : ℝ)⁻¹ < y := (inv_lt_comm₀ (by exact_mod_cast height_pos s) hy).mpr hlarge
  exact hs (by simp [emission, not_le.mpr hout])

/-- The mixture likelihood density is finite at every positive observation. -/
private theorem tsum_prior_emission_ne_top_of_pos {y : ℝ} (hy : 0 < y) :
    ∑' s, prior s * (emission s y : ℝ≥0∞) ≠ ∞ := by
  classical
  let S := (finite_support_emission_of_pos hy).toFinset
  rw [tsum_eq_sum (s := S) (fun s hs ↦ by
    have hz : emission s y = 0 := by simpa [S, Function.mem_support] using hs
    simp [hz])]
  apply ENNReal.sum_ne_top.mpr
  intro i _
  rw [prior_apply]
  finiteness

/-- Countably many nested uniform emission laws with a geometric initial distribution.
The hidden state stays fixed; its transitions do not affect the time-zero likelihood. -/
noncomputable def model : HMM ℕ ℝ where
  init := prior
  trans := PMF.pure
  ref := volume.restrict (Icc 0 1)
  dens := emission
  measurable_dens := measurable_emission
  lintegral_dens := lintegral_emission

/-- The initial law of the countable example is the geometric prior. -/
@[simp] theorem model_init_apply (s : ℕ) : model.init s = (2⁻¹ : ℝ≥0∞) ^ (s + 1) := (rfl)

/-- The original model keeps the hidden state fixed. -/
@[simp] theorem model_trans (s : ℕ) : model.trans s = PMF.pure s := (rfl)

/-- The reference measure is Lebesgue measure on the unit interval. -/
@[simp] theorem model_ref : model.ref = volume.restrict (Icc (0 : ℝ) 1) := (rfl)

/-- The conditional density is the uniform interval density of the hidden state. -/
@[simp] theorem model_dens (s : ℕ) (y : ℝ) : model.dens s y = emission s y := (rfl)

private theorem emission_of_neg (s : ℕ) {y : ℝ} (hy : y < 0) : emission s y = 0 := by
  simp [emission, hy.not_ge]

/-- A negative observation is outside every emission interval. -/
private theorem likelihood_zero_of_neg {y : ℕ → ℝ} (hy : y 0 < 0) : model.likelihood y 0 = 0 := by
  simp [HMM.likelihood_def, model, emission_of_neg _ hy]

/-- At observation zero each individual state's forward weight is finite and approaches one. -/
theorem forward_at_zero (s : ℕ) :
    model.forward (fun _ ↦ 0) 0 s = 1 - (2⁻¹ : ℝ≥0∞) ^ (s + 1) :=
  by simpa only [HMM.forward_zero, model] using prior_mul_emission_zero s

/-- The first observation has infinite likelihood precisely at the common endpoint zero. -/
theorem likelihood_eq_top_iff (y : ℕ → ℝ) : model.likelihood y 0 = ∞ ↔ y 0 = 0 := by
  constructor
  · intro ht
    rcases lt_trichotomy (y 0) 0 with h | h | h
    · rw [likelihood_zero_of_neg h] at ht
      exact (ENNReal.zero_ne_top ht).elim
    · exact h
    · apply (tsum_prior_emission_ne_top_of_pos h).elim
      simpa only [HMM.likelihood_def, HMM.forward_zero, model] using ht
  · intro h
    simpa only [HMM.likelihood_def, HMM.forward_zero, model, h] using tsum_prior_emission_zero

/-- The exceptional observations form a null set for the model's reference measure. -/
theorem ref_setOf_likelihood_eq_top_eq_zero :
    model.ref {v : ℝ | model.likelihood (fun _ ↦ v) 0 = ∞} = 0 := by
  simp only [likelihood_eq_top_iff]
  simp only [model, Set.ofPred_eq_eq_singleton]
  exact measure_singleton _

end TauCeti.Examples.HMMInfiniteLikelihood
