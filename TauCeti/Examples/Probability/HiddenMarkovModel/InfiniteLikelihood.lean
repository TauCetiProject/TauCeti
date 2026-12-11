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

For a transition that redraws the geometric state at every time, the observation pair
`(0, 1/2)` gives normalized forward weights zero from the geometric initial law and a point mass
from the point initial law. This realizes the infinite-likelihood check for filter forgetting.

A second fixed model has two histories with the same zero filter and infinite likelihood. The
same next observation yields different normalized state weights, both with positive finite
likelihood. This is a pointwise statement about the specified densities at exceptional records.
-/

public section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Examples.HMMInfiniteLikelihood

/-- The state with index n has probability 2⁻⁽ⁿ⁺¹⁾. -/
private noncomputable def prior : PMF ℕ :=
  ⟨fun s ↦ (2⁻¹ : ℝ≥0∞) ^ (s + 1), by
    apply CompleteLattice.summable.hasSum_iff.mpr
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

@[local simp] private theorem prior_apply (s : ℕ) : prior s = (2⁻¹ : ℝ≥0∞) ^ (s + 1) := rfl

/-- Height of the emission density in hidden state s. -/
private def height (s : ℕ) : ℝ≥0 := 2 ^ (s + 1) - 1

private theorem one_le_height (s : ℕ) : 1 ≤ height s := by
  have h : (2 : ℝ≥0) ≤ 2 ^ (s + 1) := le_self_pow (by norm_num) (by omega)
  unfold height
  rw [le_tsub_iff_left ((by norm_num : (1 : ℝ≥0) ≤ 2).trans h)]
  simpa only [one_add_one_eq_two] using h

private theorem height_pos (s : ℕ) : 0 < height s := zero_lt_one.trans_le (one_le_height s)

/-- Uniform emission on the closed interval of reciprocal length. -/
private noncomputable def emission (s : ℕ) (y : ℝ) : ℝ≥0 :=
  (Icc (0 : ℝ) (height s : ℝ)⁻¹).indicator (fun _ ↦ height s) y

private theorem measurable_emission (s : ℕ) : Measurable (emission s) :=
  measurable_const.indicator measurableSet_Icc

/-- Each conditional emission integrates to one under the common reference measure. -/
private theorem lintegral_emission (s : ℕ) :
    ∫⁻ y, (emission s y : ℝ≥0∞) ∂volume.restrict (Icc (0 : ℝ) 1) = 1 := by
  have hsub : Icc (0 : ℝ) (height s : ℝ)⁻¹ ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc_right ((inv_le_one₀ (by exact_mod_cast height_pos s)).2
      (by exact_mod_cast one_le_height s))
  have he (y : ℝ) : (emission s y : ℝ≥0∞) =
      (Icc (0 : ℝ) (height s : ℝ)⁻¹).indicator (fun _ ↦ (height s : ℝ≥0∞)) y := by
    by_cases h : y ∈ Icc (0 : ℝ) (height s : ℝ)⁻¹ <;> simp [emission, h]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict_of_subset hsub,
    setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_inv_of_pos (by
      exact_mod_cast height_pos s)]
  rw [ENNReal.ofReal_coe_nnreal]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast (height_pos s).ne') ENNReal.coe_ne_top

private theorem pow_le_height (s : ℕ) : (2 : ℝ≥0)^s ≤ height s := by
  have h : (1 : ℝ≥0) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  unfold height
  rw [pow_succ, mul_two, le_tsub_iff_left (h.trans (le_add_of_nonneg_right zero_le))]
  gcongr

private theorem emission_zero (s : ℕ) : emission s 0 = height s := by simp [emission]

/-- Exact contribution of the hidden state at the shared endpoint. -/
private theorem prior_mul_emission_zero (s : ℕ) :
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

/-- Every strictly positive observation lies in only finitely many emission intervals. -/
private theorem finite_support_emission_of_pos {y : ℝ} (hy : 0 < y) :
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
theorem measure_likelihood_eq_top : model.ref {v : ℝ | model.likelihood (fun _ ↦ v) 0 = ∞} = 0 := by
  simp only [likelihood_eq_top_iff]
  simp only [model, Set.ofPred_eq_eq_singleton]
  exact measure_singleton _

/-- A model whose hidden state is redrawn from the same geometric law after each observation. -/
noncomputable def resetModel (π : PMF ℕ) : HMM ℕ ℝ :=
  { model with init := π, trans := fun _ ↦ model.init }

private theorem height_zero : height 0 = 1 := by
  apply NNReal.eq
  norm_num [height, NNReal.coe_sub]

private theorem emission_half_zero : emission 0 (1 / 2) = 1 := by
  norm_num [emission, height_zero]

private theorem height_one : height 1 = 3 := by
  apply NNReal.eq
  norm_num [height, NNReal.coe_sub]

private theorem height_mono : Monotone height := fun _ _ h ↦
  tsub_le_tsub_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ h)) _

private theorem emission_inv_eq_zero {s : ℕ} {a : ℝ} (ha : 0 < a) (hh : a < height s) :
    emission s (1 / a) = 0 := by
  have hlt : (height s : ℝ)⁻¹ < 1 / a := by
    rw [← one_div, div_lt_div_iff₀ (ha.trans hh) ha]
    simpa using hh
  have hout : (1 / a : ℝ) ∉ Icc 0 (height s : ℝ)⁻¹ := fun h ↦ (not_le.mpr hlt) h.2
  exact Set.indicator_of_notMem hout _

private theorem emission_half_succ (s : ℕ) : emission (s + 1) (1 / 2) = 0 := by
  have h := height_mono (show 1 ≤ s + 1 by omega)
  rw [height_one] at h
  exact emission_inv_eq_zero (by norm_num)
    ((by norm_num : (2 : ℝ) < 3).trans_le (by exact_mod_cast h))

private theorem reset_forward_one (π : PMF ℕ) (y : ℕ → ℝ) (s : ℕ) :
    (resetModel π).forward y 1 s =
      (resetModel π).likelihood y 0 * prior s * emission s (y 1) := by
  simp only [HMM.forward_succ, resetModel, model, HMM.likelihood_def, ENNReal.tsum_mul_right]

/-- In the infinite-likelihood example, perfect transition mixing does not erase the difference
between a geometric prior and a point prior at an exceptional observation. After observing
`(0, 1/2)`, the normalized forward weights are respectively zero and the point mass at zero. -/
theorem reset_normalized_forward (y : ℕ → ℝ) (h₀ : y 0 = 0) (h₁ : y 1 = 1 / 2) :
    let M := resetModel model.init
    let M' := resetModel (PMF.pure 0)
    M.likelihood y 0 = ∞ ∧ M'.likelihood y 0 = 1 ∧
      (∀ s, M.forward y 1 s / M.likelihood y 1 = 0) ∧
      (∀ s, M'.forward y 1 s / M'.likelihood y 1 = PMF.pure 0 s) := by
  intro M M'
  have hinf : M.likelihood y 0 = ∞ := by
    simpa only [M, resetModel, HMM.likelihood_def, HMM.forward_zero] using
      (likelihood_eq_top_iff y).2 h₀
  have hone : M'.likelihood y 0 = 1 := by
    simp [M', resetModel, HMM.likelihood_def, HMM.forward_zero, model, h₀, emission_zero,
      PMF.pure_apply, height_zero]
  have hg : M.forward y 1 0 = ∞ := by
    rw [reset_forward_one, hinf, h₁, emission_half_zero, prior_apply]
    simp
  have hg' : M.likelihood y 1 = ∞ :=
    top_unique (hg ▸ M.forward_le_likelihood y 1 0)
  have hp : M'.forward y 1 0 = 2⁻¹ := by
    rw [reset_forward_one, hone, h₁, emission_half_zero, prior_apply]
    simp
  have hz (s : ℕ) : M'.forward y 1 (s + 1) = 0 := by
    rw [reset_forward_one, h₁, emission_half_succ]
    simp
  have hp' : M'.likelihood y 1 = 2⁻¹ := by
    rw [HMM.likelihood_def, tsum_eq_single 0 (fun s hs ↦ ?_), hp]
    cases s with
    | zero => exact (hs rfl).elim
    | succ k => exact hz k
  refine ⟨hinf, hone, fun s ↦ by simp [hg'], ?_⟩
  intro s
  cases s with
  | zero => rw [hp, hp', ENNReal.div_self (by norm_num) (by finiteness)]; simp
  | succ s => rw [hz]; simp [PMF.pure_apply]

/-- The two normalized forward vectors are at ℓ¹ distance one, despite identical transition
rows. Thus the unit-mixing forgetting estimate needs its finite initial likelihood hypothesis. -/
theorem reset_normalized_forward_distance (y : ℕ → ℝ) (h₀ : y 0 = 0) (h₁ : y 1 = 1 / 2) :
    let M := resetModel model.init
    let M' := resetModel (PMF.pure 0)
    ∑' s, |(M.forward y 1 s / M.likelihood y 1).toReal -
        (M'.forward y 1 s / M'.likelihood y 1).toReal| = 1 := by
  intro M M'
  obtain ⟨_, _, h, h'⟩ := reset_normalized_forward y h₀ h₁
  calc
    _ = ∑' s : ℕ, ((PMF.pure 0 : PMF ℕ) s).toReal := tsum_congr fun s ↦ by
      rw [h, h']
      simp
    _ = 1 := by
      rw [tsum_eq_single 0 (fun s hs ↦ by simp [PMF.pure_apply, hs])]
      simp

/-! ### Loss of information at an infinite likelihood -/

/-- A fixed frozen-state model with an additional exceptional observation at one. Changing the
finite density values at that singleton preserves normalization of every emission law. -/
noncomputable def exceptionalModel : HMM ℕ ℝ :=
  { model with
    dens := fun s v ↦ if v = 1 then emission s 0 + 1 else emission s v
    measurable_dens := fun s ↦ Measurable.ite (measurableSet_singleton 1)
      measurable_const (measurable_emission s)
    lintegral_dens := fun s ↦ (lintegral_congr_ae (by
      filter_upwards [show ∀ᵐ v : ℝ ∂volume.restrict (Icc (0 : ℝ) 1), v ≠ 1 from
        ae_iff.mpr (by simp)] with v hv
      simp [hv])).trans (lintegral_emission s) }

private noncomputable def record (b : Bool) (t : ℕ) : ℝ :=
  if t = 0 then (if b then 1 else 0) else 1 / 4

private theorem record_likelihood_zero (b : Bool) :
    exceptionalModel.likelihood (record b) 0 = ∞ := by
  apply top_unique
  rw [← tsum_prior_emission_zero, HMM.likelihood_def]
  apply tsum_le_tsum
  intro s
  cases b
  · simp [HMM.forward_zero, exceptionalModel, model, record]
  · simpa [HMM.forward_zero, exceptionalModel, model, record] using
      (mul_le_mul_right (le_self_add : (emission s 0 : ℝ≥0∞) ≤ emission s 0 + 1) (prior s))

private theorem record_forward_one (b : Bool) (s : ℕ) : exceptionalModel.forward (record b) 1 s =
    prior s * (if b then (emission s 0 : ℝ≥0∞) + 1 else emission s 0) * emission s (1 / 4) := by
  rw [HMM.forward_succ, tsum_eq_single s]
  · cases b <;> norm_num [HMM.forward_zero, exceptionalModel, model, record, PMF.pure_apply]
  · intro j hj
    simp [exceptionalModel, model, PMF.pure_apply, Ne.symm hj]

private theorem emission_quarter_tail (s : ℕ) : emission (s + 2) (1 / 4) = 0 := by
  have h := height_mono (show 2 ≤ s + 2 by omega)
  have he : height 2 = 7 := by apply NNReal.eq; norm_num [height, NNReal.coe_sub]
  rw [he] at h
  exact emission_inv_eq_zero (by norm_num)
    ((by norm_num : (4 : ℝ) < 7).trans_le (by exact_mod_cast h))

private theorem record_likelihood_one (b : Bool) : exceptionalModel.likelihood (record b) 1 =
    exceptionalModel.forward (record b) 1 0 + exceptionalModel.forward (record b) 1 1 := by
  rw [HMM.likelihood_def, tsum_eq_sum (s := {0, 1})]
  · simp
  · intro s hs
    obtain _ | _ | s := s
    · simp at hs
    · simp at hs
    · rw [record_forward_one, emission_quarter_tail, ENNReal.coe_zero, mul_zero]

private theorem emission_quarter_zero : emission 0 (1 / 4) = 1 := by
  norm_num [emission, height_zero]

private theorem emission_quarter_one : emission 1 (1 / 4) = 3 := by
  norm_num [emission, height_one]

private theorem record_likelihood_one_toReal (b : Bool) :
    (exceptionalModel.likelihood (record b) 1).toReal = if b then 4 else 11 / 4 := by
  rw [record_likelihood_one, record_forward_one, record_forward_one]
  cases b <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    rw [ENNReal.toReal_add (by rw [prior_apply]; finiteness) (by rw [prior_apply]; finiteness)] <;>
    norm_num [emission_zero, emission_quarter_one, emission_quarter_zero, height_zero, height_one,
      prior_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow]

private theorem record_normalized_zero_toReal (b : Bool) :
    (exceptionalModel.forward (record b) 1 0 / exceptionalModel.likelihood (record b) 1).toReal =
      if b then 1 / 4 else 2 / 11 := by
  rw [ENNReal.toReal_div, record_likelihood_one_toReal, record_forward_one]
  cases b <;> norm_num [prior_apply, emission_zero, height_zero,
    emission_quarter_zero, ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- Even for a fixed model, the previous normalized filter, its likelihood, and the next
observation do not determine the new posterior following an infinite likelihood. The two
records have positive finite next likelihoods and both normalized vectors have mass one. -/
theorem not_exists_normalized_forward_update :
    ¬ ∃ U : (ℕ → ℝ≥0∞) → ℝ≥0∞ → ℝ → ℝ≥0∞, ∀ y : ℕ → ℝ,
        exceptionalModel.likelihood y 1 ≠ 0 → exceptionalModel.likelihood y 1 ≠ ∞ →
        U (fun s ↦ exceptionalModel.forward y 0 s / exceptionalModel.likelihood y 0)
            (exceptionalModel.likelihood y 0) (y 1) =
          exceptionalModel.forward y 1 0 / exceptionalModel.likelihood y 1 := by
  rintro ⟨U, hU⟩
  have he (b : Bool) : (U (fun _ ↦ 0) ∞ (1 / 4)).toReal = if b then 1 / 4 else 2 / 11 := by
    have hp : 0 < (exceptionalModel.likelihood (record b) 1).toReal := by
      rw [record_likelihood_one_toReal]
      cases b <;> norm_num
    obtain ⟨h₀, ht⟩ := ENNReal.toReal_pos_iff.mp hp
    have hstep := hU (record b) h₀.ne' ht.ne
    have hobs : record b 1 = 1 / 4 := by simp [record]
    rw [record_likelihood_zero, hobs] at hstep
    simp only [ENNReal.div_top] at hstep
    exact (congrArg ENNReal.toReal hstep).trans (record_normalized_zero_toReal b)
  have hcontra := (he false).symm.trans (he true)
  norm_num at hcontra

end TauCeti.Examples.HMMInfiniteLikelihood
