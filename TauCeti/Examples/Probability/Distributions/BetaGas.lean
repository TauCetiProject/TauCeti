/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Distributions.BetaGas.Normalizability
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Basic
import TauCeti.Probability.Distributions.BetaGas.PartitionFunction
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.MeasureTheory.Integral.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Beta-gas normalizability tests

Smoke tests for logarithmic growth, the zero-density fallback, the Gaussian and Hermite
specializations, and the two-particle normalization.
-/

namespace TauCeti.Probability

open _root_.MeasureTheory _root_.Real

variable {n : ℕ} {β β' : ℝ} {V : ℝ → ℝ}
variable (hβ : 0 < β) (hβ' : 1 < β') (hββ' : β ≤ β') (hV : LowerSemicontinuous V)
variable (hliminf :
  ((2 * β' / β : ℝ) : EReal) <
    Filter.liminf (fun x : ℝ => ((V x / log |x| : ℝ) : EReal))
      (Filter.comap (fun x : ℝ => |x|) Filter.atTop))

example : ∀ᶠ x in Filter.comap (fun x : ℝ => |x|) Filter.atTop,
    (-1 : ℝ) < (3 * |x| ^ (1 : ℝ)) / log |x| :=
  (TauCeti.Real.tendsto_const_mul_abs_rpow_div_log_abs_atTop
    (c := 3) (r := 1) (by norm_num) (by norm_num)).eventually_gt_atTop (-1)

example : Integrable (fun x : ℝ => (1 + |x|) ^ (-2 : ℝ) * exp (-0 * (0 : ℝ))) :=
  TauCeti.integrable_one_add_abs_rpow_mul_exp_neg_of_log_growth
    (p := -2) (a := 0) (c := 0) (V := fun _ => 0)
    (by norm_num) (by norm_num)
    (by
      have h : Continuous (fun x : ℝ => (1 + |x|) ^ (-2 : ℝ) * exp (-0 * (0 : ℝ))) := by
        have hbase : Continuous (fun x : ℝ => 1 + |x|) := by fun_prop
        exact (hbase.rpow_const (fun x => Or.inl (by positivity))).mul continuous_const
      exact h.locallyIntegrable)
    (by filter_upwards with x; norm_num)

example : Integrable (fun x : ℝ => (1 + |x|) ^ (-3 : ℝ) * exp (-1 * (0 : ℝ))) :=
  TauCeti.integrable_one_add_abs_rpow_mul_exp_neg_of_log_growth
    (p := -3) (a := 1) (c := -1) (V := fun _ => 0)
    (by norm_num) (by norm_num) (by
      have h : Continuous (fun x : ℝ => (1 + |x|) ^ (-3 : ℝ) * exp (-1 * (0 : ℝ))) := by
        have hbase : Continuous (fun x : ℝ => 1 + |x|) := by fun_prop
        exact (hbase.rpow_const (fun x => Or.inl (by positivity))).mul continuous_const
      exact h.locallyIntegrable) (by
      filter_upwards [Filter.tendsto_comap.eventually (Filter.eventually_ge_atTop (1 : ℝ))]
        with x hx
      have h := Real.log_nonneg hx
      linarith)

example {V : ℝ → ℝ} (hV : Measurable V)
    (hloc : LocallyIntegrable (fun x : ℝ => exp (-V x)) volume)
    (hRatio : ∀ᶠ x in Filter.comap (fun x : ℝ => |x|) Filter.atTop,
      (3 / 2 : ℝ) ≤ V x / log |x|) :
    Integrable (betaGasWeight 1 2 V) (volume : Measure (Fin 1 → ℝ)) :=
  integrable_betaGasWeight_of_exponent_lt_neg_one_of_eventually_le_div_log 1 (β := 2)
    (by norm_num) hV (by simpa using hloc) (by norm_num) hRatio

example (hint : Integrable (betaGasWeight n β V)
    (volume : Measure (Fin n → ℝ))) :
    0 < betaGasPartitionFunction n β V :=
  betaGasPartitionFunction_pos_of_integrable n β V hint

example : (0 < betaGasPartitionFunction n β V) ↔
    Integrable (betaGasWeight n β V) (volume : Measure (Fin n → ℝ)) :=
  betaGasPartitionFunction_pos_iff n β V

example : IsProbabilityMeasure (betaGasMeasure n β V) ↔
    Integrable (betaGasWeight n β V) (volume : Measure (Fin n → ℝ)) :=
  isProbabilityMeasure_betaGasMeasure_iff n β V

example (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    (hint : ¬ Integrable (betaGasWeight n β V) (volume : Measure (Fin n → ℝ)))
    (x : Fin n → ℝ) : betaGasPDFReal n β V x = 0 := by
  simp [betaGasPDFReal_eq_zero_of_not_integrable n β V hint]

example (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    (hint : ¬ Integrable (betaGasWeight n β V) (volume : Measure (Fin n → ℝ))) :
    betaGasPartitionFunction n β V = 0 :=
  betaGasPartitionFunction_eq_zero_of_not_integrable n β V hint

example (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    (hint : ¬ Integrable (betaGasWeight n β V) (volume : Measure (Fin n → ℝ))) :
    betaGasMeasure n β V = 0 := by
  exact betaGasMeasure_eq_zero_of_not_integrable n β V hint

example (n : ℕ) (β : ℝ) (V : ℝ → ℝ) :
    IsFiniteMeasure (betaGasMeasure n β V) := inferInstance

example (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    betaGasWeight n β V (x ∘ σ) = betaGasWeight n β V x ∧
      betaGasPDFReal n β V (x ∘ σ) = betaGasPDFReal n β V x := by
  simp

example (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → ℝ => x ∘ σ)
      (betaGasMeasure n β V) (betaGasMeasure n β V) :=
  measurePreserving_comp_perm_betaGasMeasure n β V σ

example (V : ℝ → ℝ) :
    betaGasWeight 2 (-1) V (fun _ => 0) = 0 := by
  apply (betaGasWeight_eq_zero_iff 2 (by norm_num) V).2
  intro h
  have : (0 : Fin 2) = 1 := h rfl
  norm_num at this

example (V : ℝ → ℝ) :
    betaGasWeight 2 0 V (fun _ => 0) = 1 := by
  simp

example (β : ℝ) (V : ℝ → ℝ) (x : Fin 0 → ℝ) :
    betaGasWeight 0 β V x = 1 := by
  simp

example (n : ℕ) (β : ℝ) : Measurable (betaGasPDFReal n β (fun t => t ^ 2 / 2)) := by
  fun_prop

example (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Continuous (betaGasPDFReal n β (fun t => t ^ 2 / 2)) := by
  fun_prop

example : Integrable (betaGasWeight n β V)
    (volume : Measure (Fin n → ℝ)) :=
  integrable_betaGasWeight_of_lt_liminf_div_log n hβ hβ' hββ' hV hliminf

example : 0 < betaGasPartitionFunction n β V :=
  betaGasPartitionFunction_pos_of_lt_liminf_div_log n hβ hβ' hββ' hV hliminf

example : IsProbabilityMeasure (betaGasMeasure n β V) :=
  isProbabilityMeasure_betaGasMeasure_of_lt_liminf_div_log n hβ hβ' hββ' hV hliminf

example : (∫ x, betaGasPDFReal n β V x
    ∂(volume : Measure (Fin n → ℝ))) = 1 :=
  integral_betaGasPDFReal_eq_one n β V
    (betaGasPartitionFunction_pos_of_lt_liminf_div_log n hβ hβ' hββ' hV hliminf)

example (n : ℕ) (β : ℝ) (x : Fin n → ℝ) :
    betaGasWeight n β (fun t => t ^ 2 / 2) x = hermiteBetaWeight β n x :=
  betaGasWeight_quadratic_eq_hermite n β x

example (n : ℕ) (β : ℝ) (x : Fin n → ℝ) :
    betaGasPDFReal n β (fun t => t ^ 2 / 2) x = hermiteBetaPDFReal β n x :=
  betaGasPDFReal_quadratic_eq_hermite n β x

example : IsProbabilityMeasure (betaGasMeasure 0 β (fun t => t ^ 2 / 2)) := by
  rw [betaGasMeasure_quadratic_eq_hermite]
  exact isProbabilityMeasure_hermiteBetaEnsemble hβ 0

example : IsProbabilityMeasure (betaGasMeasure n β (fun t => t ^ 2 / 2)) := by
  rw [betaGasMeasure_quadratic_eq_hermite]
  exact isProbabilityMeasure_hermiteBetaEnsemble hβ n

example : betaGasMeasure 0 0 (fun t => t ^ 2 / 2) = hermiteBetaEnsemble 0 0 :=
  betaGasMeasure_quadratic_eq_hermite 0 0

example : Integrable (betaGasWeight n β (fun t => t ^ 2 / 2))
    (volume : Measure (Fin n → ℝ)) := by
  let β' : ℝ := max β 2
  have hβ' : 1 < β' := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hββ' : β ≤ β' := le_max_left _ _
  have hlimit : Filter.Tendsto (fun x : ℝ => (x ^ 2 / 2) / log |x|)
      (Filter.comap (fun x : ℝ => |x|) Filter.atTop) Filter.atTop := by
    convert TauCeti.Real.tendsto_const_mul_abs_rpow_div_log_abs_atTop
      (c := 1 / 2) (r := 2) (by norm_num) (by norm_num) using 1
    funext x
    simp only [Real.rpow_two, sq_abs]
    ring
  have hRatio := hlimit.eventually_gt_atTop (2 * β' / β)
  apply integrable_betaGasWeight_of_eventually_le_div_log n hβ hβ' hββ'
    (by fun_prop : Continuous fun t : ℝ => t ^ 2 / 2).lowerSemicontinuous
  filter_upwards [hRatio] with x hx
  exact hx.le

example (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    Integrable (betaGasWeight n β (fun t => t ^ 2 / 2))
      (volume : Measure (Fin n → ℝ)) :=
  integrable_betaGasWeight_quadratic n hβ

example (n : ℕ) : Integrable (hermiteBetaPDFReal (-1) n) :=
  integrable_hermiteBetaPDFReal (-1) n

example : ¬ Integrable (fun x : ℝ => |x| ^ (-1 : ℝ) * exp (-1 * x ^ 2)) := by
  intro h
  have hparams := TauCeti.integrable_abs_rpow_mul_exp_neg_mul_sq_iff.mp h
  norm_num at hparams

example : ¬ Integrable (fun x : ℝ => |x| ^ (0 : ℝ) * exp (-0 * x ^ 2)) := by
  intro h
  have hparams := TauCeti.integrable_abs_rpow_mul_exp_neg_mul_sq_iff.mp h
  norm_num at hparams

example : hermiteBetaPartition 1 2 = 4 * sqrt π := by
  rw [← betaGasPartitionFunction_quadratic_eq_hermite]
  rw [betaGasPartitionFunction_two_quadratic_eq (by norm_num : (0 : ℝ) < 1)]
  norm_num [Real.Gamma_one, Real.rpow_natCast]

example : hermiteBetaPartition 2 2 = π := by
  rw [← betaGasPartitionFunction_quadratic_eq_hermite,
    betaGasPartitionFunction_two_quadratic_eq (by norm_num : (0 : ℝ) < 2)]
  norm_num [Real.rpow_natCast, Real.rpow_neg, Real.Gamma_three_halves]
  calc
    _ = sqrt π * sqrt π := by ring
    _ = π := Real.mul_self_sqrt Real.pi_pos.le

end TauCeti.Probability
