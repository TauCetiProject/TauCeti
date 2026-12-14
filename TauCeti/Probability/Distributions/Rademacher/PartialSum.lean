/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Moment
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Normed.Module.RademacherSum.Levy

/-!
# Moments of maximal partial Rademacher sums

Lévy's reflection inequality bounds the Lᵖ seminorm of the largest partial signed sum by
`2^(1/p)` times the seminorm of the full signed sum. The partial sums are represented as a
vector with its supremum norm, including the empty index case.

## References

* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, §4.1.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal

namespace TauCeti

/-- Lévy's maximal inequality in moment form, for every positive finite exponent.
The output vector lists the nonempty initial partial sums. -/
theorem eLpNorm_partial_sum_units_smul_le {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p) (x : Fin n → E) :
    eLpNorm (fun ε : Fin n → ℤˣ ↦ fun k : Fin n ↦ ∑ j ∈ Iic k, ε j • x j)
        (.ofReal p) (uniformOn univ) ≤
      (2 : ℝ≥0∞) ^ (1 / p) * ENNReal.ofReal (rademacherMoment p x) := by
  let μ : Measure (Fin n → ℤˣ) := uniformOn univ
  let M (ε : Fin n → ℤˣ) : Fin n → E := fun k ↦ ∑ j ∈ Iic k, ε j • x j
  let S (ε : Fin n → ℤˣ) : E := ∑ j, ε j • x j
  have htail (t : ℝ) (ht : 0 ≤ t) : μ {ε | t < ‖M ε‖} ≤ 2 * μ {ε | t < ‖S ε‖} := by
    have heq : {ε | t < ‖M ε‖} = {ε | ∃ k : Fin n, t < ‖∑ j ∈ Iic k, ε j • x j‖} := by
      ext ε
      simp only [mem_ofPred_eq, ← not_le, pi_norm_le_iff_of_nonneg ht, not_forall, M]
    rw [heq]
    simp only [μ, uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _),
      Set.Finite.toFinset_eq_toFinset, ← mul_div_assoc]
    gcongr
    have hN := ncard_exists_lt_norm_sum_Iic_le x t
    simp only [Set.ncard_eq_toFinset_card'] at hN
    dsimp only [S]
    exact_mod_cast hN
  have hpow : (∫⁻ ε, ‖M ε‖ₑ ^ p ∂μ) ≤ 2 * ∫⁻ ε, ‖S ε‖ₑ ^ p ∂μ := by
    simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    rw [lintegral_eq_lintegral_meas_lt μ (.of_forall fun _ ↦ by positivity) .of_discrete,
      lintegral_eq_lintegral_meas_lt μ (.of_forall fun _ ↦ by positivity) .of_discrete,
      ← lintegral_const_mul' _ _ (by finiteness)]
    apply setLIntegral_mono' measurableSet_Ioi
    intro t ht
    have ht : 0 < t := ht
    have heq (a : ℝ) (ha : 0 ≤ a) : t < a ^ p ↔ t ^ (1 / p) < a := by
      rw [← Real.rpow_lt_rpow_iff (by positivity : 0 ≤ t ^ (1 / p)) ha hp,
        ← Real.rpow_mul ht.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    simp_rw [heq _ (norm_nonneg _)]
    exact htail _ (by positivity)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) (by finiteness) .of_discrete,
    ENNReal.toReal_ofReal hp.le]
  calc
    _ ≤ (2 * ∫⁻ ε, ‖S ε‖ₑ ^ p ∂μ) ^ (1 / p) := ENNReal.rpow_le_rpow hpow (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      congr 1
      have he := eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment hp x
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) (by finiteness)
        .of_discrete, ENNReal.toReal_ofReal hp.le] at he
      exact he

end TauCeti
