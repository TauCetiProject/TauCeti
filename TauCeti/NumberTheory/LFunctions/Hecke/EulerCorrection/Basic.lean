/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Basic
public import TauCeti.NumberTheory.NumberField.Ideal.LogNorm
public import TauCeti.Analysis.SpecialFunctions.Pow.EulerFactor

/-!
# Zeros and logarithmic derivatives of imprimitive Hecke Euler corrections

The native finite correction `RayClassCharacter.eulerCorrection` can vanish only on
`Re s = 0`. On `Re s ≥ 1` its logarithmic derivative is bounded in norm by
`log N(𝔫₀)`, where `𝔫₀` is the finite part of the presentation modulus.
On `Re s ≥ σ > 0` the bound becomes `log N(𝔫₀) / (2 ^ σ - 1)`.
The bound is uniform in the field and character. It controls the error contributed
by deleted Euler factors in logarithmic-derivative zero-free-region arguments.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, Chapter 5.
-/

public section

open IsDedekindDomain Complex
open scoped NumberField

namespace TauCeti.GlobalNumberFields.RayClassCharacter

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- Every zero of the finite Euler correction lies on the imaginary axis. -/
theorem re_eq_zero_of_eulerCorrection_eq_zero (χ : RayClassCharacter 𝔪)
    (𝔫 : Modulus K) {s : ℂ} (hs : χ.eulerCorrection 𝔫 s = 0) : s.re = 0 := by
  classical
  rw [eulerCorrection_eq_prod_support] at hs
  obtain ⟨P, _, hP⟩ := Finset.prod_eq_zero_iff.mp hs
  have hane : χ.toMultiplicativeIdealWeight P.asIdeal ≠ 0 := by
    intro ha
    simp [ha] at hP
  have hgood : χ.toUnitaryIdealWeight.val.IsGood P.asIdeal := by
    apply (MultiplicativeIdealWeight.apply_ne_zero_iff_isGood _ _).mp
    simpa using hane
  have hnorm : ‖χ.toMultiplicativeIdealWeight P.asIdeal‖ = 1 := by
    simpa using χ.toUnitaryIdealWeight.norm_eq_one hgood
  have hz : 1 - χ.toMultiplicativeIdealWeight P.asIdeal *
      ((Ideal.absNorm P.asIdeal : ℝ) : ℂ) ^ (-s) = 0 := by simpa using hP
  exact re_eq_zero_of_one_sub_mul_ofReal_cpow_neg_eq_zero
    (one_lt_two.trans_le (TauCeti.two_le_absNorm_asIdeal_real P)) hnorm hz

/-- The finite Euler correction is nonzero off the imaginary axis. -/
theorem eulerCorrection_ne_zero (χ : RayClassCharacter 𝔪)
    (𝔫 : Modulus K) {s : ℂ} (hs : s.re ≠ 0) : χ.eulerCorrection 𝔫 s ≠ 0 :=
  fun hz ↦ hs (re_eq_zero_of_eulerCorrection_eq_zero χ 𝔫 hz)

/-- At a point where the Euler correction does not vanish, its logarithmic derivative is the
sum of its weighted local logarithmic derivatives. -/
theorem logDeriv_eulerCorrection (χ : RayClassCharacter 𝔪) (𝔫 : Modulus K)
    {s : ℂ} (hs : χ.eulerCorrection 𝔫 s ≠ 0) :
    logDeriv (χ.eulerCorrection 𝔫) s = ∑ P ∈ 𝔫.support,
      χ.toMultiplicativeIdealWeight P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s) *
        Complex.log (Ideal.absNorm P.asIdeal) /
          (1 - χ.toMultiplicativeIdealWeight P.asIdeal *
            (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) := by
  classical
  have heq : χ.eulerCorrection 𝔫 = fun z ↦ ∏ P ∈ 𝔫.support,
      (1 - χ.toMultiplicativeIdealWeight P.asIdeal *
        (Ideal.absNorm P.asIdeal : ℂ) ^ (-z)) := funext (eulerCorrection_eq_prod_support χ 𝔫)
  rw [heq, logDeriv_fun_prod]
  · exact Finset.sum_congr rfl fun P _ ↦ logDeriv_one_sub_mul_cpow_neg _ _
  · rw [eulerCorrection_eq_prod_support] at hs
    exact Finset.prod_ne_zero_iff.mp hs
  · intro P _
    exact ((differentiable_const 1).sub ((differentiable_const _).mul
      (differentiable_neg.const_cpow (.inl P.natCast_absNorm_ne_zero)))).differentiableAt

/-- The deleted Euler factors contribute a bounded logarithmic derivative on each
half-plane `Re s ≥ σ > 0`, uniformly in the character. -/
theorem norm_logDeriv_eulerCorrection_le_div (χ : RayClassCharacter 𝔪) (𝔫 : Modulus K)
    {σ : ℝ} (hσ : 0 < σ) {s : ℂ} (hs : σ ≤ s.re) :
    ‖logDeriv (χ.eulerCorrection 𝔫) s‖ ≤ Real.log (Ideal.absNorm 𝔫.finitePart) / (2 ^ σ - 1) := by
  classical
  rw [logDeriv_eulerCorrection χ 𝔫
    (eulerCorrection_ne_zero χ 𝔫 (hσ.trans_le hs).ne')]
  calc
    _ ≤ ∑ P ∈ 𝔫.support,
        ‖χ.toMultiplicativeIdealWeight P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s) *
          Complex.log (Ideal.absNorm P.asIdeal) /
            (1 - χ.toMultiplicativeIdealWeight P.asIdeal *
              (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))‖ := norm_sum_le _ _
    _ ≤ ∑ P ∈ 𝔫.support, Real.log (Ideal.absNorm P.asIdeal) / (2 ^ σ - 1) := by
      apply Finset.sum_le_sum
      intro P _
      rw [← logDeriv_one_sub_mul_cpow_neg]
      have h := norm_logDeriv_one_sub_mul_ofReal_cpow_neg_le_div one_lt_two
        (TauCeti.two_le_absNorm_asIdeal_real P)
        (by simpa using χ.toUnitaryIdealWeight.norm_le_one P.asIdeal) hσ hs
      simpa using h
    _ ≤ _ := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (sum_log_absNorm_le_log_absNorm 𝔫.finitePart_ne_bot
        𝔫.support fun P hP ↦ (Modulus.mem_support_iff 𝔫 P).mp hP)
        (sub_nonneg.mpr (Real.one_lt_rpow one_lt_two hσ).le)

/-- On real part at least one, the correction's logarithmic derivative is bounded by the
logarithmic norm of the presentation modulus, uniformly in the character. -/
theorem norm_logDeriv_eulerCorrection_le (χ : RayClassCharacter 𝔪) (𝔫 : Modulus K)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ‖logDeriv (χ.eulerCorrection 𝔫) s‖ ≤ Real.log (Ideal.absNorm 𝔫.finitePart) := by
  simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
    χ.norm_logDeriv_eulerCorrection_le_div 𝔫 zero_lt_one hs

end TauCeti.GlobalNumberFields.RayClassCharacter
