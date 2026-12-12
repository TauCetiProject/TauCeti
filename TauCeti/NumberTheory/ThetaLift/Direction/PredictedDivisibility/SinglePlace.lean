/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.Direction.PredictedDivisibility

/-!
# Predicted divisibility for height-one columns at a single place

Suppose a diagram consists of `m` height-one columns at a single place `t`. At `p ≠ d`, each
positive partner exponent `e` that moves `t` contributes `m / p^e` to the predicted divisibility.
An exponent that fixes `t` contributes zero.
-/

public section

open Finset

namespace TauCeti

open ComplexMultiplication

variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ]
  {d p : ℕ} [Fact d.Prime] (height : ι → ℕ) (t : τ) (m : ℕ) (partner : ℕ → τ → τ)

/-- With `m` height-one columns at `t` and no other columns, only the exponents moving `t`
contribute to the predicted divisibility at an unramified prime. -/
theorem predictedDivisibility_single_none (hpd : p ≠ d) :
    predictedDivisibility d p height (Pi.single t (fun i ↦ i.elim m fun _ ↦ 0)) partner =
      ∑' e : positivePartnerExponents d p,
        if partner e t = t then 0 else (m : ℝ) / p ^ (e : ℕ) := by
  rw [predictedDivisibility_def, ite_eq_right hpd, sub_zero, piPrimeValuation_of_ne hpd, one_mul]
  refine tsum_congr fun e ↦ ?_
  rw [sum_eq_single t]
  · by_cases h : partner e t = t
    · have he := (mem_positivePartnerExponents_iff.mp e.property).1
      have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (one_lt_of_mem_partnerExponents he).le
      have hm : (m : ℝ) / p ^ (e : ℕ) ≤ m := div_le_self (by positivity) (one_le_pow₀ hp)
      simp [h, posPart_def, max_eq_right (sub_nonpos.mpr hm)]
    · have hm : 0 ≤ (m : ℝ) / p ^ (e : ℕ) := by positivity
      simp [h, posPart_def, max_eq_left hm]
  · intro s _ hs
    by_cases h : partner e s = t <;> simp [hs, h]
  · simp

/-- If no positive partner exponent fixes the supporting place, every height-one column
contributes the full `γ_p`. -/
theorem predictedDivisibility_single_none_of_forall_ne (hpd : p ≠ d)
    (h : ∀ e ∈ positivePartnerExponents d p, partner e t ≠ t) :
    predictedDivisibility d p height (Pi.single t (fun i ↦ i.elim m fun _ ↦ 0)) partner =
      m * gammaPrime d p := by
  rw [predictedDivisibility_single_none height t m partner hpd]
  have hsum := hasSum_div_pow_positivePartnerExponents (d := d) (p := p) (m : ℝ)
  rw [piPrimeValuation_of_ne hpd, div_one] at hsum
  exact (tsum_congr fun e ↦ ite_eq_right (h _ e.property)).trans hsum.tsum_eq

/-- If every positive partner exponent fixes the supporting place, the predicted divisibility
vanishes. -/
theorem predictedDivisibility_single_none_of_forall_eq (hpd : p ≠ d)
    (h : ∀ e ∈ positivePartnerExponents d p, partner e t = t) :
    predictedDivisibility d p height (Pi.single t (fun i ↦ i.elim m fun _ ↦ 0)) partner = 0 := by
  rw [predictedDivisibility_single_none height t m partner hpd]
  exact (tsum_congr fun e ↦ ite_eq_left (h _ e.property)).trans tsum_zero

end TauCeti
