/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.ArithmeticFunction.Moebius

/-!
# Euler factors of the coprime Möbius series at two

For positive `q`, the Möbius series over indices coprime to `q` at exponent two is
`(6/π²) ∏_{p∣q} (1 - p⁻²)⁻¹`. The identity uses Mathlib's
`DirichletCharacter.LSeries.mul_mu_eq_one`, `DirichletCharacter.LFunction_eq_LSeries`,
`DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta`, and `riemannZeta_two`.
-/

public section

open scoped ArithmeticFunction.Moebius BigOperators

namespace TauCeti

/-- The real Möbius coefficient divided by the square of the index, restricted to indices
coprime to the modulus. -/
noncomputable abbrev coprimeMoebiusTerm (q d : ℕ) : ℝ :=
  if d.Coprime q then (μ d : ℝ) * (1 / (d : ℝ) ^ 2) else 0

/-- The coprime Möbius term is bounded in norm by the reciprocal square. -/
theorem norm_coprimeMoebiusTerm_le (q d : ℕ) :
    ‖coprimeMoebiusTerm q d‖ ≤ 1 / (d : ℝ) ^ 2 := by
  rw [Real.norm_eq_abs, coprimeMoebiusTerm]
  split_ifs
  · exact (ArithmeticFunction.abs_moebius_mul_le d _).trans_eq (abs_of_nonneg (by positivity))
  · rw [abs_zero]
    positivity

/-- The coprime Möbius terms form a summable real series. -/
theorem summable_coprimeMoebiusTerm (q : ℕ) : Summable (coprimeMoebiusTerm q) :=
  (Real.summable_one_div_nat_pow.mpr one_lt_two).of_norm_bounded (norm_coprimeMoebiusTerm_le q)

/-- At exponent two, the Möbius series over integers coprime to a positive modulus equals
`6 / π²` times the reciprocal Euler factors at primes dividing the modulus. -/
theorem tsum_coprime_moebius_div_sq (q : ℕ) (hq : 0 < q) :
    (∑' d : ℕ, coprimeMoebiusTerm q d) =
      (6 / Real.pi ^ 2) * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
  let : NeZero q := ⟨hq.ne'⟩
  have hre : 1 < (2 : ℂ).re := by norm_num
  have h := DirichletCharacter.LSeries.mul_mu_eq_one (1 : DirichletCharacter ℂ q) hre
  have hTriv := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q)
    (by norm_num : (2 : ℂ) ≠ 1)
  simp only [DirichletCharacter.LFunctionTrivChar, riemannZeta_two] at hTriv
  rw [← DirichletCharacter.LFunction_eq_LSeries _ hre, hTriv] at h
  have hsum : _root_.LSeries ((fun d : ℕ ↦ (1 : DirichletCharacter ℂ q) d) *
      (fun d ↦ (μ d : ℂ))) 2 =
      ((∑' d : ℕ, coprimeMoebiusTerm q d) : ℝ) := by
    rw [_root_.LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun d ↦ ?_
    rcases eq_or_ne d 0 with rfl | hd
    · simp [_root_.LSeries.term, coprimeMoebiusTerm]
    · by_cases hc : d.Coprime q
      · have hu := (ZMod.isUnit_iff_coprime d q).mpr hc
        rw [coprimeMoebiusTerm, ite_eq_left hc]
        simp [_root_.LSeries.term, hd, MulChar.one_apply hu, div_eq_mul_inv]
      · have hu : ¬IsUnit (d : ZMod q) := mt (ZMod.isUnit_iff_coprime d q).mp hc
        rw [coprimeMoebiusTerm, ite_eq_right hc]
        simp [_root_.LSeries.term, hd, MulChar.map_nonunit _ hu]
  rw [hsum] at h
  simp only [Complex.cpow_neg, Complex.cpow_two, ← one_div] at h
  have hprod : Complex.ofReal (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) =
      ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℂ) ^ 2) := by
    simp
  have hreal : ((∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) * (Real.pi ^ 2 / 6)) *
      (∑' d : ℕ, coprimeMoebiusTerm q d) = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul, hprod, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one] using h
  have hpi : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  calc
    _ = (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) / (Real.pi ^ 2 / 6) := by
      apply (eq_div_iff hpi).mpr
      rw [Finset.prod_inv_distrib]
      apply eq_inv_of_mul_eq_one_right
      simpa only [mul_assoc, mul_comm (Real.pi ^ 2 / 6)] using hreal
    _ = _ := by rw [div_eq_mul_inv, inv_div, mul_comm]

end TauCeti
