/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.FieldTheory.Minpoly.IsConjRoot
public import TauCeti.NumberTheory.Height.OneOuterRoot
public import TauCeti.NumberTheory.Pisot.Basic

import Mathlib.RingTheory.Polynomial.Selmer
import TauCeti.Algebra.QuadraticDiscriminant

/-!
# The plastic number

The unique real root of `X³ - X - 1` is the plastic number. It is a nonreciprocal Pisot
number and realizes equality in Smyth's lower bound for the Mahler measure of nonreciprocal
algebraic integers.

The quadratic factor left after removing the real root gives the exact squared modulus of
the other two roots. Mathlib's `Polynomial.X_pow_sub_X_sub_one_irreducible` identifies the
minimal polynomial. The Mahler measure calculation then applies the single outer root formula.

## References

* C. Smyth, *The Mahler measure of algebraic numbers: a survey* (2008), §5.1, (15).
* C. Smyth, *Seventy years of Salem numbers* (2015), §3.1.
-/

public section

open Polynomial
open scoped ComplexConjugate

namespace TauCeti

/-- The plastic number, the unique real root of `X³ - X - 1`. -/
noncomputable def plasticNumber : ℝ := sSup {x : ℝ | x ^ 3 - x - 1 = 0}

theorem plasticNumber_def : plasticNumber = sSup {x : ℝ | x ^ 3 - x - 1 = 0} := (rfl)

private theorem plasticNumber_spec :
    plasticNumber ∈ Set.Ioo 1.3247 1.3248 ∧
      ∀ x : ℝ, x ^ 3 - x - 1 = 0 ↔ x = plasticNumber := by
  have hc : ContinuousOn (fun x : ℝ ↦ x ^ 3 - x - 1) (Set.Icc 1.3247 1.3248) := by fun_prop
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo (by norm_num) hc
    (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ _)
  -- The quadratic factor has negative discriminant since 3t² > 4.
  have unique (x : ℝ) : x ^ 3 - x - 1 = 0 ↔ x = t := by
    refine ⟨fun hx ↦ ?_, by rintro rfl; exact ht0⟩
    have hpos : 0 < x ^ 2 + t * x + t ^ 2 - 1 := by
      nlinarith [ht.1, sq_nonneg (2 * x + t)]
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_right hpos.ne'
    linear_combination hx - ht0
  have hs : {x : ℝ | x ^ 3 - x - 1 = 0} = {t} := Set.ext unique
  rw [plasticNumber_def, hs, csSup_singleton]
  exact ⟨ht, unique⟩

/-- A numerical enclosure of the plastic number. -/
theorem plasticNumber_mem_Ioo : plasticNumber ∈ Set.Ioo 1.3247 1.3248 :=
  plasticNumber_spec.1

@[simp]
theorem one_lt_plasticNumber : 1 < plasticNumber :=
  lt_trans (by norm_num : (1 : ℝ) < 1.3247) plasticNumber_mem_Ioo.1

/-- The real cubic equation characterizes the plastic number. -/
theorem pow_three_eq_self_add_one_iff {x : ℝ} : x ^ 3 = x + 1 ↔ x = plasticNumber := by
  rw [← plasticNumber_spec.2 x, sub_sub, sub_eq_zero]

@[simp]
theorem plasticNumber_pow_three : plasticNumber ^ 3 = plasticNumber + 1 :=
  pow_three_eq_self_add_one_iff.mpr rfl

/-- The plastic number is smaller than the golden ratio. -/
theorem plasticNumber_lt_goldenRatio : plasticNumber < Real.goldenRatio := by
  apply plasticNumber_mem_Ioo.2.trans
  nlinarith [Real.one_lt_goldenRatio, Real.goldenRatio_sq]

/-- The square of the plastic number exceeds the golden ratio. -/
theorem goldenRatio_lt_plasticNumber_sq : Real.goldenRatio < plasticNumber ^ 2 := by
  have h : Real.goldenRatio < 1.7 := by
    nlinarith [Real.goldenRatio_sq]
  nlinarith [plasticNumber_mem_Ioo.1]

/-- Each other root of the plastic polynomial has squared modulus equal to the reciprocal of
the plastic number. -/
theorem norm_sq_eq_inv_plasticNumber {z : ℂ} (hz : z ^ 3 = z + 1) (hne : z ≠ plasticNumber) :
    ‖z‖ ^ 2 = plasticNumber⁻¹ := by
  have ht : (plasticNumber : ℂ) ^ 3 = plasticNumber + 1 := by
    exact_mod_cast plasticNumber_pow_three
  have hq : 1 * z ^ 2 + plasticNumber * z + Complex.ofReal (plasticNumber ^ 2 - 1) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hne)
    push_cast
    linear_combination hz - ht
  have hne' : z ≠ conj z := by
    intro h
    obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.mp h.symm
    exact hne (congrArg Complex.ofReal (pow_three_eq_self_add_one_iff.mp (by exact_mod_cast hz)))
  -- The conjugate pair exhausts the quadratic factor, whose constant term is θ² - 1.
  have hprod := (vieta_formula_quadratic_of_ne hne' hq
    (by simpa using congrArg (conj : ℂ → ℂ) hq)).2
  rw [one_mul, Complex.mul_conj'] at hprod
  have hnorm : ‖z‖ ^ 2 = plasticNumber ^ 2 - 1 := by exact_mod_cast hprod
  rw [hnorm]
  apply eq_inv_of_mul_eq_one_left
  linear_combination plasticNumber_pow_three

/-- The plastic number is a Pisot number. -/
@[simp]
theorem isPisot_plasticNumber : IsPisot plasticNumber := by
  refine IsPisot.of_monic (P := X ^ 3 - X - 1) (by monicity!) ?_ one_lt_plasticNumber ?_
  · simp
  intro z hz hne
  have hz' := (mem_aroots.mp hz).2
  simp only [map_sub, map_add, map_pow, aeval_X, map_one, sub_sub, sub_eq_zero] at hz'
  have hnorm := norm_sq_eq_inv_plasticNumber hz' hne
  nlinarith [inv_lt_one_of_one_lt₀ one_lt_plasticNumber]

/-- The minimal polynomial of the plastic number over the integers. -/
@[simp]
theorem minpoly_plasticNumber : minpoly ℤ plasticNumber = X ^ 3 - X - 1 := by
  rw [← primitiveMinpoly_eq_minpoly_int isPisot_plasticNumber.isIntegral]
  apply primitiveMinpoly_eq_of_irreducible (X_pow_sub_X_sub_one_irreducible (by decide))
  · have hm : (X ^ 3 - X - 1 : ℤ[X]).Monic := by monicity!
    rw [hm.leadingCoeff]
    exact one_pos
  · simp

/-- The plastic number is irrational. -/
@[simp]
theorem irrational_plasticNumber : Irrational plasticNumber := by
  rintro ⟨q, hq⟩
  have h := minpoly_plasticNumber
  rw [← primitiveMinpoly_eq_minpoly_int isPisot_plasticNumber.isIntegral, ← hq,
    primitiveMinpoly_ratCast] at h
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 3) h
  simp only [coeff_sub, coeff_X_pow, coeff_mul_X, coeff_C, coeff_one, coeff_X] at hc
  norm_num at hc

/-- The plastic number is not conjugate over the rationals to its inverse. -/
@[simp]
theorem not_isConjRoot_plasticNumber_inv : ¬IsConjRoot ℚ plasticNumber plasticNumber⁻¹ := by
  rw [isConjRoot_iff_mem_minpoly_aroots_of_isIntegrallyClosed isPisot_plasticNumber.isIntegral,
    minpoly_plasticNumber]
  intro h
  have he := (mem_aroots.mp h).2
  simp only [map_sub, map_add, map_pow, aeval_X, map_one, sub_sub, sub_eq_zero,
    pow_three_eq_self_add_one_iff] at he
  exact ((inv_lt_one_of_one_lt₀ one_lt_plasticNumber).trans one_lt_plasticNumber).ne he

/-- The sharp constant in Smyth's bound is the Mahler measure of the plastic polynomial. -/
theorem mahlerMeasure_X_pow_three_sub_X_sub_one :
    ((X ^ 3 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure = plasticNumber := by
  have hp := isPisot_plasticNumber
  rw [← minpoly_plasticNumber, ← primitiveMinpoly_eq_minpoly_int hp.isIntegral,
    ← mahlerMeasure_def]
  exact mahlerMeasure_eq_of_forall_ne_norm_le_one hp.isIntegral hp.one_lt.le
    fun _ hz hne ↦ (hp.norm_lt_one hz hne).le

/-- Changing the sign of the constant term negates the unique real root. -/
example (x : ℝ) : (x ^ 3 - x + 1 = 0 ↔ x = -plasticNumber) ∧ -plasticNumber < 0 := by
  refine ⟨?_, neg_neg_of_pos (zero_lt_one.trans one_lt_plasticNumber)⟩
  rw [← neg_eq_iff_eq_neg, ← pow_three_eq_self_add_one_iff]
  constructor <;> intro h <;> linarith

end TauCeti
