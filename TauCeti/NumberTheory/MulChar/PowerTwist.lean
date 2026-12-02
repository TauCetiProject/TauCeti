/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MulChar.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
import TauCeti.Algebra.Group.Units.PowEq
import TauCeti.NumberTheory.MulChar.Real

/-!
# Recovering a character sum from twisted power equations

The multiplicative character coefficient of the point counts of the twists of `y^d = f(x)`
is the character sum of the values of `f`. A common bound on the discrepancies of the
twists therefore bounds the norm of the character sum.
-/

public section

open Finset

namespace MulChar

private theorem sum_apply_units_eq_zero {F K : Type*} [CommGroupWithZero F] [Fintype F]
    [CommRing K] [IsDomain K] [DecidableEq F] {χ : MulChar F K} (hχ : χ ≠ 1) :
    ∑ t : Fˣ, χ (t : F) = 0 := by
  simpa using (χ.sum_mul_eq_sum_units (fun _ ↦ (1 : K))).symm.trans
    (by simpa only [mul_one] using χ.sum_eq_zero_of_ne_one hχ)

private theorem sum_twist_unit_fiber {F K : Type*} [CommGroupWithZero F] [Fintype F]
    [CommSemiring K] [DecidableEq F] {d : ℕ} (χ : MulChar F K) (hdχ : χ ^ d = 1) (v : Fˣ) :
    ∑ t : Fˣ, χ (t : F) * (Nat.card {y : Fˣ // y ^ d = t⁻¹ * v} : K) =
      (Nat.card Fˣ : K) * χ (v : F) := by
  classical
  have ht (t y : Fˣ) : y ^ d = t⁻¹ * v ↔ t = v / y ^ d := by
    rw [eq_inv_mul_iff_mul_eq, eq_div_iff_mul_eq']
  have hχy (y : Fˣ) : χ (↑(y ^ d) : F) = 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow, ← pow_apply_coe, hdχ, one_apply_coe]
  have hterm (y : Fˣ) : χ (↑(v / y ^ d) : F) = χ (v : F) := by
    calc
      _ = χ (↑(v / y ^ d) : F) * χ (↑(y ^ d) : F) := by rw [hχy, mul_one]
      _ = _ := by rw [← map_mul, ← Units.val_mul, div_mul_cancel]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum, mul_ite, mul_one, mul_zero, ht]
  rw [sum_comm]
  simp only [sum_ite_eq' _ _ _, mem_univ, ite_true, hterm, sum_const, card_univ, nsmul_eq_mul]

/-- The weighted number of solutions of `y^d = t⁻¹a`, summed over the unit twists, recovers
the value at `a` of any nontrivial character annihilated by `d`. -/
theorem sum_mul_natCard_pow_eq_inv_mul {F K : Type*} [CommGroupWithZero F] [Fintype F]
    [DecidableEq F] [CommRing K] [IsDomain K] {d : ℕ} (hd : d ≠ 0) {χ : MulChar F K} (hχ : χ ≠ 1)
    (hdχ : χ ^ d = 1) (a : F) :
    ∑ t : Fˣ, χ (t : F) * (Nat.card {y : F // y ^ d = (↑t⁻¹ : F) * a} : K) =
      (Nat.card Fˣ : K) * χ a := by
  classical
  by_cases ha : a = 0
  · subst a
    have hzero : Nat.card {y : F // y ^ d = 0} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      exact ⟨⟨0, zero_pow hd⟩, fun y ↦ Subtype.ext ((pow_eq_zero_iff hd).mp y.property)⟩
    simp only [mul_zero, hzero, Nat.cast_one, mul_one, χ.map_zero, sum_apply_units_eq_zero hχ]
  lift a to Fˣ using IsUnit.mk0 _ ha
  simpa only [← Units.val_mul, Units.natCard_pow_eq_val hd] using sum_twist_unit_fiber χ hdχ a

/-- Fourier inversion for the number of points on the twists of a power equation. -/
theorem sum_mul_natCard_pow_eq_inv_mul_sub {α F K : Type*} [Fintype α] [CommGroupWithZero F]
    [Fintype F] [DecidableEq F] [CommRing K] [IsDomain K] {d : ℕ} (hd : d ≠ 0) {χ : MulChar F K}
    (hχ : χ ≠ 1) (hdχ : χ ^ d = 1) (f : α → F) :
    ∑ t : Fˣ, χ (t : F) *
        ((Nat.card {p : α × F // p.2 ^ d = (↑t⁻¹ : F) * f p.1} : K) - Nat.card α) =
      (Nat.card Fˣ : K) * ∑ x, χ (f x) := by
  classical
  have hfib (t : Fˣ) :
      Nat.card {p : α × F // p.2 ^ d = (↑t⁻¹ : F) * f p.1} =
        ∑ x : α, Nat.card {y : F // y ^ d = (↑t⁻¹ : F) * f x} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, sum_apply_units_eq_zero hχ, zero_mul, sub_zero,
    hfib, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  simp_rw [sum_mul_natCard_pow_eq_inv_mul hd hχ hdχ]

/-- A common bound on the discrepancies of the unit twists bounds the character sum itself. -/
theorem norm_sum_le_of_abs_card_pow_eq_le {α F K : Type*} [Fintype α] [CommGroupWithZero F]
    [RCLike K]
    [Finite F] {d : ℕ} (hd : d ≠ 0) {χ : MulChar F K} (hχ : χ ≠ 1)
    (hdχ : χ ^ d = 1) (f : α → F) {B : ℝ}
    (hB : ∀ t : Fˣ, |(Nat.card {p : α × F // p.2 ^ d = (↑t⁻¹ : F) * f p.1} : ℝ) -
      Nat.card α| ≤ B) : ‖∑ x, χ (f x)‖ ≤ B := by
  classical
  let := Fintype.ofFinite F
  let D (t : Fˣ) : ℝ := (Nat.card {p : α × F // p.2 ^ d = (↑t⁻¹ : F) * f p.1} : ℝ) - Nat.card α
  have heq : ∑ t : Fˣ, χ (t : F) * (D t : K) = (Nat.card Fˣ : K) * ∑ x, χ (f x) := by
    simpa only [D, RCLike.ofReal_sub, RCLike.ofReal_natCast] using
      sum_mul_natCard_pow_eq_inv_mul_sub hd hχ hdχ f
  have bound : (Nat.card Fˣ : ℝ) * ‖∑ x, χ (f x)‖ ≤ (Nat.card Fˣ : ℝ) * B := calc
    _ = ‖∑ t : Fˣ, χ (t : F) * (D t : K)‖ := by rw [heq, norm_mul]; simp
    _ ≤ ∑ t : Fˣ, ‖χ (t : F) * (D t : K)‖ := norm_sum_le ..
    _ ≤ ∑ _ : Fˣ, B := sum_le_sum fun t _ ↦ by
      rw [norm_mul, norm_apply_unit, one_mul, RCLike.norm_ofReal]
      exact hB t
    _ = _ := by simp [Nat.card_eq_fintype_card]
  have hpos : (0 : ℝ) < Nat.card Fˣ := by exact_mod_cast Nat.card_pos (α := Fˣ)
  exact (mul_le_mul_iff_right₀ hpos).mp bound

end MulChar
