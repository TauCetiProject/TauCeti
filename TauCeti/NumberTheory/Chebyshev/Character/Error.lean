/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.CharacterExpansion
import TauCeti.NumberTheory.DirichletCharacter.LargeSieve.Basic

/-!
# Error terms for primes in progressions and twisted prime-power sums

Remove the main term on both sides of the character expansion at a fixed modulus.
The two finite transforms give pointwise estimates in either direction and an exact
identity for the variance over the reduced classes. All sums use the original level,
so there is no contribution from prime powers dividing the modulus.
-/

public section

open ArithmeticFunction Finset
open scoped ComplexConjugate

namespace Chebyshev

open Classical in
/-- Fourier inversion for the error after subtracting the pole of the principal character. -/
theorem psiAP_sub_div_totient_eq_sum_char {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) (x : ℝ) :
    ((psiAP q a x - x / q.totient : ℝ) : ℂ) = (q.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, conj (χ a) *
        ((∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ)) - if χ = 1 then (x : ℂ) else 0) := by
  rw [Complex.ofReal_sub, psiAP_eq_sum_char ha]
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true,
    MulChar.one_apply ha, map_one, one_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    inv_mul_eq_div]

open Classical in
/-- The centered twisted sum is the character transform of the errors on the unit group. -/
theorem sum_mul_vonMangoldt_sub_eq_sum_psiAP {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℝ) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ)) - (if χ = 1 then (x : ℂ) else 0) =
      ∑ a : (ZMod q)ˣ, χ a * ((psiAP q a x - x / q.totient : ℝ) : ℂ) := by
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hmain : (∑ a : ZMod q, χ a) * ((x : ℂ) / q.totient) =
      if χ = 1 then (x : ℂ) else 0 := by
    split_ifs with hχ
    · subst χ
      rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient, mul_div_cancel₀ _ hφ]
    · rw [MulChar.sum_eq_zero_of_ne_one hχ, zero_mul]
  have h := sum_psiAP_smul χ x
  simp only [Complex.real_smul, mul_comm _ (χ _)] at h
  rw [Fintype.sum_of_injective (fun a : (ZMod q)ˣ ↦ (a : ZMod q)) Units.val_injective _
    (fun a : ZMod q ↦ χ a * ((psiAP q a x - x / q.totient : ℝ) : ℂ)) ?_ (fun _ ↦ rfl)]
  · simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, mul_sub,
      sum_sub_distrib, ← sum_mul, hmain, h]
  · intro a ha
    rw [MulChar.map_nonunit χ (fun hu ↦ ha ⟨hu.unit, hu.unit_spec⟩), zero_mul]

open Classical in
/-- The progression error is at most the mean of the character errors at the same level.
No correction for primes dividing the level is necessary. -/
theorem abs_psiAP_sub_div_totient_le_mean_char_error {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) (x : ℝ) :
    |psiAP q a x - x / q.totient| ≤
      (∑ χ : DirichletCharacter ℂ q, ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ)) -
        (if χ = 1 then (x : ℂ) else 0)‖) / q.totient := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, psiAP_sub_div_totient_eq_sum_char ha,
    norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  refine sum_le_sum fun χ _ ↦ ?_
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

open Classical in
/-- The twisted error is bounded by the sum of absolute errors on the reduced classes. -/
theorem norm_sum_mul_vonMangoldt_sub_le_sum_abs_psiAP_sub {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ)) - (if χ = 1 then (x : ℂ) else 0)‖ ≤
      ∑ a : (ZMod q)ˣ, |psiAP q a x - x / q.totient| := by
  rw [sum_mul_vonMangoldt_sub_eq_sum_psiAP]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)

open Classical in
/-- Parseval's identity for the variance of prime-power counts in reduced residue classes,
with the principal term removed on both sides. -/
theorem sum_norm_sum_mul_vonMangoldt_sub_sq_eq_totient_mul_sum_psiAP_sub_sq
    (q : ℕ) [NeZero q] (x : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ)) -
      (if χ = 1 then (x : ℂ) else 0)‖ ^ 2) =
        q.totient * ∑ a : (ZMod q)ˣ, (psiAP q a x - x / q.totient) ^ 2 := by
  have h := DirichletCharacter.sum_norm_sum_units_inv_mul_sq
    (fun a : (ZMod q)ˣ ↦ ((psiAP q a x - x / q.totient : ℝ) : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [← h]
  simp_rw [sum_mul_vonMangoldt_sub_eq_sum_psiAP]
  exact (Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ q)) fun χ ↦
    ‖∑ a : (ZMod q)ˣ, χ a * ((psiAP q a x - x / q.totient : ℝ) : ℂ)‖ ^ 2).symm

end Chebyshev
