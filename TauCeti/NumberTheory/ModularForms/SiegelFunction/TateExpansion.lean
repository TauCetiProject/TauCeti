/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic

/-!
# Tate expansion of a smoothed Siegel function

`TauCeti.ModularForm.siegelFunction_pow_div_eq_qTheta` gives the exact comparison
between the smoothed quotient of Siegel functions and the normalized theta product
in Kato, *p-adic Hodge theory and values of zeta functions of modular forms*
(2004), §1.3(3), p. 122. The comparison uses `siegelFunction_eq_qTheta` and keeps the
Tate parameter factor before reduction of the indices.
-/

public section

open Complex
open scoped Real

namespace TauCeti.ModularForm

/-- The smoothed quotient at unreduced indices is the Tate theta quotient with the factor
`q^((c² - 1)/12)` and the full phase `(-t)^((c - c²)/2)` (Kato, §1.3(3)).
The additional sign comes from the convention in `siegelFunction_eq_qTheta`.
Here `q = exp(2πiτ)` and `t = exp(2πi(r₁τ + r₂))`; the power of `q` is written as an
exponential in `τ` to avoid a choice of logarithm. -/
theorem siegelFunction_pow_div_eq_qTheta (c : ℕ) (r : Fin 2 → ℝ) (τ : ℂ) :
    siegelFunction r τ ^ (c ^ 2) / siegelFunction ((c : ℝ) • r) τ =
      (-1 : ℂ) ^ (((c : ℤ) ^ 2 + c) / 2 + 1) *
        cexp (π * I * τ * (((c : ℂ) ^ 2 - 1) / 6)) *
        (-cexp (2 * π * I * (r 0 * τ + r 1))) ^ (((c : ℤ) - (c : ℤ) ^ 2) / 2) *
        (qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * (r 0 * τ + r 1))) ^ (c ^ 2) /
          qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * (r 0 * τ + r 1)) ^ c)) := by
  set k : ℤ := ((c : ℤ) - (c : ℤ) ^ 2) / 2
  set m : ℤ := ((c : ℤ) ^ 2 + c) / 2 + 1
  set w : ℂ := 2 * π * I * (r 0 * τ + r 1)
  set s : Fin 2 → ℝ := (c : ℝ) • r
  have ht : cexp (2 * π * I * (s 0 * τ + s 1)) = cexp w ^ c := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    simp only [w, s, Pi.smul_apply, smul_eq_mul, ofReal_mul, ofReal_natCast]
    ring
  obtain ⟨j, hj⟩ := Int.two_dvd_mul_add_one (c : ℤ)
  have hjPoly : (c : ℤ) ^ 2 + c = 2 * j := by linear_combination hj
  have hk : 2 * k = c - (c : ℤ) ^ 2 := by omega
  have hm₂ : 2 * m = (c : ℤ) ^ 2 + c + 2 := by omega
  have hm : m + k = ((c + 1 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_one]
    omega
  have hkc : 2 * (k : ℂ) = c - (c : ℂ) ^ 2 := by exact_mod_cast hk
  let phase (x : Fin 2 → ℝ) : ℂ :=
    π * I * bernoulliFun 2 (x 0) * τ + π * I * x 1 * (x 0 - 1)
  let u := π * I * τ * (((c : ℂ) ^ 2 - 1) / 6)
  have hphase : (c : ℂ) ^ 2 * phase r - phase s = u + (k : ℂ) * w := by
    simp only [phase, s, u, bernoulliFun_two]
    push_cast [Pi.smul_apply, smul_eq_mul]
    linear_combination -(π * I * (r 0 * τ + r 1)) * hkc
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (c ^ 2 + 1) := by
    rw [← zpow_add₀ (by norm_num), hm, zpow_natCast]
    exact neg_one_pow_congr (by rw [Nat.even_add, Nat.even_add, Nat.even_pow' (by decide)])
  have hsignDiv : (-1 : ℂ) ^ (c ^ 2) / (-1) = (-1 : ℂ) ^ (c ^ 2 + 1) := by
    simp only [div_neg, div_one, pow_succ, mul_neg, mul_one]
  have hexp : cexp (phase r) ^ (c ^ 2) / cexp (phase s) =
      cexp u * cexp w ^ k := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_sub]
    simp only [Nat.cast_pow, hphase, Complex.exp_add, Complex.exp_intCast_mul]
  have hfactor (x : Fin 2 → ℝ) : siegelFunction x τ =
      (-1 * cexp (phase x)) *
        qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * (x 0 * τ + x 1))) := by
    simp only [siegelFunction_eq_qTheta, phase, Complex.exp_add, neg_mul, one_mul]
  simp only [hfactor, ht, mul_pow, mul_div_mul_comm, hsignDiv, hexp,
    neg_eq_neg_one_mul (cexp w), mul_zpow, ← hsign]
  simp only [w]
  ring

end TauCeti.ModularForm
