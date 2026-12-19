/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.PrimeNumberTransfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.VonMangoldt

/-!
# Uniform transfer of the character prime number estimate to Riesz remainders

The character prime number estimate with an exceptional term has a useful saving only
when the level is small relative to the cutoff. Chebyshev's bound supplies the missing
range and bounded cutoffs, after enlarging the absolute constant. Partial summation
then gives the conductor-uniform first Riesz estimate, with one extra logarithmic factor
and with the exceptional term of the opposite sign.

The unsmoothed input is the form of Iwaniec–Kowalski, *Analytic Number Theory*, Theorem 5.27.
-/

public section

open scoped ArithmeticFunction
open Complex (ofReal_div ofReal_one ofReal_sub norm_real)
open Real TauCeti
open scoped Chebyshev

namespace DirichletCharacter

/-- Extend a twisted prime sum bound from large cutoffs and levels `q ≤ √t` to every `t > 1`.
The new constant is uniform in the character and the optional exceptional term, represented
by a weight of absolute value at most one and an exponent in `[1/2, 1]`. -/
theorem exists_norm_sum_mul_vonMangoldt_add_rpow_div_le (c C X₀ : ℝ) :
    ∃ D > 0, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) {β e : ℝ},
      exp 1 ≤ q → 1 / 2 ≤ β → β ≤ 1 → |e| ≤ 1 →
      (∀ t > 1, X₀ ≤ t → (q : ℝ) ≤ √t →
        ‖(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n * Λ n) + ((e * (t ^ β / β) : ℝ) : ℂ)‖ ≤
          C * t * log q ^ 4 * exp (-c * (log t / (√(log t) + log q)))) →
      ∀ t > 1,
        ‖(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n * Λ n) + ((e * (t ^ β / β) : ℝ) : ℂ)‖ ≤
          D * t * log q ^ 4 * exp (-c * (log t / (√(log t) + log q))) := by
  let M := max 2 (log X₀)
  let D := max C ((log 4 + 6) * exp (max c 0 * M))
  have hA : 0 < log 4 + 6 := by linarith [log_pos (by norm_num : (1 : ℝ) < 4)]
  refine ⟨D, (mul_pos hA (exp_pos _)).trans_le (le_max_right _ _),
    fun {q} χ β e hq hβ hβ₁ he hψ t ht ↦ ?_⟩
  have hq₁ : 1 ≤ log q := (le_log_iff_exp_le ((exp_pos _).trans_le hq)).2 hq
  have ht₀ : 0 < t := zero_lt_one.trans ht
  have hlog : 0 ≤ log t := log_nonneg ht.le
  have hden : 1 ≤ √(log t) + log q := by linarith [sqrt_nonneg (log t)]
  by_cases h : X₀ ≤ t ∧ (q : ℝ) ≤ √t
  · exact (hψ t ht h.1 h.2).trans (by gcongr; exact le_max_left _ _)
  have hrate : log t / (√(log t) + log q) ≤ M := by
    push Not at h
    by_cases hX : X₀ ≤ t
    · have hs := log_le_log (sqrt_pos.2 ht₀) (h hX).le
      rw [log_sqrt ht₀.le] at hs
      refine ((div_le_iff₀ (zero_lt_one.trans_le hden)).2 ?_).trans (le_max_left _ _)
      linarith [sqrt_nonneg (log t)]
    · exact (div_le_self hlog hden).trans
        ((log_le_log ht₀ (lt_of_not_ge hX).le).trans (le_max_right _ _))
  have hterm : ‖((e * (t ^ β / β) : ℝ) : ℂ)‖ ≤ 2 * t := by
    have hβ₀ : 0 < β := by linarith
    rw [norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (rpow_nonneg ht₀.le β)
      hβ₀.le), mul_div_assoc', div_le_iff₀ hβ₀]
    have hp : t ^ β ≤ t := by simpa using rpow_le_rpow_of_exponent_le ht.le hβ₁
    exact ((mul_le_of_le_one_left (rpow_nonneg ht₀.le β) he).trans hp).trans (by
      nlinarith [mul_nonneg ht₀.le (sub_nonneg.mpr hβ)])
  have hE : 1 ≤ exp (max c 0 * M) * exp (-c * (log t / (√(log t) + log q))) := by
    rw [← exp_add, neg_mul, ← sub_eq_add_neg]
    refine one_le_exp (sub_nonneg.mpr ?_)
    calc
      _ ≤ max c 0 * (log t / (√(log t) + log q)) := by gcongr; exact le_max_left _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hrate (le_max_right _ _)
  have hsum : ‖∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n * Λ n‖ ≤ ψ t := by
    rw [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
    exact norm_sum_le_of_le _ fun n _ ↦ χ.norm_mul_vonMangoldt_le n
  calc
    _ ≤ ψ t + 2 * t := (norm_add_le _ _).trans (add_le_add hsum hterm)
    _ ≤ (log 4 + 6) * t := by linarith [Chebyshev.psi_le_const_mul_self ht₀.le]
    _ ≤ ((log 4 + 6) * t) * (log q ^ 4 *
        (exp (max c 0 * M) * exp (-c * (log t / (√(log t) + log q))))) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq₁) hE)
    _ = ((log 4 + 6) * exp (max c 0 * M)) * t * log q ^ 4 *
        exp (-c * (log t / (√(log t) + log q))) := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- A uniform character prime number estimate transfers to a uniform first Riesz remainder
estimate. Only the prime sum bound for large cutoffs and levels `q ≤ √t` is required.
An exceptional term of weight `e` in the prime sum bound contributes `e y^β / (β (1 - β))`
to the remainder. -/
theorem exists_norm_rieszSum_add_mul_logDeriv_sub_exceptional_le {c : ℝ} (hc : 0 < c)
    (C X₀ : ℝ) :
    ∃ K > 0, ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, χ ≠ 1 →
      ∀ {β e : ℝ}, 1 / 2 ≤ β → β < 1 → |e| ≤ 1 →
      (∀ t > 1, X₀ ≤ t → (q : ℝ) ≤ √t →
        ‖(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n * Λ n) + ((e * (t ^ β / β) : ℝ) : ℂ)‖ ≤
          C * t * log q ^ 4 * exp (-c * (log t / (√(log t) + log q)))) →
      ∀ y ≥ 1,
        ‖rieszSum (fun n ↦ χ n * Λ n) y + y * logDeriv χ.LFunction 1 -
            ((e * (y ^ β / (β * (1 - β))) : ℝ) : ℂ)‖ ≤
          K * y * log (3 * q) ^ 5 * exp (-(c / 2) * (log y / (√(log y) + log q))) := by
  obtain ⟨D, hD, hsum⟩ := exists_norm_sum_mul_vonMangoldt_add_rpow_div_le c C X₀
  let K := 2 * D * (32 / c ^ 2 + 4 / c)
  refine ⟨K, by positivity, fun {q} _ χ hχ β e hβ hβ₁ he hψ y hy ↦ ?_⟩
  have hq : (3 : ℝ) ≤ q := by exact_mod_cast three_le_level_of_ne_one hχ
  have hq₁ : 1 ≤ log q := (le_log_iff_exp_le (by linarith)).2 (exp_one_lt_three.le.trans hq)
  have hq' : log q ≤ log (3 * (q : ℝ)) := log_le_log (by linarith) (by linarith)
  let B : ℂ := ((-(e / β) : ℝ) : ℂ)
  have hpol (t : ℝ) : B * (t ^ β : ℝ) = -((e * (t ^ β / β) : ℝ) : ℂ) := by
    push_cast [B]
    ring
  have hb (t : ℝ) (ht : 1 < t) :
      ‖(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n * Λ n) - B * (t ^ β : ℝ)‖ ≤
        (D * log q ^ 4) * t * exp (-c * (log t / (√(log t) + log q))) := by
    rw [hpol, sub_neg_eq_add]
    exact (hsum χ (exp_one_lt_three.le.trans hq) hβ hβ₁.le he hψ t ht).trans_eq (by ring)
  have hh := χ.norm_rieszSum_add_mul_logDeriv_add_mul_rpow_div_le hχ hc
    (ℓ := log q) (C := D * log q ^ 4) (zero_le_one.trans hq₁) hβ₁ hy B
    (by simpa only [neg_mul] using hb)
  rw [hpol, neg_div, ← ofReal_one, ← ofReal_sub, ← ofReal_div] at hh
  simp only [← div_mul_eq_div_div, mul_div_assoc, ← sub_eq_add_neg] at hh
  refine hh.trans ?_
  calc
    _ ≤ (D * log (3 * q) ^ 4) * y * (2 * log (3 * q)) * (32 / c ^ 2 + 4 / c) *
        exp (-(c / 2) * (log y / (√(log y) + log q))) := by
      gcongr
      linarith
    _ = _ := by dsimp only [K]; ring

end DirichletCharacter
