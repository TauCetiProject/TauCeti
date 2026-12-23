/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Calculus.LogDeriv
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.Complex.VerticalStrip.Line.Basic

/-!
# The Riemann zeta logarithmic derivative in the half-plane of convergence

The logarithmic derivative on `Re s ≥ σ > 1` is bounded in norm by `-Re (ζ′/ζ)(σ)`, and it is
continuous along every vertical line `Re s = σ > 1`; there its product with an integrable function
is integrable.
On the real half-line greater than one, subtracting the prime sum from `-ζ′/ζ` leaves the
exact geometric higher-prime-power tail.
-/

public section

open Complex DirichletCharacter ArithmeticFunction LSeries

namespace TauCeti

/-- On the half-plane `Re s ≥ σ > 1`, the norm of `ζ′/ζ` is bounded by the negative real
part of `ζ′/ζ` at `σ`. -/
theorem norm_logDeriv_riemannZeta_le_of_le_re {s : ℂ} {σ : ℝ}
    (hσ : 1 < σ) (hs : σ ≤ s.re) : ‖logDeriv riemannZeta s‖ ≤ -(logDeriv riemannZeta σ).re := by
  simpa only [DirichletCharacter.LFunction_modOne_eq] using
    (1 : DirichletCharacter ℂ 1).norm_logDeriv_LFunction_le_of_le_re hσ hs

/-- Along a vertical line `Re s = σ` with `σ > 1`, the logarithmic derivative of `ζ` is
continuous. -/
theorem continuous_logDeriv_riemannZeta_add_mul_I {σ : ℝ} (hσ : 1 < σ) :
    Continuous fun y : ℝ ↦ logDeriv riemannZeta (σ + y * I) := by
  refine Complex.continuous_comp_ofReal_add_mul_I fun y ↦ ?_
  have hs : 1 < ((σ : ℂ) + y * I).re := by simpa using hσ
  have h₁ : (σ : ℂ) + y * I ≠ 1 := fun h ↦ by simp [h] at hs
  exact ((analyticOn_riemannZeta _ h₁).logDeriv
    (riemannZeta_ne_zero_of_one_lt_re hs)).continuousAt

/-- Along a vertical line `Re s = σ` with `σ > 1`, the logarithmic derivative of `ζ` is bounded and
continuous, so its product with an integrable function is integrable. -/
theorem integrable_logDeriv_riemannZeta_add_mul_I_mul {σ : ℝ} (hσ : 1 < σ) {H : ℝ → ℂ}
    (hH : MeasureTheory.Integrable H) :
    MeasureTheory.Integrable fun y : ℝ ↦ logDeriv riemannZeta (σ + y * I) * H y :=
  hH.bdd_mul (continuous_logDeriv_riemannZeta_add_mul_I hσ).aestronglyMeasurable
    (MeasureTheory.ae_of_all _ fun y ↦ norm_logDeriv_riemannZeta_le_of_le_re hσ (by simp))

/-- The difference between minus zeta's logarithmic derivative and its prime sum is the
exact geometric higher-prime-power tail. -/
theorem neg_re_logDeriv_riemannZeta_sub_tsum_prime_eq {σ : ℝ} (hσ : 1 < σ) :
    -(logDeriv riemannZeta (σ : ℂ)).re - ∑' p : Nat.Primes, Real.log p / (p : ℝ) ^ σ =
      ∑' p : Nat.Primes, Real.log p / ((p : ℝ) ^ σ * ((p : ℝ) ^ σ - 1)) := by
  have h := (1 : DirichletCharacter ℂ 1).logDeriv_LFunction_add_tsum_prime_eq
    (s := (σ : ℂ)) (by simpa)
  have hχ (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  rw [DirichletCharacter.LFunction_modOne_eq] at h
  simp only [hχ, one_mul] at h
  have hs0 : (σ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (zero_lt_one.trans hσ)
  have hpow (n : ℕ) : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_cpow n.cast_nonneg σ).symm
  simp only [term_of_ne_zero' hs0, Pi.mul_apply, one_mul, hpow, ← Complex.ofReal_div] at h
  have hif (n : ℕ) :
      (if n.Prime then (0 : ℂ) else ((vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ)) =
        (((if n.Prime then 0 else vonMangoldt n) / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    split_ifs <;> simp_all
  simp only [hif, ← Complex.ofReal_tsum] at h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hr
  linarith [(vonMangoldt.hasSum_prime_log_div_rpow_mul_sub_one (by linarith : 1 / 2 < σ)).tsum_eq]

end TauCeti
