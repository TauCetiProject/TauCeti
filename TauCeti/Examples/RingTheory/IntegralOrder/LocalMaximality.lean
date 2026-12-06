/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.IntegralOrder.LocalMaximality

/-!
# Checks for maximality at a prime

The ring `ℤ[x]/(x³)` is not maximal at `2`: the element `x²/2` of `ℤ[x]/(x³)[1/2]` has square
zero, so it is integral, but it does not come from `ℤ[x]/(x³)`, since `x²` is not twice an
element of `ℤ[x]/(x³)`. Adjoining it gives the proper overring `ℤ + ℤx + ℤ(x²/2)`.
-/

public section

open Polynomial

namespace TauCeti.LocalMaximalityChecks

open IntegralOrder

/-- `ℤ[x]/(x³)` is not maximal at `2`. -/
theorem not_isMaximalAt_two_adjoinRoot_X_pow_three :
    ¬ IsMaximalAt (2 : ℤ) (AdjoinRoot (X ^ 3 : ℤ[X])) := by
  have : Module.Finite ℤ (AdjoinRoot (X ^ 3 : ℤ[X])) := (monic_X_pow 3).finite_adjoinRoot
  rw [isMaximalAt_iff_integralClosure_eq_bot, eq_bot_iff]
  intro h
  let r := AdjoinRoot.root (X ^ 3 : ℤ[X])
  -- the element `x² / 2` of `ℤ[x]/(x³)[1/2]`
  let y : Localization.Away (algebraMap ℤ (AdjoinRoot (X ^ 3 : ℤ[X])) 2) :=
    IsLocalization.mk' _ (r ^ 2)
    (⟨algebraMap ℤ _ 2, 1, pow_one _⟩ : Submonoid.powers (algebraMap ℤ _ 2))
  have hr : r ^ 3 = 0 := by
    have := AdjoinRoot.eval₂_root (X ^ 3 : ℤ[X])
    rwa [eval₂_X_pow] at this
  have hr4 : (r ^ 2) ^ 2 = 0 := by
    rw [← pow_mul]
    exact pow_eq_zero_of_le (by norm_num) hr
  have hy : y ^ 2 = 0 := by
    rw [← IsLocalization.mk'_pow, hr4, IsLocalization.mk'_zero]
  obtain ⟨a, ha⟩ :=
    Algebra.mem_bot.1 (h (x := y) ⟨X ^ 2, monic_X_pow 2, by rw [eval₂_X_pow, hy]⟩)
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul] at ha
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists
    (Submonoid.powers (algebraMap ℤ (AdjoinRoot (X ^ 3 : ℤ[X])) 2))
    (Localization.Away (algebraMap ℤ (AdjoinRoot (X ^ 3 : ℤ[X])) 2))).1 ha
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
  -- write the power of `2` in `hn` as the image of `2 ^ n : ℤ`
  simp only [← map_pow] at hn
  have hdvd : (X ^ 3 : ℤ[X]) ∣ C (2 ^ n) * (q * C 2) - C (2 ^ n) * X ^ 2 := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, sub_eq_zero, map_mul, map_mul, map_mul, AdjoinRoot.mk_C,
      AdjoinRoot.mk_C, map_pow (AdjoinRoot.mk _) X, AdjoinRoot.mk_X, ← AdjoinRoot.algebraMap_eq]
    -- `hn` is this equation, with `AdjoinRoot.root` written as `r`
    exact hn
  have h2 := (X_pow_dvd_iff.1 hdvd) 2 (by norm_num)
  simp only [coeff_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow_self] at h2
  have h1 : q.coeff 2 * 2 = 1 := mul_left_cancel₀ (pow_ne_zero n two_ne_zero) (by linarith)
  omega

end TauCeti.LocalMaximalityChecks
