/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Polynomial.HenselLift

/-!
# Checks for Hensel lifting of coprime factorizations modulo prime powers

* Over `ℤ`, `X ^ 2 - 2 ≡ (X - 3) (X + 3) (mod 7)`, and the unique lift of this factorization
  modulo `49` is `(X - 10) (X + 10)`.
* Coprimality cannot be dropped: modulo `4`, both `X * X` and `(X + 2) * (X + 2)` are monic
  factorizations of `X ^ 2` reducing to `X * X` modulo `2`.
-/

open Polynomial

/-- **`X ^ 2 - 2 ≡ (X - 3) (X + 3) (mod 7)` lifts to `(X - 10) (X + 10) (mod 49)`**, and this is
the only lift with monic factors reducing to `X - 3` and `X + 3`. -/
example (gh : (ZMod (7 ^ 2))[X] × (ZMod (7 ^ 2))[X]) :
    (gh.1.Monic ∧ gh.2.Monic ∧
      gh.1 * gh.2 = (X ^ 2 - 2 : ℤ[X]).map (Int.castRingHom (ZMod (7 ^ 2))) ∧
      gh.1.map (ZMod.castHom (dvd_pow_self 7 two_ne_zero) (ZMod 7)) = X - 3 ∧
      gh.2.map (ZMod.castHom (dvd_pow_self 7 two_ne_zero) (ZMod 7)) = X + 3) ↔
      gh = (X - 10, X + 10) := by
  -- `X - 3` and `X + 3` are coprime over `ℤ/7`, since their difference `6` is a unit.
  have hcop : IsCoprime (X - 3 : (ZMod 7)[X]) (X + 3) :=
    ⟨-6, 6, by linear_combination (5 : (ZMod 7)[X]) * CharP.cast_eq_zero (ZMod 7)[X] 7⟩
  have hfac : (X ^ 2 - 2 : ℤ[X]).map (Int.castRingHom (ZMod 7)) = (X - 3) * (X + 3) := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_ofNat]
    linear_combination (CharP.cast_eq_zero (ZMod 7)[X] 7)
  -- The numerals `2`, `3` and `10` are the constant polynomials `C 2`, `C 3` and `C 10`.
  have hf : (X ^ 2 - 2 : ℤ[X]).Monic := by
    simpa only [C_ofNat] using monic_X_pow_sub_C (2 : ℤ) two_ne_zero
  have h3 : (X - 3 : (ZMod 7)[X]).Monic := by simpa only [C_ofNat] using monic_X_sub_C (3 : ZMod 7)
  have hlift := existsUnique_monic_mul_eq_zmod_pow two_ne_zero hf h3 hcop hfac
  have h10 : (X - 10 : (ZMod (7 ^ 2))[X]).Monic ∧ (X + 10 : (ZMod (7 ^ 2))[X]).Monic ∧
      (X - 10) * (X + 10) = (X ^ 2 - 2 : ℤ[X]).map (Int.castRingHom (ZMod (7 ^ 2))) ∧
      (X - 10 : (ZMod (7 ^ 2))[X]).map (ZMod.castHom (dvd_pow_self 7 two_ne_zero) (ZMod 7)) =
        X - 3 ∧
      (X + 10 : (ZMod (7 ^ 2))[X]).map (ZMod.castHom (dvd_pow_self 7 two_ne_zero) (ZMod 7)) =
        X + 3 := by
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, map_X,
      Polynomial.map_ofNat]
    refine ⟨by simpa only [C_ofNat] using monic_X_sub_C (10 : ZMod (7 ^ 2)),
      by simpa only [C_ofNat] using monic_X_add_C (10 : ZMod (7 ^ 2)), ?_, ?_, ?_⟩
    · linear_combination (-2 : (ZMod (7 ^ 2))[X]) * CharP.cast_eq_zero (ZMod (7 ^ 2))[X] (7 ^ 2)
    · linear_combination (-1 : (ZMod 7)[X]) * CharP.cast_eq_zero (ZMod 7)[X] 7
    · linear_combination (CharP.cast_eq_zero (ZMod 7)[X] 7)
  exact ⟨fun h ↦ hlift.unique h h10, fun h ↦ h ▸ h10⟩

/-- **Coprimality cannot be dropped.** Modulo `4`, `X * X` and `(X + 2) * (X + 2)` are two
different monic factorizations of the same polynomial, with the same reductions `X` and `X`
modulo `2`. -/
example : (X + 2 : (ZMod (2 ^ 2))[X]) * (X + 2) = X * X ∧ (X + 2 : (ZMod (2 ^ 2))[X]) ≠ X ∧
    (X + 2 : (ZMod (2 ^ 2))[X]).map (ZMod.castHom (dvd_pow_self 2 two_ne_zero) (ZMod 2)) =
      (X : (ZMod (2 ^ 2))[X]).map (ZMod.castHom (dvd_pow_self 2 two_ne_zero) (ZMod 2)) := by
  refine ⟨?_, fun h ↦ ?_, ?_⟩
  · linear_combination (X + 1 : (ZMod (2 ^ 2))[X]) * CharP.cast_eq_zero (ZMod (2 ^ 2))[X] (2 ^ 2)
  · have := congrArg (fun q ↦ q.coeff 0) h
    simp only [coeff_add, coeff_X_zero, zero_add, coeff_ofNat_zero] at this
    exact absurd this (by decide)
  · simp only [Polynomial.map_add, map_X, Polynomial.map_ofNat]
    linear_combination (CharP.cast_eq_zero (ZMod 2)[X] 2)
