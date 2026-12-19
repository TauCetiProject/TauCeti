/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.PowerClassGroup.Card
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.PowerClasses
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Global power classes of a number field

For a prime `p`, the groups of `p^m`th power classes are finite over finite extensions
of `ℚ_ℓ`. Over a number field they are infinite at every level `m > 0`.
Over the rationals the classes of rational primes already witness this infinitude.
-/

public section

open NumberField

namespace TauCeti

/-- A number field has finite `n`th power class group exactly for `n = 1`. -/
@[simp]
theorem finite_powerClassQuotient_numberField_iff (K : Type*) [Field K] [NumberField K]
    (n : ℕ) : Finite (powerClassQuotient Kˣ n) ↔ n = 1 := by
  constructor
  · intro h
    by_contra hn
    unfold powerClassQuotient at h
    rw [powerSubgroup_eq_range_powMonoidHom] at h
    exact (IsDedekindDomain.infinite_unitsModPow_of_infinite_heightOneSpectrum
      (𝓞 K) K hn).not_finite h
  · rintro rfl
    exact Nat.finite_of_card_ne_zero (by simp)

/-- Distinct rational primes have distinct `n`th power classes in the rationals for `n ≠ 1`. -/
theorem injective_powerClassHom_rat_primes {n : ℕ} (hn : n ≠ 1) :
    Function.Injective fun p : Nat.Primes ↦
      powerClassHom ℚˣ n (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr p.prop.ne_zero)) := by
  intro p q h
  by_contra hpq
  have hp : Fact (Nat.Prime p.val) := ⟨p.prop⟩
  have hq : Fact (Nat.Prime q.val) := ⟨q.prop⟩
  have hdiv := div_eq_one.mpr h
  rw [← map_div, ← MonoidHom.mem_ker, ker_powerClassHom, mem_powerSubgroup_iff] at hdiv
  obtain ⟨u, hu⟩ := hdiv
  have he := congrArg (fun x : ℚˣ ↦ padicValRat p.val x.val) hu
  simp only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_mk0] at he
  -- The valuation at p of p/q is one, whereas that of an nth power is divisible by n.
  have hqp : padicValRat p.val (q.val : ℚ) = 0 := by
    rw [padicValRat.of_nat, multiplicity_primes (fun e ↦ hpq (Subtype.ext e)), Nat.cast_zero]
  rw [padicValRat.pow, padicValRat.div (Nat.cast_ne_zero.mpr p.prop.ne_zero)
    (Nat.cast_ne_zero.mpr q.prop.ne_zero), padicValRat.self p.prop.one_lt, hqp, sub_zero] at he
  have hd : (n : ℤ) ∣ 1 := ⟨_, he.symm⟩
  exact hn (Nat.eq_one_of_dvd_one (by exact_mod_cast hd))

end TauCeti
