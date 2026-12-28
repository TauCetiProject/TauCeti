/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Jet
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Discriminant
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Checks for the first-order jets of Taylor expansions

The discriminants of `Φ_3`, `Φ_4` and `Φ_5` are `-3`, `-4` and `125`, so these polynomials are not
separable over `ℤ`, and at a complex root of one of them no element of a completion of `ℤ[q]` has
the first-order jet `X = q - ζ`. At the order one the jet `X` is attained at `1` by `q - 1`. At the
root `i` of `Φ_4`, the linear coefficient of the expansion of an element vanishing at `i` is
divisible by `Φ_4′(i) = 2 i`. Over `ℤ[i]` the polynomial `q - i` has the expansion `X` at `i`,
although `Φ_4` is not separable: there `Φ_4` does not divide the polynomials vanishing at `i`.
Finally, `Φ_6` is separable over a ring exactly when `3` is invertible, whether or not `2` is.
-/

public section

open Polynomial

open scoped PowerSeries

namespace TauCeti.Examples

open CycloCompletion

/-- The discriminants of `Φ_3`, `Φ_4` and `Φ_5` are `-3`, `-4` and `125`. -/
example : (cyclotomic 3 ℤ).discr = -3 ∧ (cyclotomic 4 ℤ).discr = -4 ∧
    (cyclotomic 5 ℤ).discr = 125 := by
  have h4 : Nat.primeFactors 4 = {2} := Nat.primeFactors_prime_pow two_ne_zero Nat.prime_two
  refine ⟨?_, ?_, ?_⟩
  · rw [discr_cyclotomic, Nat.prime_three.primeFactors, Nat.totient_prime Nat.prime_three]
    simp
  · rw [discr_cyclotomic, h4, show Nat.totient 4 = 2 by decide]
    simp
  · rw [discr_cyclotomic, Nat.prime_five.primeFactors, Nat.totient_prime Nat.prime_five]
    simp

/-- At a primitive complex root of unity `ζ` of order at least three, no element of `ℤ[q]^S` has a
Taylor expansion congruent to `X = q - ζ` modulo `X ^ 2`. -/
example {S : Set ℕ} {n : ℕ} [NeZero n] (hn : n ∈ S) (h3 : 3 ≤ n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (x : CycloCompletion ℤ S) :
    ¬PowerSeries.X ^ 2 ∣ taylorAt hn ζ hζ.aeval_cyclotomic x - PowerSeries.X :=
  fun h ↦ absurd ((exists_X_sq_dvd_taylorAt_int_sub_X_iff hn _).1 ⟨x, h⟩) (by omega)

/-- At `1`, the polynomial `q - 1` has the Taylor expansion `X`. -/
example {S : Set ℕ} (hS : 1 ∈ S) :
    taylorAt hS (1 : ℤ) (by simp) (fromPoly ℤ S (X - 1)) = PowerSeries.X := by
  simp

/-- The Gaussian integer `i` is a root of `Φ_4 = X ^ 2 + 1`. -/
theorem aeval_I_cyclotomic_four {R : Type*} [CommRing R] [Algebra R GaussianInt] :
    aeval (⟨0, 1⟩ : GaussianInt) (cyclotomic 4 R) = 0 := by
  rw [cyclotomic_four, map_add, map_pow, aeval_X, map_one]
  decide

/-- The coefficient of `X` in the Taylor expansion at `i` of an element of `ℤ[q]^S`, `4 ∈ S`, which
vanishes at `i` is divisible by `Φ_4′(i) = 2 i`. -/
example {S : Set ℕ} (hS : 4 ∈ S) {x : CycloCompletion ℤ S}
    (hx : evalRoot hS (⟨0, 1⟩ : GaussianInt) aeval_I_cyclotomic_four x = 0) :
    (⟨0, 2⟩ : GaussianInt) ∣ PowerSeries.coeff 1
      (taylorAt hS (⟨0, 1⟩ : GaussianInt) aeval_I_cyclotomic_four x) := by
  have h := aeval_derivative_cyclotomic_dvd_coeff_one_taylorAt hS aeval_I_cyclotomic_four
    (fun _ ↦ (cyclotomic.monic 4 ℤ).dvd_of_aeval_eq_zero (F := ℤ)
      (by simpa using cyclotomic.irreducible (n := 4) (by norm_num)) aeval_I_cyclotomic_four) hx
  have h2 : aeval (⟨0, 1⟩ : GaussianInt) (derivative (cyclotomic 4 ℤ)) = ⟨0, 2⟩ := by
    rw [cyclotomic_four, derivative_add, derivative_X_sq, derivative_one, add_zero, map_mul,
      aeval_X, aeval_C, map_ofNat]
    decide
  rwa [h2] at h

/-- Over `ℤ[i]`, the polynomial `q - i` has the Taylor expansion `X` at the root `i` of `Φ_4`,
although `Φ_4` is not separable over `ℤ[i]`. -/
example :
    taylorAt (Set.mem_singleton 4) (⟨0, 1⟩ : GaussianInt) aeval_I_cyclotomic_four
        (fromPoly GaussianInt {4} (X - C ⟨0, 1⟩)) = PowerSeries.X ∧
      ¬(cyclotomic 4 GaussianInt).Separable := by
  refine ⟨by simp, fun h ↦ ?_⟩
  have h2 := (separable_cyclotomic_iff four_ne_zero).1 h 2 Nat.prime_two (by norm_num)
    (.inr dvd_rfl)
  rw [Zsqrtd.isUnit_iff_norm_isUnit] at h2
  revert h2
  decide

/-- The polynomial `Φ_6 = X ^ 2 - X + 1` is separable over `R` if and only if `3` is invertible in
`R`. -/
example {R : Type*} [CommRing R] : (cyclotomic 6 R).Separable ↔ IsUnit (3 : R) := by
  rw [separable_cyclotomic_iff (by norm_num)]
  refine ⟨fun h ↦ by exact_mod_cast h 3 Nat.prime_three (by norm_num) (.inl (by norm_num)),
    fun h p hp hp6 h4 ↦ ?_⟩
  have hp2 : p ≠ 2 := h4.resolve_right (by norm_num)
  obtain h2 | h3 := (Nat.Prime.dvd_mul hp).1 (show p ∣ 2 * 3 from hp6)
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2) hp2
  · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h3]
    exact_mod_cast h

end TauCeti.Examples
