/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant

/-!
# Check: a square root of `3` does not lie in `ℚ_S` for `S` the places above `2`

Let `S` be a set of finite places of `ℚ` and `Ω` any field extension of `ℚ`. If `x² = a` with `a`
a squarefree integer and a prime `p ∣ a` lies below no place of `S`, then `x` does not lie in the
maximal extension `ℚ_S` unramified outside `S`: the field `ℚ(x)` has discriminant
`fundamentalDiscriminant a`
(`TauCeti.Multiquadratic.discr_adjoin_singleton_eq_fundamentalDiscriminant`), a multiple of `a`,
so `p` ramifies in it (`NumberField.not_dvd_discr_iff_isUnramifiedIn`).

For `S` the places above `2` this applies to every odd prime `p ∣ a`. In particular a root `x` of
`X² - 3` does not lie in `ℚ_S`: `ℚ(x) ≅ ℚ(√3)` has discriminant `12`, and `3 ∉ S`. This is the
counterpart of the roots `i`, `√2` that do lie in `ℚ_S` (`Examples/NumberTheory/NumberField/
RestrictedRamification/Roots.lean`).
-/

public section

open IntermediateField IsDedekindDomain

open scoped NumberField

namespace TauCeti.Examples.RestrictedRamification

open TauCeti.Multiquadratic TauCeti.RestrictedRamification

variable {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {x : Ω}

/-- **A prime dividing a squarefree radicand keeps the root out of `ℚ_S`.** If `x² = a` with `a` a
squarefree integer, and a prime `p ∣ a` lies below no place of `S`, then `x ∉ ℚ_S`: `p` divides
the discriminant `fundamentalDiscriminant a` of `ℚ(x)`, so it ramifies there. -/
theorem notMem_maxUnramifiedOutside_of_sq_eq_of_dvd {S : Set (HeightOneSpectrum (𝓞 ℚ))} {a : ℤ}
    (hsf : Squarefree a) (hx : x ^ 2 = a) {p : ℕ} (hp : p.Prime) (hpa : (p : ℤ) ∣ a)
    (hS : ∀ v ∈ S, (p : 𝓞 ℚ) ∉ v.asIdeal) :
    x ∉ maxUnramifiedOutside ℚ Ω S := by
  -- The `ℚ`-algebra structure on `Ω` is unique; use the canonical one of a characteristic-zero
  -- field, in which the discriminant of `ℚ(x)` is computed below.
  have := algebraRat.charZero Ω
  obtain rfl : ‹Algebra ℚ Ω› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have hp' := Nat.prime_iff_prime_int.1 hp
  refine notMem_maxUnramifiedOutside_of_not_isUnramifiedIn hp hS ?_
  have hx' : x ^ 2 = algebraMap ℤ Ω a := by rw [hx, eq_intCast]
  -- `a ≠ 1` as `p ∣ a`, so `a` is not a rational square and `ℚ(x)` has discriminant
  -- `fundamentalDiscriminant a`.
  have hd := discr_adjoin_singleton_eq_fundamentalDiscriminant hsf hx'
    (not_isSquare_intCast_of_squarefree_of_ne_one hsf (by rintro rfl; exact hp'.not_dvd_one hpa))
  extract_lets hint at hd
  have hfin := adjoin.finiteDimensional hint
  have : NumberField ℚ⟮x⟯ := { to_finiteDimensional := hfin }
  -- `p ∣ a ∣ fundamentalDiscriminant a`, so `p` ramifies over `ℤ`.
  obtain ⟨c, -, hc⟩ := exists_sq_mul_eq_fundamentalDiscriminant a
  rw [← NumberField.not_dvd_discr_iff_isUnramifiedIn ℚ⟮x⟯ (𝓞 ℚ⟮x⟯) hp', not_not, hd, ← hc]
  exact hpa.mul_left _

/-- **An odd prime dividing a squarefree radicand keeps the root out of `ℚ_S`, `S` the places
above `2`.** If `x² = a` with `a` a squarefree integer and an odd prime `p` divides `a`, then
`x ∉ ℚ_S`: no place above `2` lies above `p`. -/
theorem notMem_maxUnramifiedOutside_two_of_dvd {a : ℤ} (hsf : Squarefree a) (hx : x ^ 2 = a)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hpa : (p : ℤ) ∣ a) :
    x ∉ maxUnramifiedOutside ℚ Ω {v | (2 : 𝓞 ℚ) ∈ v.asIdeal} := by
  obtain ⟨m, rfl⟩ := hodd
  refine notMem_maxUnramifiedOutside_of_sq_eq_of_dvd hsf hx hp hpa
    fun v h2 hpv ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  -- `2 ∈ v` and `2m + 1 ∈ v` give `1 ∈ v`.
  convert sub_mem hpv (v.asIdeal.mul_mem_left (m : 𝓞 ℚ) h2) using 1
  push_cast
  ring

/-- **A root of `X² - 3` does not lie in `ℚ_S`, `S` the places above `2`**: `3` ramifies in
`ℚ(√3)`, since it divides the discriminant `12`, and the place `3` is not in `S`. -/
theorem notMem_maxUnramifiedOutside_two_of_sq_eq_three (hx : x ^ 2 = 3) :
    x ∉ maxUnramifiedOutside ℚ Ω {v | (2 : 𝓞 ℚ) ∈ v.asIdeal} :=
  notMem_maxUnramifiedOutside_two_of_dvd (a := 3) Int.prime_three.squarefree
    (by exact_mod_cast hx) Nat.prime_three ⟨1, rfl⟩ dvd_rfl

end TauCeti.Examples.RestrictedRamification
