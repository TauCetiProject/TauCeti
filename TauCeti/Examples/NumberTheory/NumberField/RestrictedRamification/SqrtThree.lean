/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Quadratic

/-!
# Check: an odd prime dividing a squarefree radicand keeps its square root out of `ℚ_S`

Let `S` be the set of finite places of `ℚ` above `2` and `Ω` any field extension of `ℚ`. If
`x² = a` with `a` a squarefree integer and an odd prime `p` divides `a`, then `x` does not lie in
the maximal extension `ℚ_S` unramified outside `S`: no place above `2` lies above `p`, so this is
the case `S` = places above `2` of
`TauCeti.RestrictedRamification.notMem_maxUnramifiedOutside_of_sq_eq_of_dvd`.

In particular a root `x` of `X² - 3` does not lie in `ℚ_S`: `ℚ(x) ≅ ℚ(√3)` has discriminant `12`,
and `3 ∉ S`. This is the counterpart of the roots `i`, `√2`, `√-2` that do lie in `ℚ_S`
(`Examples/NumberTheory/NumberField/RestrictedRamification/Roots.lean`).
-/

public section

open scoped NumberField

namespace TauCeti.Examples.RestrictedRamification

open TauCeti.RestrictedRamification

variable {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {x : Ω}

/-- **An odd prime dividing a squarefree radicand keeps the root out of `ℚ_S`, `S` the places
above `2`.** If `x² = a` with `a` a squarefree integer and an odd prime `p` divides `a`, then
`x ∉ ℚ_S`: no place above `2` lies above `p`. -/
theorem notMem_maxUnramifiedOutside_two_of_sq_eq_of_dvd {a : ℤ} (hsf : Squarefree a)
    (hx : x ^ 2 = a) {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hpa : (p : ℤ) ∣ a) :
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
  notMem_maxUnramifiedOutside_two_of_sq_eq_of_dvd (a := 3) Int.prime_three.squarefree
    (by exact_mod_cast hx) Nat.prime_three ⟨1, rfl⟩ dvd_rfl

end TauCeti.Examples.RestrictedRamification
