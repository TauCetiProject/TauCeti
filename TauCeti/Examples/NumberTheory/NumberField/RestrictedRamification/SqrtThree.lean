/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Quadratic

/-!
# Check: a square root of `3` does not lie in `ℚ_S` for `S` the places above `2`

Let `S` be the set of finite places of `ℚ` above `2` and `Ω` any field extension of `ℚ`. A root
`x` of `X² - 3` in `Ω` does not lie in the maximal extension `ℚ_S` unramified outside `S`: `3`
divides the squarefree radicand `3` and lies below no place above `2`, so this is a case of
`TauCeti.RestrictedRamification.notMem_maxUnramifiedOutside_of_sq_eq_of_dvd` (`ℚ(x) ≅ ℚ(√3)` has
discriminant `12`, and `3 ∉ S`). This is the counterpart of the roots `i`, `√2`, `√-2` that do lie
in `ℚ_S` (`Examples/NumberTheory/NumberField/RestrictedRamification/Roots.lean`).
-/

public section

open scoped NumberField

namespace TauCeti.Examples.RestrictedRamification

open TauCeti.RestrictedRamification

variable {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {x : Ω}

/-- **A root of `X² - 3` does not lie in `ℚ_S`, `S` the places above `2`**: `3` ramifies in
`ℚ(√3)`, since it divides the discriminant `12`, and the place `3` is not in `S`. -/
theorem notMem_maxUnramifiedOutside_two_of_sq_eq_three (hx : x ^ 2 = 3) :
    x ∉ maxUnramifiedOutside ℚ Ω {v | (2 : 𝓞 ℚ) ∈ v.asIdeal} :=
  notMem_maxUnramifiedOutside_of_sq_eq_of_dvd (a := 3) Int.prime_three.squarefree
    (by exact_mod_cast hx) Nat.prime_three dvd_rfl
    -- `2 ∈ v` and `3 ∈ v` give `1 = 3 - 2 ∈ v`.
    fun v h2 h3 ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
      convert sub_mem h3 h2 using 1
      norm_num))

end TauCeti.Examples.RestrictedRamification
