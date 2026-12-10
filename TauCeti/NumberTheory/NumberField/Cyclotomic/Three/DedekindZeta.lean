/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.CatalanConstant
public import TauCeti.NumberTheory.NumberField.Cyclotomic.DedekindZeta
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Primitive
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The Dedekind zeta function of `ℚ(√-3)`

Let `K` be a third cyclotomic field over `ℚ`, that is, a copy of the Eisenstein field
`ℚ(ω) = ℚ(√-3)`. The only nonprincipal Dirichlet character modulo `3` is the Legendre symbol
`(· / 3)`, the quadratic character `χ₋₃` of `ℚ(√-3)`, and it is primitive since `3` is prime. So
the cyclotomic factorization of `ζ_K` into primitive Dirichlet `L`-functions reads

`ζ_K(s) = ζ(s) L(s, χ₋₃)` for `Re s > 1`.

At `s = 2` this gives `ζ_{ℚ(√-3)}(2) = ζ(2) L(2, χ₋₃)`, with `L(2, χ₋₃)` the constant
`TauCeti.lchi3`. This is the value of `ζ_{ℚ(√-3)}(2)` that enters the covolume
`|d_F|^(3/2) ζ_F(2) / (4π²)` of the Bianchi group `PSL₂(ℤ[ω])` in Humbert's formula, where it
becomes `√3 L(2, χ₋₃) / 8`.

## Main results

* `TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction_quadraticChar_zmod_three`:
  `ζ_K(s) = ζ(s) L(s, χ₋₃)` for `Re s > 1`.
* `TauCeti.NumberField.dedekindZeta_two_eq_riemannZeta_two_mul_lchi3`:
  `ζ_K(2) = ζ(2) L(2, χ₋₃)`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, Theorem 4.3.
-/

public section

open DirichletCharacter NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- **The Dedekind zeta function of `ℚ(√-3)`.** For a third cyclotomic field `K` over `ℚ` and
`Re s > 1`, `ζ_K(s) = ζ(s) L(s, χ₋₃)`, where `χ₋₃` is the Legendre symbol `(· / 3)`. -/
theorem dedekindZeta_eq_riemannZeta_mul_LFunction_quadraticChar_zmod_three {s : ℂ}
    (hs : 1 < s.re) :
    dedekindZeta K s =
      riemannZeta s * LFunction ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)) s := by
  have hne : (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ) ≠ 1 :=
    quadraticChar_ringHomComp_ne_one (by rw [ZMod.ringChar_zmod_n]; decide) (by simp)
  have hprim := isPrimitive_of_ne_one_of_prime Nat.prime_three hne
  -- Every character modulo `3` has order dividing `φ(3) = 2`, so it is `1` or `(· / 3)`.
  have h (χ : DirichletCharacter ℂ 3) (hχ : χ ≠ 1) :
      χ = (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ) :=
    ((MulChar.isQuadratic_iff_eq_one_or_eq_quadraticChar χ).mp
      (MulChar.isQuadratic_iff_sq_eq_one.mpr (by
        simpa [ZMod.card_units_eq_totient, Nat.totient_prime Nat.prime_three] using
          χ.pow_card_eq_one))).resolve_left hχ
  rw [dedekindZeta_eq_riemannZeta_mul_LFunction_primitiveCharacter hne h hs,
    hprim.LFunction_eq_primitiveCharacter_of_changeLevel_eq dvd_rfl (changeLevel_self _)]

/-- **`ζ_{ℚ(√-3)}(2) = ζ(2) L(2, χ₋₃)`.** For a third cyclotomic field `K` over `ℚ`, the value of
the Dedekind zeta function at `2` is `ζ(2)` times `L(2, χ₋₃)` (`TauCeti.lchi3`). -/
theorem dedekindZeta_two_eq_riemannZeta_two_mul_lchi3 :
    dedekindZeta K 2 = riemannZeta 2 * lchi3 := by
  rw [dedekindZeta_eq_riemannZeta_mul_LFunction_quadraticChar_zmod_three (by norm_num),
    LFunction_quadraticChar_zmod_three_two]

end TauCeti.NumberField
