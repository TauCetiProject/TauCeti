/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.CatalanConstant
public import TauCeti.NumberTheory.NumberField.Cyclotomic.DedekindZeta
import TauCeti.NumberTheory.DirichletCharacter.Dyadic.Classification
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Primitive

/-!
# The Dedekind zeta function of `ℚ(i)`

Let `K` be a fourth cyclotomic field over `ℚ`, that is, a copy of the Gaussian field `ℚ(i)`.
The only nonprincipal Dirichlet character modulo `4` is `χ₄`, and it is primitive, so the
cyclotomic factorization of `ζ_K` into primitive Dirichlet `L`-functions reads

`ζ_K(s) = ζ(s) L(s, χ₄)` for `Re s > 1`.

At `s = 2` this gives `ζ_{ℚ(i)}(2) = ζ(2) G`, with `G` Catalan's constant
(`TauCeti.catalanConstant`). This is the value of `ζ_{ℚ(i)}(2)` that enters the covolume
`|d_F|^(3/2) ζ_F(2) / (4π²)` of the Bianchi group `PSL₂(ℤ[i])` in Humbert's formula, where it
becomes `G / 3`.

## Main results

* `TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction_χ₄`: `ζ_K(s) = ζ(s) L(s, χ₄)`
  for `Re s > 1`.
* `TauCeti.NumberField.dedekindZeta_two_eq_riemannZeta_two_mul_catalanConstant`:
  `ζ_K(2) = ζ(2) G`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, Theorem 4.3.
-/

public section

open DirichletCharacter NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- **The Dedekind zeta function of `ℚ(i)`.** For a fourth cyclotomic field `K` over `ℚ` and
`Re s > 1`, `ζ_K(s) = ζ(s) L(s, χ₄)`. -/
theorem dedekindZeta_eq_riemannZeta_mul_LFunction_χ₄ {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      riemannZeta s * LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s := by
  have hprim : IsPrimitive (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) := conductor_χ₄_ringHomComp
  -- Every character modulo `4` has order dividing `φ(4) = 2`, so it is `1` or `χ₄`.
  have h (χ : DirichletCharacter ℂ 4) (hχ : χ ≠ 1) :
      χ = ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) :=
    (eq_one_or_eq_χ₄_of_isQuadratic (MulChar.isQuadratic_iff_sq_eq_one.mpr (by
      simpa [ZMod.card_units_eq_totient, show Nat.totient 4 = 2 by decide] using
        χ.pow_card_eq_one))).resolve_left hχ
  rw [dedekindZeta_eq_riemannZeta_mul_LFunction_primitiveCharacter
      (hprim.eq_one_iff.not.mpr (by decide)) h hs,
    hprim.LFunction_eq_primitiveCharacter_of_changeLevel_eq dvd_rfl (changeLevel_self _)]

/-- **`ζ_{ℚ(i)}(2) = ζ(2) G`.** For a fourth cyclotomic field `K` over `ℚ`, the value of the
Dedekind zeta function at `2` is `ζ(2)` times Catalan's constant `G`. -/
theorem dedekindZeta_two_eq_riemannZeta_two_mul_catalanConstant :
    dedekindZeta K 2 = riemannZeta 2 * catalanConstant := by
  rw [dedekindZeta_eq_riemannZeta_mul_LFunction_χ₄ (by norm_num), LFunction_χ₄_two]

end TauCeti.NumberField
