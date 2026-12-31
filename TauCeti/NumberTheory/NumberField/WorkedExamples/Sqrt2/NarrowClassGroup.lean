/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.SumTwoSquares
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.Units

/-!
# The narrow class group of `ℚ(√2)`

Let `K = ℚ(√2)` be presented by an algebraic integer `θ` with `θ² = 2`, and write `J = [θ]⁺`
for the narrow class of the principal ideal `(θ)`. The prime-divisor obstruction is absent for
`ℚ(√2)`, whose discriminant is `8`. The element `1 + θ` is a unit of norm `-1`
(`TauCeti.NumberField.Sqrt2.isUnit_one_add` and `TauCeti.NumberField.Sqrt2.norm_one_add`).
Consequently `J = 1`: the narrow and ordinary class groups of `ℚ(√2)` agree.

## Main results

* `TauCeti.Multiquadratic.mkPrincipal_gen_eq_one_of_minpoly_eq_X_sq_sub_two`: the unit `1 + θ`
  has norm `-1`, so `J = 1`.

## References

* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*, Ann. of
  Math. 184 (2016), §2, pp. 950–951, and §4, p. 960.
-/

public section

open Polynomial NumberField
open scoped NumberField

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

/-- **The narrow class of `(√2)` is trivial.** Let `K` be a number field and `θ` an algebraic
integer with `minpoly ℤ θ = X² − 2` (`hmin`), and suppose `θ` generates `K` over `ℚ` (`hgen`). The
unit `1 + θ` of `K = ℚ(√2)` has norm `-1`, so the narrow class `[θ]⁺` of the ideal `(θ)` is `1`. -/
theorem mkPrincipal_gen_eq_one_of_minpoly_eq_X_sq_sub_two
    (hmin : minpoly ℤ θ = X ^ 2 - C (2 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin)) = 1 :=
  (NarrowClassGroup.mkPrincipal_gen_eq_one_iff_exists_norm_eq_neg_one hmin hgen (by norm_num)).mpr
    ((TauCeti.NumberField.Sqrt2.exists_unit_eq_one_add_and_norm_eq_neg_one
      (by rw [hmin, map_ofNat]) hgen).imp fun _ hu => hu.2)

end TauCeti.Multiquadratic
