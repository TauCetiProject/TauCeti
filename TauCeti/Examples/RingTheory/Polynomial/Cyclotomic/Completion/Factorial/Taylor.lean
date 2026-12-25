/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Taylor

import TauCeti.Algebra.Polynomial.Coeff.List
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Root values and Taylor coefficients of factorial series: reference values

Kontsevich's element `F = ∑_{n ≥ 0} P_n` of the full completion over `ℤ` takes the values
`F(1) = 1` and `F(-1) = 3` in every ring (`TauCeti.CycloCompletion.evalRoot_one_kontsevich` and
`TauCeti.CycloCompletion.evalRoot_neg_one_kontsevich`). At every root `ζ` of `Φ_3` in any ring, for
instance the universal root of `ℤ[q]/(Φ_3)`, it takes the value `5 - ζ`
(`TauCeti.CycloCompletion.evalRoot_kontsevich_of_cyclotomic_three`). Likewise `F(ζ) = 8 - 3ζ` at
every root of `Φ_4`, for instance `F(i) = 8 - 3i` at the complex root `i`, `F(ζ) = 9 - 5ζ - 3ζ²`
at every root of `Φ_5` and `F(ζ) = 17 - 13ζ` at every root of `Φ_6`
(`TauCeti.CycloCompletion.evalRoot_kontsevich_of_cyclotomic_four`,
`evalRoot_kontsevich_of_cyclotomic_five` and `evalRoot_kontsevich_of_cyclotomic_six`). Each value
is a sum over the first `n` terms at a root of `Φ_n`.

Its Taylor expansion at `1` has the coefficients `1, -1, 2, -5, 15, -53, 217, -1014, 5335, -31240`
below degree `10`, the Fishburn numbers up to sign
(`TauCeti.CycloCompletion.trunc_taylorAt_one_kontsevich`), at `-1` the coefficients
`3, 11, 72, 635, 7085, 95911, 1528541` below degree `7`
(`TauCeti.CycloCompletion.trunc_taylorAt_neg_one_kontsevich`), and at a root `ζ` of `Φ_3` the
coefficients `5 - ζ`, `49 + 40 ζ`, `128 + 693 ζ` below degree `3`
(`TauCeti.CycloCompletion.trunc_taylorAt_kontsevich_of_cyclotomic_three`). The terms `P_m` with
`m < n (k + 1)` suffice for the `k`th coefficient at a root of `Φ_n`: `m ≤ k` at `1` and
`m ≤ 2 k + 1` at `-1`. In characteristic two a shorter truncation can suffice, as `Φ_2 = q + 1`
divides `P_1 = 1 - q` over `𝔽_2`.

These coefficients are computed by a recursion on lists,
`TauCeti.factorialTaylorList`, which also admits coefficients that are not constant: at `-1` the
expansion of `∑ q ^ m P_m = q⁻¹` begins `-1 - X - X ^ 2 - X ^ 3`.

Zagier tabulates these values at the roots of unity of orders one to four (§5). He gives the
expansions of `F(ζ (1 - x))` at `ζ = 1` (§2, (24)) and at `ζ = -1` (§5). At `-1` his `x` is our
`X = q + 1`; at `1` it is `-X`.

## References

* D. Zagier, *Vassiliev invariants and a strange identity related to the Dedekind eta-function*,
  Topology **40** (2001), 945–960, §§2 and 5.
* The On-Line Encyclopedia of Integer Sequences, A022493 (the Fishburn numbers).
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- `F(1) = 1`, `F(-1) = 3` and `F(i) = 8 - 3i`, the last at the complex root `i` of `Φ_4`. -/
example :
    evalRoot (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℂ) (by simp) (kontsevich ℤ) = 1 ∧
      evalRoot (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℂ) (by simp) (kontsevich ℤ) = 3 ∧
      evalRoot (S := {n | 0 < n}) (n := 4) (by simp) Complex.I
          Complex.isPrimitiveRoot_I.aeval_cyclotomic (kontsevich ℤ) = 8 - 3 * Complex.I :=
  ⟨evalRoot_one_kontsevich, evalRoot_neg_one_kontsevich,
    evalRoot_kontsevich_of_cyclotomic_four _ _⟩

/-- In characteristic two the cutoff `n ≤ N` is not needed: `Φ_2 = q + 1` divides `P_1 = 1 - q`
over `𝔽_2`, so the value of a factorial series at a root of `Φ_2` is its first term. -/
example : cyclotomic 2 (ZMod 2) ∣ factorialPoly (ZMod 2) 1 := by
  simpa only [cyclotomic_two, factorialPoly_one, CharTwo.sub_eq_add, add_comm] using
    (dvd_rfl : (X + 1 : (ZMod 2)[X]) ∣ X + 1)

/-- The Taylor coefficients of `F` at `1` in degrees `0`, `1` and `9`. -/
example :
    PowerSeries.coeff 0
        (taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ)) = 1 ∧
      PowerSeries.coeff 1
        (taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ)) = -1 ∧
      PowerSeries.coeff 9
        (taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ)) =
          -31240 :=
  ⟨coeff_taylorAt_one_kontsevich (by norm_num), coeff_taylorAt_one_kontsevich (by norm_num),
    coeff_taylorAt_one_kontsevich (by norm_num)⟩

/-- The Taylor expansion of `F` at `-1` begins `3 + 11 X + 72 X ^ 2`. -/
example :
    PowerSeries.coeff 0
        (taylorAt (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℤ) (by simp) (kontsevich ℤ)) = 3 ∧
      PowerSeries.coeff 1
        (taylorAt (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℤ) (by simp) (kontsevich ℤ)) = 11 ∧
      PowerSeries.coeff 2
          (taylorAt (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℤ) (by simp) (kontsevich ℤ)) =
        72 :=
  ⟨coeff_taylorAt_neg_one_kontsevich (by norm_num), coeff_taylorAt_neg_one_kontsevich (by norm_num),
    coeff_taylorAt_neg_one_kontsevich (by norm_num)⟩

/-- At the universal root `z` of `Φ_3`, the coefficient of `X` in the Taylor expansion of `F` is
`49 + 40 z`. -/
example :
    PowerSeries.coeff 1 (taylorAt (S := {n | 0 < n}) (n := 3) (by simp) _
      (aeval_root_cyclotomic ℤ ℤ 3) (kontsevich ℤ)) =
        49 + 40 * AdjoinRoot.root (cyclotomic 3 ℤ) := by
  simp [coeff_taylorAt_kontsevich_of_cyclotomic_three]

/-- Coefficients that are not constant: at `-1` the factorial series `∑ q ^ m P_m`, the inverse of
`q = -(1 - X)`, has the Taylor expansion `-1 - X - X ^ 2 - X ^ 3` below degree `4`. -/
example :
    PowerSeries.trunc 4 (taylorAt (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℤ) (by simp)
      (factorialSeries fun m ↦ (X ^ m : ℤ[X]))) = -1 - X - X ^ 2 - X ^ 3 := by
  rw [trunc_taylorAt_factorialSeries_eq_map_ofCoeffList (RingHom.id ℤ) (z := -1) (ζ := -1)
      (RingHom.id_apply _) (N := 8) (l := fun m ↦ List.replicate m 0 ++ [1]) _ _
      (cyclotomic_pow_dvd_factorialPoly (by norm_num)) fun m _ ↦ by simp [ofCoeffList_cons],
    (by decide +kernel : factorialTaylorList (-1 : ℤ) 4 8 (fun m ↦ List.replicate m 0 ++ [1]) =
      [-1, -1, -1, -1])]
  simp [ofCoeffList_cons]
  ring

end TauCeti.Examples
