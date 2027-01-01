/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Finite

/-!
# The finite Taylor maps: reference values

Reducing from strict precision four to three, the finite Taylor maps keep the polynomial Taylor
families of `q`, `q ^ 2` and `1 - q`. Reducing the coefficients modulo two, the factorial quotient
map `ℤ[q]/(P_2) → 𝔽_2[q]/(P_2)` sends `q`, `2 q` and `1 - q` to `q`, `0` and `1 + q`. Accordingly
the finite Taylor family of `q` at precision three goes to that of `q`, that of `2 q` vanishes,
and that of `1 - q` goes to that of `1 + q`.
-/

public section

open Polynomial TauCeti TauCeti.CycloCompletion TauCeti.TaylorProduct

namespace TauCeti.Examples

/-- From strict precision four to three, the transitions keep the class of `q`: the finite Taylor
map at precision three sends it to the reduction of its image at precision four. -/
example : Ideal.Quotient.factorₐ ℤ (PowerSeries.weightIdeal_antitone (show 3 ≤ 4 by norm_num))
    (finiteIota ℤ 4 (AdjoinRoot.mk _ X)) = finiteIota ℤ 3 (AdjoinRoot.mk _ X) := by
  rw [factorₐ_finiteIota (by norm_num), AdjoinRoot.algHomOfDvd_mk]

/-- From strict precision four to three, the transitions keep the class of `q ^ 2`. -/
example : Ideal.Quotient.factorₐ ℤ (PowerSeries.weightIdeal_antitone (show 3 ≤ 4 by norm_num))
    (finiteIota ℤ 4 (AdjoinRoot.mk _ (X ^ 2))) = finiteIota ℤ 3 (AdjoinRoot.mk _ (X ^ 2)) := by
  rw [factorₐ_finiteIota (by norm_num), AdjoinRoot.algHomOfDvd_mk]

/-- From strict precision four to three, the transitions keep the class of `1 - q`. -/
example : Ideal.Quotient.factorₐ ℤ (PowerSeries.weightIdeal_antitone (show 3 ≤ 4 by norm_num))
    (finiteIota ℤ 4 (AdjoinRoot.mk _ (1 - X))) = finiteIota ℤ 3 (AdjoinRoot.mk _ (1 - X)) := by
  rw [factorₐ_finiteIota (by norm_num), AdjoinRoot.algHomOfDvd_mk]

/-- Modulo two, the factorial quotient map `ℤ[q]/(P_2) → 𝔽_2[q]/(P_2)` sends `q` to `q`. -/
example : AdjoinRoot.map (Int.castRingHom (ZMod 2)) (factorialPoly ℤ 2) (factorialPoly (ZMod 2) 2)
    (map_factorialPoly _ 2).symm.dvd (AdjoinRoot.mk _ X) = AdjoinRoot.mk _ X := by
  rw [AdjoinRoot.map_mk, Polynomial.map_X]

/-- Modulo two, the factorial quotient map `ℤ[q]/(P_2) → 𝔽_2[q]/(P_2)` kills `2 q`. -/
example : AdjoinRoot.map (Int.castRingHom (ZMod 2)) (factorialPoly ℤ 2) (factorialPoly (ZMod 2) 2)
    (map_factorialPoly _ 2).symm.dvd (AdjoinRoot.mk _ (2 * X)) = 0 := by
  rw [AdjoinRoot.map_mk, Polynomial.map_mul, Polynomial.map_ofNat,
    CharTwo.two_eq_zero (R := (ZMod 2)[X]), zero_mul, map_zero]

/-- Modulo two, the factorial quotient map `ℤ[q]/(P_2) → 𝔽_2[q]/(P_2)` sends `1 - q` to
`1 + q`. -/
example : AdjoinRoot.map (Int.castRingHom (ZMod 2)) (factorialPoly ℤ 2) (factorialPoly (ZMod 2) 2)
    (map_factorialPoly _ 2).symm.dvd (AdjoinRoot.mk _ (1 - X)) = AdjoinRoot.mk _ (1 + X) := by
  rw [AdjoinRoot.map_mk, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, sub_eq_add_neg,
    CharTwo.neg_eq]

/-- Modulo two, the finite Taylor family of `q` at precision three goes to that of `q`. -/
example : Ideal.quotientMap (weightIdeal (ZMod 2) 3) (TaylorProduct.map (Int.castRingHom _))
    (weightIdeal_le_comap _ 3) (finiteIota ℤ 3 (AdjoinRoot.mk _ X)) =
      finiteIota (ZMod 2) 3 (AdjoinRoot.mk _ X) := by
  rw [quotientMap_finiteIota, AdjoinRoot.map_mk, Polynomial.map_X]

/-- Modulo two, the finite Taylor family of `2 q` at precision three vanishes. -/
example : Ideal.quotientMap (weightIdeal (ZMod 2) 3) (TaylorProduct.map (Int.castRingHom _))
    (weightIdeal_le_comap _ 3) (finiteIota ℤ 3 (AdjoinRoot.mk _ (2 * X))) = 0 := by
  rw [quotientMap_finiteIota, AdjoinRoot.map_mk, Polynomial.map_mul, Polynomial.map_ofNat,
    CharTwo.two_eq_zero (R := (ZMod 2)[X]), zero_mul, map_zero, map_zero]

/-- Modulo two, the finite Taylor family of `1 - q` at precision three goes to that of `1 + q`. -/
example : Ideal.quotientMap (weightIdeal (ZMod 2) 3) (TaylorProduct.map (Int.castRingHom _))
    (weightIdeal_le_comap _ 3) (finiteIota ℤ 3 (AdjoinRoot.mk _ (1 - X))) =
      finiteIota (ZMod 2) 3 (AdjoinRoot.mk _ (1 + X)) := by
  rw [quotientMap_finiteIota, AdjoinRoot.map_mk, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_X, sub_eq_add_neg, CharTwo.neg_eq]

end TauCeti.Examples
