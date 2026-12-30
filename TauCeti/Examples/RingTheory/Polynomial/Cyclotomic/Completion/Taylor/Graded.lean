/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Graded

import Mathlib.Data.Nat.Factorial.NatCast
import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Comaximal

/-!
# The graded Taylor map: reference values

Under the graded equivalences, the graded Taylor map at precision `N` sends the class of `g` to
`(D_{m,N/m} g(z_m))_{m ∣ N}`. At `N = 1` the constant class has scalar `D_{1,1} = 1`. At `N = 2`
the class of `q` has value `D_{2,1} z_2 = -2` in order two, and at `N = 3` the class of `q ^ 2` has
value `D_{3,1} z_3 ^ 2 = -3 - 3 z_3` in order three. Over `ℤ`, the finite Taylor map at precision
three and the joint Taylor map are injective.

Over `ℚ`, where every factorial is a unit, the finite Taylor maps are bijective, and the rational
Taylor isomorphism sends `q`, `q ^ 2` and `1 - q` to `(z_m (1 - u))_m`,
`(z_m ^ 2 (1 - 2u + u ^ 2))_m` and `(1 - z_m + z_m u)_m`. It is a homeomorphism for the product
topology on the coefficients, with discrete `A_m(ℚ)`. Over `ℤ` the finite Taylor map at precision
two is bijective too, as `1! = 1`, but at precision three it is not surjective: `2! = 2` is not a
unit, and a multiple of `Φ_1` is not coprime to `Φ_2`. So over `ℤ` the joint Taylor map is not
surjective either.
-/

public section

open Polynomial TauCeti TauCeti.CycloCompletion TauCeti.TaylorProduct

namespace TauCeti.Examples

/-- At `N = 1`, the constant class has scalar one, `D_{1,1} = 1`. -/
example : gradedEquiv ℤ 1 (gradedIota ℤ 1 (factorialGradedMap ℤ 1 1)) ⟨1, dvd_rfl⟩ = 1 := by
  rw [gradedEquiv_gradedIota_factorialGradedMap]
  dsimp only
  rw [PNat.val_ofNat]
  simp [leadingTaylorFactor_one]

/-- At `N = 2`, the class of `q` has value `D_{2,1} z_2 = 2 · (-1) = -2` in order two. -/
example : gradedEquiv ℤ 2 (gradedIota ℤ 2 (factorialGradedMap ℤ 2 X)) ⟨2, dvd_rfl⟩ = -2 := by
  have hz : AdjoinRoot.mk (cyclotomic 2 ℤ) X = -1 := by
    rw [← map_one (AdjoinRoot.mk _), ← map_neg, AdjoinRoot.mk_eq_mk, cyclotomic_two,
      sub_neg_eq_add]
  rw [gradedEquiv_gradedIota_factorialGradedMap]
  dsimp only
  rw [PNat.val_ofNat, hz]
  simp [leadingTaylorFactor_one]

/-- At `N = 3`, the class of `q ^ 2` has value `D_{3,1} z_3 ^ 2 = 3 (-1 - z_3)` in order three,
as `Φ_3 = q ^ 2 + q + 1`. -/
example : gradedEquiv ℤ 3 (gradedIota ℤ 3 (factorialGradedMap ℤ 3 (X ^ 2))) ⟨3, dvd_rfl⟩ =
    -3 - 3 * AdjoinRoot.root _ := by
  have hz : AdjoinRoot.mk (cyclotomic 3 ℤ) (X ^ 2) = -1 - AdjoinRoot.root (cyclotomic 3 ℤ) := by
    rw [← AdjoinRoot.mk_X, ← map_one (AdjoinRoot.mk _), ← map_neg, ← map_sub,
      AdjoinRoot.mk_eq_mk, cyclotomic_prime ℤ 3]
    exact ⟨1, by simp [Finset.sum_range_succ]; ring⟩
  rw [gradedEquiv_gradedIota_factorialGradedMap]
  dsimp only
  rw [PNat.val_ofNat, hz]
  simp [leadingTaylorFactor_one]
  ring

/-- Over `ℤ`, the finite Taylor map at precision three is injective, as `2! = 2 ≠ 0`. -/
example : Function.Injective (finiteIota ℤ 3) :=
  finiteIota_injective (IsRegular.of_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))).left

/-- Over `ℤ`, the joint Taylor map is injective. -/
example : Function.Injective (iota ℤ) :=
  iota_injective ℤ

/-- Over `ℚ`, every finite Taylor map is bijective. -/
example (N : ℕ) : Function.Bijective (finiteIota ℚ N) :=
  finiteIota_bijective (IsUnit.natCast_factorial_of_algebra ℚ _)

/-- Over `ℚ`, the rational Taylor isomorphism sends `q` to `(z_m (1 - u))_m`. -/
example (m : ℕ+) :
    iotaEquiv ℚ (IsUnit.natCast_factorial_of_algebra ℚ) (fromPoly ℚ _ X) m =
      PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) ℚ)) * (1 - PowerSeries.X) := by
  rw [iotaEquiv_apply, iota_fromPoly_X]

/-- Over `ℚ`, the rational Taylor isomorphism sends `q ^ 2` to `(z_m ^ 2 (1 - 2u + u ^ 2))_m`. -/
example (m : ℕ+) :
    iotaEquiv ℚ (IsUnit.natCast_factorial_of_algebra ℚ) (fromPoly ℚ _ (X ^ 2)) m =
      PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) ℚ) ^ 2) *
        (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2) := by
  rw [iotaEquiv_apply, iota_fromPoly, map_pow, aeval_X, map_pow]
  ring

/-- Over `ℚ`, the rational Taylor isomorphism sends `1 - q` to `(1 - z_m + z_m u)_m`. -/
example (m : ℕ+) :
    iotaEquiv ℚ (IsUnit.natCast_factorial_of_algebra ℚ) (fromPoly ℚ _ (1 - X)) m =
      1 - PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) ℚ)) +
        PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) ℚ)) * PowerSeries.X := by
  rw [iotaEquiv_apply, iota_fromPoly, map_sub, map_one, aeval_X]
  ring

open scoped PowerSeries.WithPiTopology in
/-- Over `ℚ`, the rational Taylor isomorphism is a homeomorphism for the product topology on the
coefficients, with the discrete topology on each `A_m(ℚ)`. -/
example :
    letI (m : ℕ+) : TopologicalSpace (AdjoinRoot (cyclotomic (m : ℕ) ℚ)) := ⊥
    IsHomeomorph (iotaEquiv ℚ (IsUnit.natCast_factorial_of_algebra ℚ)) := by
  let _ (m : ℕ+) : TopologicalSpace (AdjoinRoot (cyclotomic (m : ℕ) ℚ)) := ⊥
  have (m : ℕ+) : DiscreteTopology (AdjoinRoot (cyclotomic (m : ℕ) ℚ)) := ⟨rfl⟩
  exact isHomeomorph_iff_exists_inverse.2 ⟨continuous_iotaEquiv _, _, AlgEquiv.symm_apply_apply _,
    AlgEquiv.apply_symm_apply _, continuous_iotaEquiv_symm _⟩

/-- Over `ℤ`, the finite Taylor map at precision two is bijective, as `1! = 1` is a unit. -/
example : Function.Bijective (finiteIota ℤ 2) :=
  finiteIota_bijective (by simp)

/-- Over `ℤ`, the finite Taylor map at precision three is not surjective, as `2! = 2` is not a unit.
The class of the collection with constant term `1` in order two and `0` in the other orders is not
reached: a polynomial `g` with these coefficients of weight less than three would be a multiple of
`Φ_1` and be `1` modulo `Φ_2`, but `Φ_1` and `Φ_2` are not coprime. Hence the joint Taylor map is
not surjective either. -/
example : ¬Function.Surjective (finiteIota ℤ 3) ∧ ¬Function.Surjective (iota ℤ) := by
  have hfin : ¬Function.Surjective (finiteIota ℤ 3) := by
    intro h
    obtain ⟨y, hy⟩ := h (Ideal.Quotient.mk _ (Pi.single 2 1))
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [finiteIota_mk, PowerSeries.quotientMk_weightIdeal_eq_iff_coeff_eq] at hy
    -- The constant coefficient in order `m` is the class of `g` modulo `Φ_m`.
    have hc (m : ℕ+) (hm : (m : ℕ) < 3) : AdjoinRoot.mk (cyclotomic m ℤ) g =
        PowerSeries.coeff 0 ((Pi.single 2 1 : TaylorProduct ℤ) m) := by
      rw [← coeff_zero_polyTaylor, ← Polynomial.coeff_coe]
      exact hy m 0 (by simpa using hm)
    have h1 : AdjoinRoot.mk (cyclotomic 1 ℤ) g = 0 :=
      (hc 1 (by norm_num)).trans (by rw [Pi.single_eq_of_ne (by decide), map_zero]; rfl)
    have h2 : AdjoinRoot.mk (cyclotomic 2 ℤ) g = 1 :=
      (hc 2 (by norm_num)).trans (by rw [Pi.single_eq_same, PowerSeries.coeff_zero_one]; rfl)
    have hg : IsCoprime (cyclotomic 2 ℤ) g :=
      AdjoinRoot.isUnit_mk_iff_isCoprime.1 (h2 ▸ isUnit_one)
    exact not_isCoprime_cyclotomic_one_two
      (hg.of_isCoprime_of_dvd_right (AdjoinRoot.mk_eq_zero.1 h1)).symm
  refine ⟨hfin, fun h ↦ hfin fun z ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, rfl⟩ := h t
  exact ⟨_, finiteIota_quotientFactorialIdealAlgEquiv_mk 3 x⟩

end TauCeti.Examples
