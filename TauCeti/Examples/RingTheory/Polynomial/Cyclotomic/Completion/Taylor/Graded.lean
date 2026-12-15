/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Graded

/-!
# The graded Taylor map: reference values

Under the graded equivalences, the graded Taylor map at precision `N` sends the class of `g` to
`(D_{m,N/m} g(z_m))_{m ∣ N}`. At `N = 1` the constant class has scalar `D_{1,1} = 1`. At `N = 2`
the class of `q` has value `D_{2,1} z_2 = -2` in order two, and at `N = 3` the class of `q ^ 2` has
value `D_{3,1} z_3 ^ 2 = -3 - 3 z_3` in order three. Over `ℤ`, the finite Taylor map at precision
three and the joint Taylor map are injective.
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

end TauCeti.Examples
