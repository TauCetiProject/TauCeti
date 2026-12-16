/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.TaylorProduct.JetBasis

/-!
# The jet basis of the finite Taylor quotients: reference values

At precision three the jet basis consists of the classes of `1` in order one, `1` in order two and
`u` in order one. At precision four, the two basis vectors in order three are the classes of `1` and
of the universal root `z_3`. The rank `N (N - 1) / 2` is `0`, `1` and `3` for `N = 1, 2, 3`.

A monomial of weight `N` belongs to the graded piece at `N`, not to precision `N`: the collection
with `u` in order two, of weight four, is zero at precision four and a basis vector at precision
five. In Mathlib's convention every module over the zero ring has rank one, so the rank formula
needs a nontrivial ring.
-/

public section

open Polynomial TauCeti TaylorProduct

namespace TauCeti.Examples

/-- At precision three the jet basis is `1` in order one, `1` in order two and `u` in order one. -/
theorem jetBasis_three (R : Type*) [CommRing R] :
    jetBasis R 3 ⟨(1, 0, 0), by simp⟩ = Ideal.Quotient.mk _ (Pi.single 1 1 : TaylorProduct R) ∧
    jetBasis R 3 ⟨(2, 0, 0), by simp⟩ = Ideal.Quotient.mk _ (Pi.single 2 1 : TaylorProduct R) ∧
    jetBasis R 3 ⟨(1, 1, 0), by simp⟩ =
      Ideal.Quotient.mk _ (Pi.single 1 PowerSeries.X : TaylorProduct R) := by
  simp only [jetBasis_apply, pow_zero, PowerSeries.monomial_zero_eq_C_apply, map_one,
    PowerSeries.X_eq, and_self]

/-- At precision four the basis vectors in order three are `1` and the universal root `z_3`. -/
example : jetBasis ℤ 4 ⟨(3, 0, 0), by simp⟩ =
      Ideal.Quotient.mk _ (Pi.single 3 1 : TaylorProduct ℤ) ∧
    jetBasis ℤ 4 ⟨(3, 0, 1), by simp [Nat.totient_prime Nat.prime_three]⟩ =
      Ideal.Quotient.mk _ (Pi.single 3 (PowerSeries.C (AdjoinRoot.root _)) : TaylorProduct ℤ) := by
  simp only [jetBasis_apply, pow_zero, pow_one, PowerSeries.monomial_zero_eq_C_apply, map_one,
    and_self]

/-- The rank `N (N - 1) / 2` is `0`, `1` and `3` for `N = 1, 2, 3`. -/
example : Module.finrank ℤ (TaylorProduct ℤ ⧸ weightIdeal ℤ 1) = 0 ∧
    Module.finrank ℤ (TaylorProduct ℤ ⧸ weightIdeal ℤ 2) = 1 ∧
    Module.finrank ℤ (TaylorProduct ℤ ⧸ weightIdeal ℤ 3) = 3 :=
  ⟨finrank_quotient_weightIdeal 1, finrank_quotient_weightIdeal 2, finrank_quotient_weightIdeal 3⟩

/-- The collection with `u` in order two, of weight four, is zero at precision four. -/
example :
    Ideal.Quotient.mk (weightIdeal ℤ 4) (Pi.single 2 PowerSeries.X : TaylorProduct ℤ) = 0 := by
  refine (jetBasis ℤ 4).ext_elem fun i ↦ ?_
  have hi := (mem_jetIndex.1 i.property).1
  rw [PowerSeries.X_eq, jetBasis_repr_mk, coord_single_monomial, ite_eq_right, map_zero,
    Finsupp.zero_apply]
  rintro ⟨hm, hk⟩
  rw [hm, hk] at hi
  norm_num at hi

/-- The collection with `u` in order two is a basis vector at precision five. -/
example : jetBasis ℤ 5 ⟨(2, 1, 0), by simp⟩ =
    Ideal.Quotient.mk _ (Pi.single 2 PowerSeries.X : TaylorProduct ℤ) := by
  simp only [jetBasis_apply, pow_zero, PowerSeries.X_eq]

/-- Over the zero ring the rank at precision one is `1`, not `1 (1 - 1) / 2 = 0`. -/
example : Module.finrank (ZMod 1) (TaylorProduct (ZMod 1) ⧸ weightIdeal (ZMod 1) 1) = 1 := by
  simp [Module.finrank]

end TauCeti.Examples
