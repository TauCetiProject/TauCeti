/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.OddPrimary
import Mathlib.NumberTheory.Cyclotomic.Gal
import TauCeti.NumberTheory.Cyclotomic.WInvariant.Finite

/-!
# Checks for the primary parts of `w_i(ℚ)`

* The `3`-primary parts of `W_1(ℚ)`, `W_2(ℚ)` and `W_6(ℚ)` have orders `1`, `3` and `9`: the first
  tests the divisibility condition `ℓ - 1 ∣ i`, the last the contribution of `v_ℓ(i)`.
* The number `w_2(ℚ)` is divisible by `8`. The group `Gal(ℚ(μ₈) / ℚ)` has order `4` and exponent
  `2`, so at `ℓ = 2` the exponent of the Galois group cannot be replaced by its order.
* In weight zero, `W_0(ℚ)` contains the `n`-th roots of unity for every `n ≠ 0`.
-/

public section

open TauCeti.WInvariant

namespace TauCeti.Examples.WInvariant

/-- The `3`-primary part of `W_1(ℚ)` is trivial, as `3 - 1` does not divide `1`. -/
theorem natCard_primary_one_three : Nat.card (primary ℚ (AlgebraicClosure ℚ) 1 3) = 1 := by
  rw [natCard_primary_rat _ (by norm_num) one_ne_zero, ite_eq_right (by norm_num)]

/-- The `3`-primary part of `W_2(ℚ)` has order `3`. -/
theorem natCard_primary_two_three : Nat.card (primary ℚ (AlgebraicClosure ℚ) 2 3) = 3 := by
  rw [natCard_primary_rat _ (by norm_num) two_ne_zero, ite_eq_left (by norm_num),
    padicValInt.eq_zero_of_not_dvd (by norm_num), add_zero, pow_one]

/-- The `3`-primary part of `W_6(ℚ)` has order `9`, as `3` divides `6`. -/
theorem natCard_primary_six_three : Nat.card (primary ℚ (AlgebraicClosure ℚ) 6 3) = 9 := by
  have h : padicValInt 3 6 = 1 := by
    rw [show (6 : ℤ) = 3 * 2 by norm_num, padicValInt.mul (by norm_num) (by norm_num),
      show padicValInt 3 3 = 1 from padicValInt_self,
      padicValInt.eq_zero_of_not_dvd (by norm_num)]
  rw [natCard_primary_rat _ (by norm_num) (by norm_num), ite_eq_left (by norm_num), h]
  norm_num

/-- The number `w_2(ℚ)` is divisible by `8`, as `Gal(ℚ(μ₈) / ℚ)` has exponent `2`. -/
theorem eight_dvd_wInvariant_two : 8 ∣ wInvariant ℚ (AlgebraicClosure ℚ) 2 := by
  have := finite_of_numberField ℚ (AlgebraicClosure ℚ) (i := 2) two_ne_zero
  have : IsCyclotomicExtension {8} ℚ (CyclotomicField 8 ℚ) :=
    CyclotomicField.isCyclotomicExtension 8 ℚ
  -- The square of every unit modulo `8` is `1`.
  rw [dvd_wInvariant_iff (CyclotomicField 8 ℚ), Group.exponent_dvd_iff_forall_zpow_eq_one]
  intro σ
  refine (IsCyclotomicExtension.zeta_spec 8 ℚ (CyclotomicField 8 ℚ)).autToPow_injective ℚ ?_
  rw [map_zpow, map_one]
  exact (by decide : ∀ u : (ZMod 8)ˣ, u ^ (2 : ℤ) = 1) _

/-- The group `W_0(ℚ)` contains all `n`-th roots of unity. -/
theorem torsionBy_le_zero (n : ℕ) [NeZero n] :
    Submodule.torsionBy ℤ _ (n : ℤ) ≤ WInvariant ℚ (AlgebraicClosure ℚ) 0 :=
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  torsionBy_le_of_exponent_dvd (CyclotomicField n ℚ) (dvd_zero _)

end TauCeti.Examples.WInvariant
