/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Units
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters
import TauCeti.Data.Nat.Totient
import TauCeti.Data.ZMod.ReductionFiber

/-!
# Cardinalities of cyclotomic place labels

There are `towerDeg s * φ(q₀)` unit labels at level `q₁ s`, and exactly `towerDeg s`
of them over each unit class modulo `q₀`. In particular the identity class, used to
index the averaging set for the one-sided prime sum, occupies a fraction `1/φ(q₀)`
of all labels. The total count is at least `towerDeg s` and is even.

## References

* `New.Parameters.numInfPlaces_E` and `New.Parameters.card_placeClass_eq_one_eq_towerDeg`,
  `grh/src/New/Reduction/Data/FieldsAndPlaces.lean` of https://github.com/lsernau/grh-lean
  at commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

namespace TauCeti.OneSidedBound.Parameters

/-- The total number of unit labels at level `q₁ s` is `towerDeg s` times the number at `q₀`. -/
@[simp] theorem totient_q₁ (P : Parameters) (s : ℕ) :
    (P.q₁ s).totient = towerDeg s * P.q₀.totient := by
  rw [P.q₁_def]
  apply Nat.totient_mul_of_primeFactors_subset
  rw [← P.primeFactors_q₁ s]
  exact Nat.primeFactors_mono (by rw [P.q₁_def]; exact dvd_mul_left _ _) (P.q₁_pos s).ne'

/-- Every unit class modulo `q₀` labels exactly `towerDeg s` units at level `q₁ s`. -/
@[simp] theorem card_unitsMap_q₁_fiber (P : Parameters) (s : ℕ) (u : (ZMod P.q₀)ˣ) :
    Fintype.card {v : (ZMod (P.q₁ s))ˣ // ZMod.unitsMap (P.q₀_dvd_q₁ s) v = u} = towerDeg s := by
  rw [← Nat.card_eq_fintype_card,
    ZMod.card_unitsMap_fiber_of_primeFactors_subset (P.q₀_dvd_q₁ s)
      (Finset.subset_of_eq (P.primeFactors_q₁ s)) u,
    P.q₁_def, Nat.mul_div_cancel_left _ P.q₀_pos]

/-- The tower degree is at most the totient of the cyclotomic level. -/
theorem towerDeg_le_totient_q₁ (P : Parameters) (s : ℕ) : towerDeg s ≤ (P.q₁ s).totient := by
  rw [P.totient_q₁]
  exact Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr P.q₀_pos)

/-- The totient of the cyclotomic level is even. -/
theorem even_totient_q₁ (P : Parameters) (s : ℕ) : Even (P.q₁ s).totient :=
  Nat.totient_even ((by decide : 2 < 1680).trans_le
    (P.le_q₀.trans (Nat.le_of_dvd (P.q₁_pos s) (P.q₀_dvd_q₁ s))))

end TauCeti.OneSidedBound.Parameters
