/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Chain

/-!
# Root strings in non-reduced root pairings

This file supplements Mathlib's `Mathlib.LinearAlgebra.RootSystem.Chain` with facts on root strings
of a finite crystallographic root pairing which need no reducedness assumption.

## Main results

* `RootPairing.linearIndependent_of_chainTopCoeff_ne_zero`: the direction and initial root of a
  string with nonzero ascending coefficient are linearly independent.
* `RootPairing.chainBotCoeff_add_chainTopCoeff_le_three_of_isCrystallographic`: root strings have
  at most four roots. This is Mathlib's `RootPairing.chainBotCoeff_add_chainTopCoeff_le_three`
  without reducedness.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsCrystallographic]

/-- If a root string has nonzero ascending coefficient, its direction and initial root are
linearly independent. -/
theorem linearIndependent_of_chainTopCoeff_ne_zero {i j : ι} (h : P.chainTopCoeff i j ≠ 0) :
    LinearIndependent R ![P.root i, P.root j] :=
  not_imp_comm.mp P.chainTopCoeff_of_not_linearIndependent h

/-- A root string has at most four roots, even in a non-reduced root pairing.

This is Mathlib's `RootPairing.chainBotCoeff_add_chainTopCoeff_le_three` without the `IsReduced`
assumption. The proof follows Mathlib's, with the table of Cartan integers of a reduced pairing
replaced by the crystallographic one and the fact that independent roots do not have Coxeter
weight four. -/
theorem chainBotCoeff_add_chainTopCoeff_le_three_of_isCrystallographic (i j : ι) :
    P.chainBotCoeff i j + P.chainTopCoeff i j ≤ 3 := by
  by_cases h : LinearIndependent R ![P.root i, P.root j]
  swap
  · simp [chainTopCoeff_of_not_linearIndependent, chainBotCoeff_of_not_linearIndependent, h]
  have hli : LinearIndependent R ![P.root i, P.root (P.chainTopIdx i j)] := by
    rwa [P.root_chainTopIdx, add_comm (P.root j), ← natCast_zsmul,
      LinearIndependent.pair_add_smul_right_iff]
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have hw := (P.linearIndependent_iff_coxeterWeightIn_ne_four ℤ).mp hli
  rw [← Int.ofNat_le, Nat.cast_add, Nat.cast_ofNat,
    P.chainBotCoeff_add_chainTopCoeff_eq_pairingIn_chainTopIdx h]
  -- In the table of Cartan integers, an entry exceeding three has Coxeter weight four.
  refine (?_ : ∀ p : ℤ × ℤ, p ∈ _ → p.1 * p.2 ≠ 4 → p.2 ≤ 3) _
    (P.pairingIn_pairingIn_mem_set_of_isCrystallographic i (P.chainTopIdx i j)) hw
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq]
  decide

end RootPairing
