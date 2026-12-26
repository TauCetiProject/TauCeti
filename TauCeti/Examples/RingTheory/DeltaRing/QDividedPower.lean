/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Ring.GeomSum
import TauCeti.RingTheory.DeltaRing.QDividedPower.Denominators

/-!
# Checks for the q-divided power operation

Over `ℤ` with its unique `δ`-structure and `q = 1`, so that `[p]_q = p`: the prime `p` lies in
`N(ℤ) = φ⁻¹(p ℤ)` and `γ p = p ^ (p - 1)`, the value `p ^ p / p` of the divided power operation;
at `p = 2` this is `γ 2 = 2`, and the congruence `δ [p]_q ≡ 1` reads `δ 2 = -1 ≡ 1` modulo `2`.

The twofold iterate of `z ↦ z ^ p / p` is `z ^ 4 / 8` for `p = 2` and `z ^ 9 / 81` for `p = 3`,
not the divided power `z ^ 4 / 24` or `z ^ 9 / 9!`. The first uniform denominators are
`N_2 = 2 ^ 6` and `N_3 = 2 ^ 14 * 3 ^ 26`.
-/

namespace TauCeti.QDividedPowerChecks

open DeltaRing QCrys

/-- In `ℤ` with `q = 1`, `γ p = p ^ (p - 1)`. -/
example (p : ℕ) [hp : Fact p.Prime] : gamma p (1 : ℤ) p = p ^ (p - 1) := by
  have hreg : IsRegular (qInteger (1 : ℤ) p) := by
    rw [qInteger_one_left]
    exact isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  refine gamma_eq_of_mul_eq hreg ?_
  have h := frobenius_sub_pow (p := p) (p : ℤ)
  have hpow : (p : ℤ) ^ p = p * p ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
  rw [frobenius_int, RingHom.id_apply] at h ⊢
  rw [qInteger_one_left]
  linear_combination -h - hpow

/-- In `ℤ` with `q = 1`, the prime `p` lies in `N(ℤ)`: its Frobenius `p` is divisible by
`[p]_1 = p`. -/
example (p : ℕ) [Fact p.Prime] : (p : ℤ) ∈ frobeniusPreimageIdeal p (1 : ℤ) := by
  rw [mem_frobeniusPreimageIdeal, frobenius_int, RingHom.id_apply, qInteger_one_left]

/-- At `p = 2` in `ℤ` with `q = 1`: `γ 2 = 2`. -/
example : gamma 2 (1 : ℤ) 2 = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine gamma_eq_of_mul_eq (by simpa using isRegular_iff_ne_zero.mpr (two_ne_zero (α := ℤ))) ?_
  rw [frobenius_int, RingHom.id_apply, delta_int, qInteger_one_left]
  norm_num

/-- The congruence `δ [p]_q ≡ 1` modulo `[p]_q` at `p = 2` in `ℤ` with `q = 1`:
`δ 2 - 1 = -2 ∈ (2)`. -/
example : delta 2 (qInteger (1 : ℤ) 2) - 1 ∈ Ideal.span {qInteger (1 : ℤ) 2} :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  delta_pAnalog_sub_one_mem (by simp)

/-- The twofold iterate of `z ↦ z ^ 2 / 2` is `z ^ 4 / 8`. -/
example (z : ℚ) : (fun z : ℚ ↦ (2 : ℚ)⁻¹ • z ^ 2)^[2] z = z ^ 4 / 8 := by
  rw [iterate_smul_pow]
  norm_num [Finset.sum_range_succ]
  ring

/-- The twofold iterate of `z ↦ z ^ 3 / 3` is `z ^ 9 / 81`. -/
example (z : ℚ) : (fun z : ℚ ↦ (3 : ℚ)⁻¹ • z ^ 3)^[2] z = z ^ 9 / 81 := by
  rw [iterate_smul_pow]
  norm_num [Finset.sum_range_succ]
  ring

/-- `N_2 = 64`. -/
example : uniformDenominator 2 = 64 := by
  rw [uniformDenominator_def, show Nat.primesLE 2 = {2} by decide]
  simp [denominatorExponent_succ]

/-- `N_3 = 2 ^ 14 * 3 ^ 26`. -/
example : uniformDenominator 3 = 2 ^ 14 * 3 ^ 26 := by
  rw [uniformDenominator_def, show Nat.primesLE 3 = {2, 3} by decide]
  simp [denominatorExponent_succ]

end TauCeti.QDividedPowerChecks
