/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.WittVector.Dwork
import TauCeti.RingTheory.WittVector.Teichmuller.Congruence

/-!
# Checks for the congruences of Teichmüller representatives modulo `p`

These examples test the hypothesis `p ≠ 2` of the sign congruences `WittVector.teichmuller_neg`
and `WittVector.natCast_dvd_verschiebung_one_sub_teichmuller_neg_natCast`. For `p = 2` both fail
over `ℤ`, by the ghost-component criterion for divisibility by `p` with the identity of `ℤ` as
Frobenius lift: `[-1] + 1` is not divisible by `2` in `W_2(ℤ)`, and `V(1) - [-2]` is divisible by
`2` in `W_2(ℤ)` but not in `W_3(ℤ)`. The additivity of `p`-th powers of Teichmüller
representatives holds for `p = 2` as well.
-/

namespace TauCeti.Examples

open _root_.WittVector

-- For `p = 2`, `[-1] ≠ -1` already in `W_2(ℤ)`: the ghost components `0, 2` of `[-1] + 1` fail the
-- congruence `w₁ ≡ w₀` modulo `4`.
example : ¬ ((2 : ℕ) : TruncatedWittVector 2 2 ℤ) ∣
    TruncatedWittVector.teichmuller 2 2 (-1 : ℤ) + 1 := by
  rw [TruncatedWittVector.natCast_dvd_iff_dvd_ghostComponent
    (mem_nonZeroDivisors_of_ne_zero (by norm_num)) (RingHom.id ℤ)
    fun a ↦ dvd_sub_comm.1 (Int.prime_dvd_pow_self_sub Nat.prime_two a)]
  rintro ⟨-, h⟩
  norm_num [← TruncatedWittVector.wittVector_truncate_teichmuller, ghostComponent_teichmuller] at h

-- For `p = 2`, `V(1) ≡ [-2]` modulo `2` in `W_2(ℤ)`: the ghost components `2, -2` of
-- `V(1) - [-2]` are even and satisfy `w₁ ≡ w₀` modulo `4`. The ghost components are computed
-- through the Witt vectors `V(1)` and `[-2]` that these elements truncate.
example : ((2 : ℕ) : TruncatedWittVector 2 2 ℤ) ∣
    TruncatedWittVector.verschiebung 1 1 - TruncatedWittVector.teichmuller 2 2 (-2 : ℤ) := by
  rw [TruncatedWittVector.natCast_dvd_iff_dvd_ghostComponent
    (mem_nonZeroDivisors_of_ne_zero (by norm_num)) (RingHom.id ℤ)
    fun a ↦ dvd_sub_comm.1 (Int.prime_dvd_pow_self_sub Nat.prime_two a),
    ← map_one (truncate 1), TruncatedWittVector.verschiebung_wittVector_truncate]
  norm_num [← TruncatedWittVector.wittVector_truncate_teichmuller, ghostComponent_teichmuller,
    ghostComponent_zero_verschiebung, ghostComponent_verschiebung]

-- For `p = 2`, `V(1) ≢ [-2]` modulo `2` in `W_3(ℤ)`: the ghost components `2, -2, -14` of
-- `V(1) - [-2]` fail the congruence `w₂ ≡ w₁` modulo `8`.
example : ¬ ((2 : ℕ) : TruncatedWittVector 2 3 ℤ) ∣
    TruncatedWittVector.verschiebung 2 1 - TruncatedWittVector.teichmuller 2 3 (-2 : ℤ) := by
  rw [TruncatedWittVector.natCast_dvd_iff_dvd_ghostComponent
    (mem_nonZeroDivisors_of_ne_zero (by norm_num)) (RingHom.id ℤ)
    fun a ↦ dvd_sub_comm.1 (Int.prime_dvd_pow_self_sub Nat.prime_two a),
    ← map_one (truncate 2), TruncatedWittVector.verschiebung_wittVector_truncate]
  rintro ⟨-, h⟩
  norm_num [← TruncatedWittVector.wittVector_truncate_teichmuller, ghostComponent_teichmuller,
    ghostComponent_verschiebung] at h

end TauCeti.Examples
