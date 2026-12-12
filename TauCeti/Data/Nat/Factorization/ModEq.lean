/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Congruences modulo the prime-power parts of a number

Two natural numbers are congruent modulo `n ≠ 0` exactly when they are congruent modulo the full
power `p ^ n.factorization p` of every prime `p` dividing `n`: by the Chinese remainder theorem,
a congruence modulo `n` can be assembled one prime at a time.
-/

public section

namespace Nat

/-- Two natural numbers are congruent modulo `n ≠ 0` exactly when they are congruent modulo
`p ^ n.factorization p` for every prime `p` dividing `n`. -/
theorem modEq_iff_forall_ordProj {n a b : ℕ} (hn : n ≠ 0) :
    a ≡ b [MOD n] ↔ ∀ p ∈ n.primeFactors, a ≡ b [MOD p ^ n.factorization p] := by
  refine ⟨fun h p _ ↦ h.of_dvd (ordProj_dvd n p), fun h ↦ ?_⟩
  rw [modEq_iff_dvd, Int.natCast_dvd]
  refine (dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hpk ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hpn : p ∈ n.primeFactors := mem_primeFactors.mpr ⟨hp, (dvd_pow_self p hk).trans hpk, hn⟩
  have hp' := h p hpn
  rw [modEq_iff_dvd, Int.natCast_dvd] at hp'
  exact (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hn).mp hpk)).trans hp'

end Nat
