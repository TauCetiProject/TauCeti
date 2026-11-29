/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogarithmicWindows.PowerModulus

/-!
# Prime windows at the one-sided prime-sum scales

The power-modulus window theorem supplies primes uniformly in the tower exponent. The width
can be chosen independently of the initial cutoff, as long as the starting point and
squared tower modulus are polynomially bounded in the width.

The application to the auxiliary and level primes follows
`New.Parameters.IsLargeScale.exists_isAdmissibleData` in `grh/src/New/Reduction/Data/Existence.lean`
of lsernau/grh-lean at `72fead1`.
-/

public section

open Filter Real Set

namespace TauCeti.OneSidedBound.Parameters

/-- For fixed exponents `A` and `B` and all sufficiently large widths `W`, every logarithmic
window of width `W` whose start lies in `[0, W ^ B]` contains a prime congruent to `1` modulo
`q₂(s)²`, provided `q₂(s)² ≤ W ^ A`. The threshold is uniform in the tower exponent `s`. -/
theorem eventually_exists_prime_log_mem_Icc_modEq_one (P : Parameters) (A B : ℕ) :
    ∀ᶠ W : ℝ in atTop, ∀ s : ℕ, (P.q₂ s : ℝ) ^ 2 ≤ W ^ A →
      ∀ U ∈ Icc 0 (W ^ B),
        ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ log p ∈ Icc U (U + W) := by
  let m := P.q₀ * P.d
  let : NeZero m := ⟨(Nat.mul_pos P.q₀_pos P.prime_d.pos).ne'⟩
  filter_upwards [LSeries.eventually_exists_prime_log_mem_Icc_pow_modulus m (max A B),
    eventually_ge_atTop (1 : ℝ)] with W hwin hW s hs U hU
  have hlevel : m ^ ((s + 6) * 2) = P.q₂ s ^ 2 := by rw [q₂_def, pow_mul]
  have hq₂ := hs.trans (pow_le_pow_right₀ hW (le_max_left A B))
  obtain ⟨p, hp, hc, hpI⟩ := hwin ((s + 6) * 2) (by simpa only [hlevel, Nat.cast_pow] using hq₂)
    U ⟨hU.1, hU.2.trans (pow_le_pow_right₀ hW (le_max_right A B))⟩ 1
  have hmod := (ZMod.natCast_eq_natCast_iff p 1 _).mp (by simpa using hc)
  exact ⟨p, hp, hlevel ▸ hmod, hpI⟩

end TauCeti.OneSidedBound.Parameters
