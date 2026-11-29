/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AuxiliaryPrimes
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.PrincipalLevel
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WindowSupply

/-!
# Principal-level prime search

Uniform prime windows at the squared tower modulus give two distinct primes in the
prescribed size interval whose product is an integral norm from the imaginary quadratic
base. Their product supplies the principal level used to compute the lower endpoint of
the third-prime search in the theta-lift construction.

The prime-pair choice is the step preceding the search for the third prime in
`New.Parameters.IsLargeScale.exists_isAdmissibleData` in lsernau/grh-lean,
`grh/src/New/Reduction/Data/Existence.lean` (revision `72fead1`).
-/

public section

open Filter NumberField NumberField.IsCMField Real Set
open scoped NumberField

namespace TauCeti.OneSidedBound.Parameters

/-- For fixed `A` and all sufficiently large `b`, if `q₂(s) ≤ (log b) ^ A`, then there
are two distinct primes in `[b¹⁰, b¹¹]` congruent to `1` modulo `q₂(s)²` whose product
is an integral conjugate norm in the quadratic base. The threshold is uniform in `s`. -/
theorem eventually_exists_principal_level_prime_pair (P : Parameters) (A : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ s : ℕ, (P.q₂ s : ℝ) ≤ log b ^ A →
      ∃ p q : ℕ, p ≠ q ∧ p.Prime ∧ q.Prime ∧
        p ≡ 1 [MOD P.q₂ s ^ 2] ∧ q ≡ 1 [MOD P.q₂ s ^ 2] ∧
        p ∈ Icc (b ^ 10) (b ^ 11) ∧ q ∈ Icc (b ^ 10) (b ^ 11) ∧
        ∃ z : 𝓞 P.baseField,
          z * ringOfIntegersComplexConj P.baseField z =
            (p : 𝓞 P.baseField) * (q : 𝓞 P.baseField) := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let W (b : ℕ) := log (b : ℝ) ^ (6 : ℝ)⁻¹
  have hWtop : Tendsto W atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp hlog
  filter_upwards [hWtop.eventually (eventually_exists_auxiliary_prime_pair_norm P.baseField),
    hWtop.eventually (eventually_log_window_bounds 0),
    hWtop.eventually (P.eventually_exists_prime_log_mem_Icc_modEq_one (6 * A * 2) 7),
    hlog.eventually_ge_atTop 0] with b hpair hroom hwin hlog₀ s hs
  have hpow : W b ^ 6 = log b := rpow_inv_natCast_pow hlog₀ (by decide : (6 : ℕ) ≠ 0)
  have ⟨hW, _, _, hend⟩ := hroom (log b) hpow.le (by linarith only [hpow])
  have hQ : (P.q₂ s : ℝ) ^ 2 ≤ W b ^ (6 * A * 2) := by
    simpa only [pow_mul, hpow] using pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2
  have hdisc : (discr P.baseField).natAbs ∣ P.q₂ s ^ 2 := by
    rw [P.discr_baseField, Int.natAbs_neg, Int.natAbs_natCast]
    exact ((dvd_mul_left P.d (P.q₁ s)).trans (P.q₁_mul_d_dvd_q₂ s)).trans
      (dvd_pow_self _ two_ne_zero)
  exact hpair b _ hpow.le hend hdisc fun U hU ↦
    hwin s hQ U ⟨(zero_le_one.trans hW).trans hU.1, hU.2⟩

end TauCeti.OneSidedBound.Parameters
