/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Nonvanishing

/-!
# Nonvanishing at divisors of a single prime-sum modulus

A one-sided estimate of the signed prime remainder at a single modulus `q` divisible by `16`
excludes zeros for characters at every divisor of `q`. The auxiliary primes are chosen in the
class `q / 2 - 1`. Passing from a single power bound to bounds with arbitrarily small exponent
loss gives the critical-line threshold, without requiring estimates at other moduli.

The modulus reduction is that of `New.grh` in [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean
-/

public section

open Filter

namespace TauCeti.OneSidedBound

/-- At a positive multiple `q` of `16`, an eventual bound `R(y) ≤ C * y^(β-1)` for every
prime in the class `q / 2 - 1` excludes zeros to the right of `β > 1/2` at every divisor of `q`.
The coefficient and cutoff may depend on the prime. The principal pole is allowed. -/
theorem zeroFreeRightOf_LFunction_of_eventually_primeRemainder_le {q N : ℕ}
    [NeZero q] [NeZero N]
    (hq : 16 ∣ q) (hN : N ∣ q) (χ : DirichletCharacter ℂ N) {β : ℝ} (hβ : 1 / 2 < β)
    (hR : ∀ ⦃d : ℕ⦄ [Fact d.Prime], d ≡ q / 2 - 1 [MOD q] →
      ∃ C : ℝ, ∀ᶠ y : ℝ in atTop, primeRemainder d q y ≤ C * y ^ (β - 1)) :
    ZeroFreeRightOf β χ.LFunction := by
  have hcop : (q / 2 - 1).Coprime q := (Nat.coprime_div_two_sub_one_iff
    (even_iff_two_dvd.mpr ((by decide : 2 ∣ 16).trans hq)) (NeZero.ne q)).mpr
    ((by decide : 4 ∣ 16).trans hq)
  have hmod : q / 2 - 1 ≡ 7 [MOD 8] := Nat.div_two_sub_one_modEq_of_mul_dvd (NeZero.ne q) hq
  have h8q : 8 ∣ q := (by decide : 8 ∣ 16).trans hq
  apply (χ.zeroFreeRightOf_LFunction_changeLevel_iff hN (by linarith)).mp
  refine ((χ.changeLevel hN).zeroFreeRightOf_LFunction_iff_LFunction_ne_zero β).mpr ?_
  intro s hs hreg
  refine LFunction_ne_zero_of_eventually_primeRemainder_le
    ((ZMod.isUnit_iff_coprime _ _).mpr hcop) ?_ (χ.changeLevel hN) hβ hs hreg.symm ?_
  · intro d _ hd
    exact (((ZMod.natCast_eq_natCast_iff d _ q).mp hd).of_dvd h8q).trans hmod
  · intro d _ hd
    exact hR ((ZMod.natCast_eq_natCast_iff d _ q).mp hd)

/-- Bounds with arbitrarily small positive exponent loss at one modulus give critical-line
zero-freeness for every character whose level divides that modulus. In particular, taking
`q = 18480 * N` only requires estimates for that modulus, not for all parameter pairs. -/
theorem zeroFreeRightOf_LFunction_of_primeRemainder_le {q N : ℕ} [NeZero q] [NeZero N]
    (hq : 16 ∣ q) (hN : N ∣ q) (χ : DirichletCharacter ℂ N)
    (hR : ∀ ⦃d : ℕ⦄ [Fact d.Prime], d ≡ q / 2 - 1 [MOD q] →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℝ in atTop, primeRemainder d q y ≤ y ^ (-(1 / 2) + ε)) :
    ZeroFreeRightOf (1 / 2) χ.LFunction := by
  apply zeroFreeRightOf_iff_forall_gt.mpr
  intro β hβ
  apply zeroFreeRightOf_LFunction_of_eventually_primeRemainder_le hq hN χ hβ
  intro d _ hd
  refine ⟨1, ?_⟩
  have hexp : -(1 / 2 : ℝ) + (β - 1 / 2) = β - 1 := by ring
  simpa only [hexp, one_mul] using hR hd (β - 1 / 2) (sub_pos.mpr hβ)

end TauCeti.OneSidedBound
