/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.SignProgressions
public import TauCeti.NumberTheory.FrobeniusRiesz.Host.Basic
import TauCeti.Data.ZMod.SignCongruence
import TauCeti.Data.ZMod.Units

/-!
# The small-order contribution on a dyadic host

In the cyclotomic quotient of a host, the class of `−p` represents complex conjugation
times arithmetic Frobenius at a prime `p` away from the level. If its order has `2`-part
at most `2^j`, then on a host of layer `n+j` the prime lies in the sign classes modulo
`2^(n+2)`. The harmonic sum over these classes bounds the cost of discarding short orbits
and odd-order signed Frobenius elements in a theta-chain estimate.

This is the small-order prime estimate treated in L. Alpöge's
[`SmallOrderPrimes.lean`][small-order].

[small-order]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GrowthBounds/SmallOrderPrimes.lean
-/

public section

open Finset

namespace TauCeti.FrobeniusRiesz

variable {N n j : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
  [IsCyclotomicExtension {N} ℚ L]
variable (M : IntermediateField ℚ L) (Q : Finset ℕ) (h₂ : 2 ^ (n + j + 2) ∣ N)
  (hQ : ∀ q : Q, (q : ℕ) ∣ N)

/-- The order of the class of `−p` on a host of layer `n + j` forces `p ≡ ±1 mod 2^(n+2)`
if it is not divisible by `2^(j+1)`. This includes all odd orders and all orders less than
`2^(j+1)`. -/
theorem natCast_eq_one_or_eq_neg_one_of_not_dvd_orderOf_signedFrobenius {p : ℕ}
    (hp : p.Coprime N)
    (hr : ¬ 2 ^ (j + 1) ∣ orderOf (QuotientGroup.mk (-ZMod.unitOfCoprime p hp) :
      (ZMod N)ˣ ⧸ dyadicHostSubgroup M Q h₂ hQ)) :
    (p : ZMod (2 ^ (n + 2))) = 1 ∨ (p : ZMod (2 ^ (n + 2))) = -1 := by
  let H := dyadicHostSubgroup M Q h₂ hQ
  let u := -ZMod.unitOfCoprime p hp
  let r := orderOf (QuotientGroup.mk u : (ZMod N)ˣ ⧸ H)
  have hpow : u ^ r ∈ H := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact pow_orderOf_eq_one (QuotientGroup.mk u : (ZMod N)ˣ ⧸ H)
  have hsign : ZMod.unitsMap h₂ u ^ r = 1 ∨ ZMod.unitsMap h₂ u ^ r = -1 := by
    simpa only [map_pow] using ((mem_dyadicHostSubgroup_iff M Q h₂ hQ _).mp hpow).2.1
  have h := ZMod.unitsMap_eq_one_or_eq_neg_one_of_pow (ZMod.unitsMap h₂ u) hr hsign
  dsimp only at h
  have hd : 2 ^ (n + 2) ∣ 2 ^ (n + j + 2) := pow_dvd_pow 2 (by omega)
  have hreduce : ZMod.unitsMap (hd.trans h₂) u = 1 ∨ ZMod.unitsMap (hd.trans h₂) u = -1 := by
    rw [← ZMod.unitsMap_comp hd h₂, MonoidHom.comp_apply]
    exact h
  rw [ZMod.unitsMap_neg, ZMod.unitsMap_unitOfCoprime, Units.ext_iff, Units.ext_iff] at hreduce
  simpa only [Units.val_neg, Units.val_one, ZMod.coe_unitOfCoprime, neg_eq_iff_eq_neg, neg_neg,
    or_comm] using hreduce

/-- The sum of `log p / p` over the discarded small-order or odd-order signed Frobenius
primes up to `X` is bounded by the harmonic sum estimate for the reduced sign classes.
No inertness assumption is needed. -/
theorem sum_log_div_le_of_not_dvd_orderOf_signedFrobenius {s : Finset ℕ} {X : ℝ} (hX : 1 ≤ X)
    (hcut : ∀ p ∈ s, (p : ℝ) ≤ X) (hcop : ∀ p ∈ s, p.Coprime N)
    (hord : ∀ p (hp : p ∈ s), ¬ 2 ^ (j + 1) ∣ orderOf
      (QuotientGroup.mk (-ZMod.unitOfCoprime p (hcop p hp)) :
        (ZMod N)ˣ ⧸ dyadicHostSubgroup M Q h₂ hQ)) :
    ∑ p ∈ s, Real.log p / (p : ℝ) ≤ Real.log X * (1 + Real.log X) / (2 : ℝ) ^ (n + 1) := by
  have hs (p : ℕ) (hp : p ∈ s) :=
    natCast_eq_one_or_eq_neg_one_of_not_dvd_orderOf_signedFrobenius M Q h₂ hQ
      (hcop p hp) (hord p hp)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    sum_log_div_le_of_natCast_eq_one_or_eq_neg_one (t := 2 ^ (n + 1)) hX hcut
      (fun p hp ↦ by rw [← pow_succ' 2 (n + 1)]; exact hs p hp)

end TauCeti.FrobeniusRiesz
