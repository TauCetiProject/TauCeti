/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.Kummer.Extension

/-!
# The degree of the radical extensions `y ^ n = c t ^ a (t - 1) ^ b` of `k(t)`

Let `F = k(t)(y)` with `y ^ n = c t ^ a (t - 1) ^ b` for a nonzero `c ∈ k` and `a, b ∈ ℤ`. The
orders of the radicand at the places `0`, `1` and `∞` of `k(t)` are `a`, `b` and `-(a + b)`
(`TauCeti.Place.ord_algebraMap_mul_X_zpow_mul_X_sub_one_zpow` and its specializations). If `n` is
coprime to one of them, then `X ^ n - c t ^ a (t - 1) ^ b` is irreducible over `k(t)` and
`[F : k(t)] = n` (Stichtenoth, Corollary 3.7.4; this is
`Valuation.finrank_eq_of_pow_eq_of_gcd_ord_eq_one`).

The file also records that the square roots `y ^ 2 = u` of any `u ∈ k(t)` generate finite separable
extensions away from characteristic two.

## Main results

* `TauCeti.finrank_eq_of_pow_eq_X_zpow_mul_X_sub_one_zpow`: the degree of
  `y ^ n = c t ^ a (t - 1) ^ b` over `k(t)` is `n`.
* `TauCeti.finiteDimensional_and_isSeparable_of_sq_eq`: the extensions `y ^ 2 = u` for
  `u ∈ k(t)` are finite and separable away from characteristic two.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Corollary 3.7.4.
-/

public section

open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra (RatFunc k) F]

/-- **The degree of `y ^ n = c t ^ a (t - 1) ^ b`**: if `F = k(t)(y)` with
`y ^ n = c t ^ a (t - 1) ^ b` for a nonzero `c ∈ k`, and `n` is coprime to one of `a`, `b` and
`a + b`, then `[F : k(t)] = n`. -/
theorem finrank_eq_of_pow_eq_X_zpow_mul_X_sub_one_zpow {y : F} {n : ℕ} {c : k} {a b : ℤ}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ n = algebraMap (RatFunc k) F
      (algebraMap k (RatFunc k) c * RatFunc.X ^ a * (RatFunc.X - 1) ^ b))
    (hc : c ≠ 0) (hcop : Int.gcd n a = 1 ∨ Int.gcd n b = 1 ∨ Int.gcd n (a + b) = 1) :
    Module.finrank (RatFunc k) F = n := by
  obtain ⟨P, hP⟩ := Place.exists_gcd_ord_algebraMap_mul_X_zpow_mul_X_sub_one_zpow_eq_one hc hcop
  exact P.valuation.finrank_eq_of_pow_eq_of_gcd_ord_eq_one hgen hy
    (by rwa [Place.ord_valuation])

/-- A square root of a rational function `u ∈ k(t)` generates a finite separable extension of `k(t)`
away from characteristic two. -/
theorem finiteDimensional_and_isSeparable_of_sq_eq (h2 : (2 : k) ≠ 0) {u : RatFunc k}
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F u) :
    FiniteDimensional (RatFunc k) F ∧ Algebra.IsSeparable (RatFunc k) F := by
  have h2K : ((2 : ℕ) : RatFunc k) ≠ 0 := by
    rw [← map_natCast (algebraMap k (RatFunc k)), ne_eq, map_eq_zero]
    exact_mod_cast h2
  exact ⟨finiteDimensional_of_pow_eq_of_adjoin_eq_top two_ne_zero hy hgen,
    isSeparable_of_pow_eq_of_adjoin_eq_top h2K hy hgen⟩

end TauCeti
