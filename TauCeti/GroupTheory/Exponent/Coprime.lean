/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Exponent
import TauCeti.Data.Nat.GCD

/-!
# The part of an exponent prime to a given number

Let `M` be a monoid of finite exponent and `n` a natural number. Then `M` is killed by
`n ^ N * m` for some `N` and some `m` prime to `n`. For a prime `n = p` one can take for `m` the
part of the exponent prime to `p`.

## Main results

* `Monoid.ExponentExists.exists_coprime_forall_pow_pow_mul_eq_one`, with additive form
  `AddMonoid.ExponentExists.exists_coprime_forall_pow_mul_nsmul_eq_zero`.
-/

public section

/-- A monoid of finite exponent is killed by `n ^ N * m` for some `N` and some `m` prime to `n`.
Here `n` need not be prime. -/
@[to_additive exists_coprime_forall_pow_mul_nsmul_eq_zero /-- An additive monoid of finite exponent
is killed by `n ^ N * m` for some `N` and some `m` prime to `n`. Here `n` need not be prime. -/]
theorem Monoid.ExponentExists.exists_coprime_forall_pow_pow_mul_eq_one {M : Type*} [Monoid M]
    (hM : Monoid.ExponentExists M) (n : ℕ) :
    ∃ N m, n.Coprime m ∧ ∀ x : M, x ^ (n ^ N * m) = 1 := by
  -- the exponent is `a * m` with `a ∣ n ^ N` and `m` prime to `n`
  obtain ⟨a, m, hm, ha, hc⟩ :=
    Nat.exists_eq_mul_dvd_pow_coprime (Monoid.exponent_ne_zero.mpr hM) n
  exact ⟨Monoid.exponent M, m, hc.symm, fun x ↦ Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
    (hm.symm ▸ Nat.mul_dvd_mul_right ha m) x⟩
