/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Algebra.Group.Hom.End

/-!
# Unipotent elements and `p`-power order in characteristic `p`

In a ring of exponential characteristic `p` the binomial theorem degenerates to
`(x - y) ^ p ^ n = x ^ p ^ n - y ^ p ^ n` for commuting `x` and `y`
(`sub_pow_expChar_pow_of_commute`).  Taking `y = 1` turns an equation `x ^ p ^ n = 1` into
`(x - 1) ^ p ^ n = 0`: **an element of `p`-power order is unipotent**.  Only exponential
characteristic `p` is needed, so the statement is read equally in characteristic zero, where it says
that an element with `x ^ 1 = 1` is `1`.

The converse — a unipotent element has `p`-power order — is not proved here.  It fails in
exponential characteristic `1`: in a `ℚ`-algebra containing a nonzero element `ε` of square zero,
`1 + ε` is unipotent while `(1 + ε) ^ n = 1 + n • ε` is `1` only for `n = 0`.

## Main results

* `TauCeti.isNilpotent_sub_one_of_pow_expChar_pow_eq_one`: an element of `p`-power order is
  unipotent.
* `AddMonoid.End.injective_pow_prime_pow_sub_one`: on an abelian group killed by a prime `ℓ`,
  `T ^ ℓ ^ j - 1 = (T - 1) ^ ℓ ^ j` is injective when `T - 1` is.

## Provenance

`AddMonoid.End.injective_pow_prime_pow_sub_one` is adapted from the injectivity step of
`New.DiscreteModule.FiniteKilledFixedInj.diagonalPermModule` in
`src/Lib/General/Algebra/CartanMap.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic,
PBC).

## References

The implication is the standard characteristic-`p` dictionary between unipotent and `p`-unipotent
elements; see J. E. Humphreys, *Linear Algebraic Groups*, §15.3, and T. A. Springer, *Linear
Algebraic Groups*, §2.4.
-/

public section

namespace TauCeti

variable {R : Type*} [Ring R] {x : R}

/-- **An element of `p`-power order is unipotent** in a ring of exponential characteristic `p`:
if `x ^ p ^ n = 1`, then `x - 1` is nilpotent, with `(x - 1) ^ p ^ n = 0`. -/
theorem isNilpotent_sub_one_of_pow_expChar_pow_eq_one {p n : ℕ} [ExpChar R p]
    (h : x ^ p ^ n = 1) : IsNilpotent (x - 1) :=
  ⟨p ^ n, by simp [sub_pow_expChar_pow_of_commute p n (.one_right x), h]⟩

end TauCeti

/-- Let `ℓ` be a prime killing the abelian group `A`. If `T - 1` is injective for an additive
endomorphism `T` of `A`, so is `T ^ ℓ ^ j - 1`, which equals `(T - 1) ^ ℓ ^ j`. -/
theorem AddMonoid.End.injective_pow_prime_pow_sub_one {A : Type*} [AddCommGroup A] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (h : ∀ x : A, ℓ • x = 0) {T : AddMonoid.End A}
    (hT : Function.Injective ⇑(T - 1 : AddMonoid.End A)) (j : ℕ) :
    Function.Injective ⇑(T ^ ℓ ^ j - 1 : AddMonoid.End A) := by
  have hℓ0 : (ℓ : AddMonoid.End A) = 0 := by
    ext x
    simp [h]
  have hpow : T ^ ℓ ^ j - 1 = (T - 1) ^ ℓ ^ j := by
    have hS := (Commute.one_right (T - 1)).add_pow_prime_pow_eq' hℓ j
    rw [sub_add_cancel, one_pow, hℓ0, zero_mul, add_zero] at hS
    rw [hS, add_sub_cancel_right]
  rw [hpow, AddMonoid.End.coe_pow]
  exact hT.iterate _
