/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Unipotent elements and `p`-power order in characteristic `p`

In a ring of exponential characteristic `p` the binomial theorem degenerates to
`(x - y) ^ p ^ n = x ^ p ^ n - y ^ p ^ n` for commuting `x` and `y`
(`sub_pow_expChar_pow_of_commute`).  Taking `y = 1` turns an equation `x ^ p ^ n = 1` into
`(x - 1) ^ p ^ n = 0`: **an element of `p`-power order is unipotent**.  Only exponential
characteristic `p` is needed, so the statement is read equally in characteristic zero, where it says
that an element with `x ^ 1 = 1` is `1`.  In a reduced ring it follows that `x = 1`, so a character
of `p`-power order is trivial after any homomorphism to a reduced ring of exponential
characteristic `p`.

The converse — a unipotent element has `p`-power order — is not proved here.  It fails in
exponential characteristic `1`: in a `ℚ`-algebra containing a nonzero element `ε` of square zero,
`1 + ε` is unipotent while `(1 + ε) ^ n = 1 + n • ε` is `1` only for `n = 0`.

## Main results

* `TauCeti.isNilpotent_sub_one_of_pow_expChar_pow_eq_one`: an element of `p`-power order is
  unipotent.
* `TauCeti.eq_one_of_pow_expChar_pow_eq_one`: in a reduced ring, an element of `p`-power order
  is `1`.
* `MonoidHom.map_apply_eq_one_of_pow_expChar_pow_eq_one`: the values of a character of `p`-power
  order become `1` in every reduced ring of exponential characteristic `p`.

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

/-- **A reduced ring of exponential characteristic `p` has no nontrivial elements of `p`-power
order**: if `x ^ p ^ n = 1`, then `x = 1`. For commutative rings this is the case `m = 1` of
`ExpChar.pow_prime_pow_mul_eq_one_iff`. -/
theorem eq_one_of_pow_expChar_pow_eq_one [IsReduced R] {p n : ℕ} [ExpChar R p]
    (h : x ^ p ^ n = 1) : x = 1 :=
  sub_eq_zero.1 (isNilpotent_sub_one_of_pow_expChar_pow_eq_one h).eq_zero

/-- **A character of `p`-power order is trivial modulo `p`**: if `ψ : A →* O` has order dividing
`p ^ n` and `f` is a homomorphism from `O` to a reduced ring of exponential characteristic `p`,
then `f (ψ a) = 1` for every `a`. -/
theorem _root_.MonoidHom.map_apply_eq_one_of_pow_expChar_pow_eq_one [IsReduced R]
    {A O F : Type*} [MulOneClass A] [CommMonoid O] [FunLike F O R] [MonoidHomClass F O R]
    {p n : ℕ} [ExpChar R p] (ψ : A →* O) (hψ : ψ ^ p ^ n = 1) (f : F) (a : A) : f (ψ a) = 1 :=
  eq_one_of_pow_expChar_pow_eq_one (p := p) (n := n) <| by
    rw [← map_pow, ← pow_apply, hψ, one_apply, map_one]

end TauCeti
