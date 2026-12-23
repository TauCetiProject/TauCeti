/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.CharP.Reduced
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Values of additive characters are roots of unity

For an additive character `ψ` of an additive group `A`, every value `ψ a` is a root of unity of
order dividing `Nat.card A`, as `Nat.card A • a = 0` by Lagrange's theorem. When `A` is infinite,
`Nat.card A = 0` and the statement is trivial.

If `A` is finite and its characters with values in a domain `S` separate the points of `A`, then
`Nat.card A` is not zero in `S`: in characteristic `p` every `p`-th root of unity is `1`, so all
characters are trivial on an element of order `p`.

## Main results

* `AddChar.pow_natCard_eq_one`: `ψ a ^ Nat.card A = 1`.
* `AddChar.natCast_card_ne_zero_of_separates`: `Nat.card A` is not zero in a domain `S` if every
  `a ≠ 0` has a character `ψ : AddChar A S` with `ψ a ≠ 1`.
-/

public section

namespace AddChar

/-- The values of an additive character `ψ` of an additive group `A` are roots of unity of order
dividing `Nat.card A`: `ψ a ^ Nat.card A = ψ (Nat.card A • a) = ψ 0 = 1`. -/
theorem pow_natCard_eq_one {A M : Type*} [AddGroup A] [Monoid M] (ψ : AddChar A M) (a : A) :
    ψ a ^ Nat.card A = 1 := by
  rw [← map_nsmul_eq_pow, card_nsmul_eq_zero', map_zero_eq_one]

/-- The order of a finite additive group `A` is not zero in a domain `S` if the characters of `A`
with values in `S` separate the points of `A`. Otherwise the characteristic `p` of `S` divides the
order, and Cauchy's theorem gives an element `a` of order `p`. Every `ψ a` is then a `p`-th root of
`1`, hence `1` by the injectivity of the Frobenius map. -/
theorem natCast_card_ne_zero_of_separates {A S : Type*} [AddGroup A] [Finite A] [CommRing S]
    [IsDomain S] (hsep : ∀ a : A, a ≠ 0 → ∃ ψ : AddChar A S, ψ a ≠ 1) : (Nat.card A : S) ≠ 0 := by
  intro h0
  have hdvd := (ringChar.spec S _).mp h0
  have hp : (ringChar S).Prime := (CharP.char_is_prime_or_zero S (ringChar S)).resolve_right
    fun h ↦ Nat.card_pos.ne' (Nat.eq_zero_of_zero_dvd (h ▸ hdvd))
  have : Fact (ringChar S).Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' (G := A) (ringChar S) hdvd
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hp.one_lt.ne (by rw [← ha, addOrderOf_zero])
  obtain ⟨ψ, hψ⟩ := hsep a ha0
  refine hψ (frobenius_inj S (ringChar S) ?_)
  rw [map_one, frobenius_def, ← map_nsmul_eq_pow, ← ha, addOrderOf_nsmul_eq_zero, map_zero_eq_one]

end AddChar
