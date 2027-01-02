/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Defs
import TauCeti.Algebra.Ring.GeomSum

/-!
# Commutative rings from commutative semirings

A commutative semiring in which `1` has an additive inverse `a` is a commutative ring, with
negation `x ↦ a * x`. Mathlib's `RingHom.commSemiringToCommRing` gives the same conclusion from a
ring homomorphism out of a commutative ring.

Such an `a` exists as soon as the semiring has a root of unity other than `1` and cancellation by
nonzero elements, since the geometric sum of that root of unity vanishes.

## Main definitions

* `CommSemiring.toCommRingOfAddOneEqZero`: the commutative ring structure on a commutative semiring
  with an element `a` such that `a + 1 = 0`.

## Main results

* `TauCeti.exists_add_one_eq_zero_of_pow_eq_one`: in a semiring with right cancellation by nonzero
  elements and a root of unity other than `1`, the element `1` has an additive inverse.
-/

public section

/-- The `CommRing` structure on a `CommSemiring` with an element `a` such that `a + 1 = 0`. It
extends the given semiring structure, and negation is multiplication by `a`.
See {library_note}`reducible non-instances`. -/
abbrev CommSemiring.toCommRingOfAddOneEqZero {S : Type*} [CommSemiring S] {a : S}
    (ha : a + 1 = 0) : CommRing S :=
  let _ : Neg S := ⟨(a * ·)⟩
  have neg_def (x : S) : -x = a * x := rfl
  { ‹CommSemiring S›, ‹Neg S› with
    zsmul := zsmulRec
    neg_add_cancel x := by rw [neg_def, ← add_one_mul, ha, zero_mul] }

/-- In a semiring with right cancellation by nonzero elements, if some `x ≠ 1` satisfies `x ^ n = 1`
with `n ≠ 0`, then `1` has an additive inverse, since the geometric sum `∑_{i < n} x ^ i`
vanishes. -/
theorem TauCeti.exists_add_one_eq_zero_of_pow_eq_one {R : Type*} [Semiring R]
    [IsRightCancelMulZero R] {x : R} (hx : x ≠ 1) {n : ℕ} (hn : n ≠ 0) (h : x ^ n = 1) :
    ∃ a : R, a + 1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ⟨_, geom_sum_succ.symm.trans ((geom_sum_eq_zero_iff_pow_eq_one hx _).2 h)⟩
