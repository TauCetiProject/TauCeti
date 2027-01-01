/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Defs

/-!
# Commutative rings from commutative semirings

A commutative semiring in which `1` has an additive inverse `a` is a commutative ring, with
negation `x ↦ a * x`. Mathlib's `RingHom.commSemiringToCommRing` gives the same conclusion from a
ring homomorphism out of a commutative ring.

## Main definitions

* `CommSemiring.toCommRingOfAddOneEqZero`: the commutative ring structure on a commutative semiring
  with an element `a` such that `a + 1 = 0`.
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
