/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Ring.Equiv

/-!
# Basic lemmas about characteristic `p`

Natural-number casts in characteristic `n` and their behavior under ring equivalences.

## Main results

* `CharP.natCast_eq_neg_iff_dvd_add`: `(a : R) = -b` if and only if `n ∣ a + b`.
* `RingEquiv.natCast_eq_zero` transports vanishing of the characteristic to the source of a
  ring equivalence.
-/

public section

namespace CharP

/-- Two natural numbers cast to opposites in an additive group with one of characteristic `n` if
and only if `n` divides their sum. -/
theorem natCast_eq_neg_iff_dvd_add {R : Type*} [AddGroupWithOne R] (n : ℕ) [CharP R n]
    {a b : ℕ} : (a : R) = -b ↔ n ∣ a + b := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, cast_eq_zero_iff R n]

end CharP

/-- If the target of a ring equivalence has characteristic `p`, then `p` vanishes in the source. -/
lemma RingEquiv.natCast_eq_zero {A R : Type*} [NonAssocSemiring A] [NonAssocSemiring R]
    (e : A ≃+* R) (p : ℕ) [CharP R p] : (p : A) = 0 :=
  e.injective (by simp)
