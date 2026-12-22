/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Ring.Prod
import TauCeti.CategoryTheory.Idempotents.SingleObj

/-!
# Tests: the Karoubi envelope of the one-object category on `k × k` lacks biproducts

Let `C₁` be the one-object category with endomorphism ring `k × k`. Its Karoubi envelope has the
objects `(0, 0)`, `(1, 0)`, `(0, 1)` and `(1, 1)`, given by the idempotents of `k × k`. The
endomorphisms of each of them commute, since they are elements of the commutative ring `k × k`.
By `CategoryTheory.Idempotents.Karoubi.singleObj_not_hasBinaryBiproduct`, the object `(1, 0)`
therefore has no biproduct with itself, and the Karoubi envelope of `C₁` does not have finite
biproducts.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

namespace TauCeti

universe u

/-- **In the Karoubi envelope of the one-object category on `k × k`, the object `(1, 0)` has no
biproduct with itself**, so this envelope does not have finite biproducts. -/
example (k : Type u) [Field k] :
    let P : Karoubi (SingleObj (k × k)) := ⟨SingleObj.star (k × k), ((1, 0) : k × k),
      by rw [SingleObj.comp_as_mul, Prod.mk_mul_mk, mul_one, mul_zero]⟩
    ¬ HasBinaryBiproduct P P :=
  Karoubi.singleObj_not_hasBinaryBiproduct _ fun h ↦ one_ne_zero congr(Prod.fst $h)

end TauCeti
