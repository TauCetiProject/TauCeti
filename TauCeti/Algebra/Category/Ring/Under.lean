/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Under.Basic

/-!
# Isomorphisms of algebras as isomorphisms under the base ring

For a commutative ring `R`, Mathlib's `AlgEquiv.toUnder` turns an isomorphism of commutative
`R`-algebras into an isomorphism in `Under R`, and `AlgEquiv.toUnder_trans` gives its value on a
composite. This file records its value on the identity.

## Main statements

* `AlgEquiv.toUnder_refl`: the identity of an `R`-algebra gives the identity isomorphism.
-/

public section

open CategoryTheory

universe u

namespace AlgEquiv

variable {R : CommRingCat.{u}} {A : Type u} [CommRing A] [Algebra R A]

/-- The identity of an `R`-algebra `A` gives the identity isomorphism of `A` in `Under R`. -/
@[simp]
lemma toUnder_refl : (AlgEquiv.refl : A ≃ₐ[R] A).toUnder = Iso.refl (R.mkUnder A) := by
  ext a
  simp

end AlgEquiv
