/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Under.Basic

/-!
# Automorphisms of algebras as maps under the base ring

For a commutative ring `R` and an `R`-algebra `Ω`, an `R`-algebra automorphism `g` of `Ω` gives the
endomorphism `g.toAlgHom.toUnder` of `R.mkUnder Ω` in `Under R`. This file records its value on the
identity and on products.

## Main statements

* `AlgEquiv.toAlgHom_toUnder_one`: the identity automorphism gives the identity.
* `AlgEquiv.toAlgHom_toUnder_mul`: the product `g * g'` gives the composite `g' ≫ g`.
-/

public section

open CategoryTheory

universe u

namespace AlgEquiv

variable {R : CommRingCat.{u}} {Ω : Type u} [CommRing Ω] [Algebra R Ω]

/-- The identity automorphism gives the identity of `Ω` in `Under R`. -/
@[simp]
lemma toAlgHom_toUnder_one : (1 : Ω ≃ₐ[R] Ω).toAlgHom.toUnder = 𝟙 (R.mkUnder Ω) := by
  ext a
  simp

/-- A product `g * g'` of automorphisms, which applies `g'` first, gives the composite
`g' ≫ g` in `Under R`. -/
lemma toAlgHom_toUnder_mul (g g' : Ω ≃ₐ[R] Ω) :
    (g * g').toAlgHom.toUnder = g'.toAlgHom.toUnder ≫ g.toAlgHom.toUnder :=
  (congrArg AlgHom.toUnder (AlgHom.ext fun a ↦ AlgEquiv.mul_apply g g' a)).trans
    (AlgHom.toUnder_comp _ _)

end AlgEquiv
