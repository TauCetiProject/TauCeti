/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AddChar
import TauCeti.Algebra.Group.AddChar.Star

/-!
# The self-adjoint part of the standard adelic character

The standard additive character on the adeles of a CM field is invariant under conjugation
because its infinite and finite factors are. Consequently it factors through the projection
`x ↦ (x + star x) / 2` onto the self-adjoint adeles. We use the product model of the adeles to
apply the componentwise conjugation.

## Main results

* `TauCeti.GlobalNumberFields.adeleAddChar_star`: conjugation fixes the standard character.
* `TauCeti.GlobalNumberFields.adeleAddChar_inv_two_smul_add_star`: the value of the standard
  character at the self-adjoint part of an adele equals its value at the adele.
-/

public section

open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The standard additive character of the adeles of a CM field is invariant under conjugation. -/
@[simp]
theorem adeleAddChar_star (a : InfiniteAdeleRing E × 𝔸ᶠ[E]) :
    adeleAddChar E (star a : InfiniteAdeleRing E × 𝔸ᶠ[E]) = adeleAddChar E a := by
  rw [adeleAddChar_apply, adeleAddChar_apply]
  -- The product star acts on the two components separately.
  change infiniteAdeleAddChar E (star a.1) * finiteAdeleAddChar E (star a.2) = _
  rw [infiniteAdeleAddChar_star, finiteAdeleAddChar_star]

/-- For the standard additive character of the adeles of a CM field,
`ψ((a + star a) / 2) = ψ(a)`. -/
theorem adeleAddChar_inv_two_smul_add_star (a : InfiniteAdeleRing E × 𝔸ᶠ[E]) :
    adeleAddChar E ((2 : E)⁻¹ • (a + star a) : InfiniteAdeleRing E × 𝔸ᶠ[E]) =
      adeleAddChar E a :=
  letI : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
  AddChar.map_invOf_two_smul_add_star (A := InfiniteAdeleRing E × 𝔸ᶠ[E]) E
    (adeleAddChar E) adeleAddChar_star a

end TauCeti.GlobalNumberFields
