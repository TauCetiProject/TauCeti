/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# The Karoubi envelope of a commutative ring as a one-object category

For a commutative monoid `M`, the endomorphisms of each object of the Karoubi envelope of the
one-object category `SingleObj M` commute, since they are elements of `M`. If the endomorphisms
of `P ⊞ P` commute, then `P = 0`
(`CategoryTheory.Limits.isZero_of_hasBinaryBiproduct_of_comp_comm`). So for a commutative ring
`A`, no object of the Karoubi envelope of `SingleObj A` with nonzero idempotent has a biproduct
with itself.

## Main results

* `CategoryTheory.Idempotents.Karoubi.singleObj_comp_comm`.
* `CategoryTheory.Idempotents.Karoubi.singleObj_not_hasBinaryBiproduct`.
-/

public section

namespace CategoryTheory

open Limits

universe u

namespace Idempotents.Karoubi

/-- **Endomorphisms in the Karoubi envelope of a commutative monoid commute.** -/
theorem singleObj_comp_comm {M : Type u} [CommMonoid M] {P : Karoubi (SingleObj M)}
    (f g : P ⟶ P) : f ≫ g = g ≫ f :=
  Karoubi.hom_ext _ _ (by simp only [Karoubi.comp_f, SingleObj.comp_as_mul, mul_comm])

variable {A : Type u} [CommRing A]

/-- In the Karoubi envelope of a commutative ring, an object with nonzero idempotent has no
biproduct with itself. -/
theorem singleObj_not_hasBinaryBiproduct (P : Karoubi (SingleObj A)) (hP : P.p ≠ 0) :
    ¬ HasBinaryBiproduct P P := by
  intro _
  have h := (isZero_of_hasBinaryBiproduct_of_comp_comm singleObj_comp_comm).eq_of_src (𝟙 P) 0
  exact hP (by simpa using Karoubi.hom_ext_iff.1 h)

end Idempotents.Karoubi

end CategoryTheory
