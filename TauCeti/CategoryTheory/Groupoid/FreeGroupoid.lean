/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.FreeGroupoid

/-!
# The free groupoid on a quiver: values of a lift

Mathlib's `Quiver.FreeGroupoid.lift φ` extends a prefunctor `φ` from a quiver to a groupoid to a
functor from the free groupoid, and `Quiver.FreeGroupoid.lift_spec` says that it restricts to `φ`,
as an equality of prefunctors. This file records its value on a single generator.

## Main results

* `Quiver.FreeGroupoid.lift_map_of`: the extension of `φ` takes the generator `f` to `φ.map f`.
-/

public section

namespace Quiver.FreeGroupoid

open CategoryTheory

variable {V : Type*} [Quiver V] {G : Type*} [Groupoid G]

/-- The extension of a prefunctor to the free groupoid has the prescribed value on a generator. -/
@[simp]
theorem lift_map_of (φ : V ⥤q G) {a b : V} (f : a ⟶ b) :
    (lift φ).map ((of V).map f) = φ.map f := by
  simpa using! Prefunctor.congr_hom (lift_spec φ) f

end Quiver.FreeGroupoid
