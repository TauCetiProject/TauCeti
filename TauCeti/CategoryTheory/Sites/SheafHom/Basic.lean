/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.SheafHom

/-!
# The sheaf of morphisms between two sheaves

For sheaves `F` and `G` on a site, Mathlib has two descriptions of the sheaf of local morphisms:
`sheafHom F G`, whose sections over `U` are the morphisms between the restrictions of the sheaves,
and `presheafHom F.obj G.obj`, whose sections over `U` are the morphisms between the restrictions of
the presheaves. This file gives the value of Mathlib's isomorphism `sheafHom'Iso` between them.

## Main results

* `CategoryTheory.sheafHom'Iso_hom_app_apply`: the isomorphism sends a morphism of restricted
  sheaves to the morphism of the restricted presheaves.
-/

public section

universe v v' u u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Type u'} [Category.{v'} A]

-- The value formula is tried before `simp` rewrites the type of its left side.
/-- Mathlib's isomorphism from the presheaf of types underlying `sheafHom F G` to `presheafHom F G`
sends a morphism of restricted sheaves to that of restricted presheaves. -/
@[simp↓]
theorem sheafHom'Iso_hom_app_apply (F G : Sheaf J A) (U : Cᵒᵖ)
    (φ : (J.overPullback A U.unop).obj F ⟶ (J.overPullback A U.unop).obj G) :
    (sheafHom'Iso F G).hom.app U φ = φ.hom :=
  (rfl)

end CategoryTheory
