/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Morphisms out of coproducts in preadditive categories

Composition with the coprojections identifies an additive group of morphisms with a product.
-/

public section

namespace CategoryTheory.Preadditive

open Limits

variable {C : Type*} [Category* C] [Preadditive C] {J : Type*}

/-- A morphism from a coproduct is the same as a family of morphisms from the members. -/
theorem bijective_leftComp_of_isColimit {X : J → C} {P : C} {i : ∀ j, X j ⟶ P}
    (h : IsColimit (Cofan.mk P i)) (A : C) :
    Function.Bijective (AddMonoidHom.pi fun j ↦ Preadditive.leftComp A (i j)) :=
  ⟨fun _ _ hfg ↦ Cofan.IsColimit.hom_ext h _ _ (congr_fun hfg),
    fun f ↦ ⟨Cofan.IsColimit.desc h f, funext (Cofan.IsColimit.fac h f)⟩⟩

end CategoryTheory.Preadditive
