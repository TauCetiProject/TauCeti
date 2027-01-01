/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.PushHom.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additive transport of morphisms

Transport along one additive transition between preadditive stages preserves addition.
-/

public section

universe v' u' v u

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}
  {i j k l : J} {X : F.obj (.mk i)} {Y : F.obj (.mk j)}

/-- Transport along an additive transition functor preserves sums of parallel arrows. -/
@[simp]
lemma pushHom_add {a : i ⟶ k} {b : j ⟶ k}
    (φ ψ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y)
    (c : k ⟶ l) [Preadditive (F.obj (.mk k))] [Preadditive (F.obj (.mk l))]
    [(F.map c.toLoc).toFunctor.Additive]
    (ac : i ⟶ l) (bc : j ⟶ l) (ha : a ≫ c = ac) (hb : b ≫ c = bc) :
    pushHom (φ + ψ) c ac bc ha hb =
      pushHom φ c ac bc ha hb + pushHom ψ c ac bc ha hb := by
  simp only [pushHom_eq, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

end CategoryTheory.Pseudofunctor
