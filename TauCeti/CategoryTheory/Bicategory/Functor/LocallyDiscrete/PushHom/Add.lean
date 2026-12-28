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

For a pseudofunctor with additive transitions, transport to a common stage preserves addition.
-/

public section

universe v' u' v u

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}
  [∀ j : J, Preadditive (F.obj (.mk j))]
  [∀ {i j : J} (a : i ⟶ j), (F.map a.toLoc).toFunctor.Additive]
  {i j k l : J} {X : F.obj (.mk i)} {Y : F.obj (.mk j)}

/-- Transport along an additive transition functor preserves sums of parallel arrows. -/
@[simp]
lemma pushHom_add {a : i ⟶ k} {b : j ⟶ k}
    (φ ψ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y)
    (c : k ⟶ l) (ac : i ⟶ l) (bc : j ⟶ l) (ha : a ≫ c = ac) (hb : b ≫ c = bc) :
    pushHom (φ + ψ) c ac bc ha hb =
      pushHom φ c ac bc ha hb + pushHom ψ c ac bc ha hb := by
  simp only [pushHom_eq, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

end CategoryTheory.Pseudofunctor
