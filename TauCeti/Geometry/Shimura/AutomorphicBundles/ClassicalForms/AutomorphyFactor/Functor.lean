/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Action.Curry
public import TauCeti.Geometry.Shimura.AutomorphicBundles.ClassicalForms.AutomorphyFactor.Basic

/-!
# Functors from action categories associated to automorphy factors

An automorphy factor (an action 1-cocycle) defines a functor `ActionCategory G X ⥤ SingleObj H`.
For group actions, `ActionCategory.uncurry_curry` recovers this functor from its curried form.
-/

public section

open CategoryTheory

namespace TauCeti.AutomorphicBundles.AutomorphyFactor

variable {G X H : Type*} [Monoid G] [MulAction G X] [Monoid H]
    (B : AutomorphyFactor G X H)

/-- The functor `ActionCategory G X ⥤ SingleObj H` associated with an action 1-cocycle. -/
def toFunctor : ActionCategory G X ⥤ SingleObj H where
  obj _ := SingleObj.star H
  map {a _} f := B f.hom a.back
  map_id a := B.map_one a.back
  map_comp {a b _} f g := by
    have hf : f.hom • a.back = b.back := f.map_val
    rw [ActionCategory.comp_hom, SingleObj.comp_as_mul, ← hf]
    exact B.map_mul g.hom f.hom a.back

@[simp] theorem toFunctor_obj (a : ActionCategory G X) :
    B.toFunctor.obj a = SingleObj.star H := (rfl)

@[simp] theorem toFunctor_map {a b : ActionCategory G X} (f : a ⟶ b) :
    B.toFunctor.map f = B f.hom a.back := (rfl)

end TauCeti.AutomorphicBundles.AutomorphyFactor
