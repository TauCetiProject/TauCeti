/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action
public import TauCeti.Geometry.Shimura.AutomorphicBundles.ClassicalForms.AutomorphyFactor.Basic

/-!
# Functors from action categories associated to automorphy factors

An automorphy factor (an action 1-cocycle) defines a functor `ActionCategory G X ⥤ SingleObj H`.
For group actions this agrees with Mathlib's uncurrying of the corresponding semidirect-product
homomorphism.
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

/-- For a group action, the cocycle functor agrees with uncurrying its semidirect-product
homomorphism. -/
theorem toFunctor_eq_uncurry {K L : Type*} [Group K] [MulAction K X] [Group L]
    (C : AutomorphyFactor K X L) :
    C.toFunctor =
      ActionCategory.uncurry (ActionCategory.curry C.toFunctor)
        (ActionCategory.curry_apply_right _) := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro a b f
  simp only [ActionCategory.uncurry_map, ActionCategory.curry_apply_left, toFunctor_map,
    ActionCategory.homOfPair_hom, heq_eq_eq]
  -- The source of `homOfPair b.back f.hom` is the point `f.hom⁻¹ • b.back`.
  change C f.hom a.back = C f.hom (f.hom⁻¹ • b.back)
  have hf : f.hom • a.back = b.back := f.map_val
  rw [← hf, inv_smul_smul]

end TauCeti.AutomorphicBundles.AutomorphyFactor
