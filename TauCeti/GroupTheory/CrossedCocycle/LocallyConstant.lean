/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Functor

/-!
# The functor of locally constant crossed cocycles

Let a monoid `Γ` with a topology act on the values of a functor `P` to groups. The locally constant
crossed cocycles of `Γ` form a subfunctor of the functor of crossed cocycles with values in `P`,
since a change of coefficients preserves local constancy. No topology on the groups is involved.

If `Γ` is a topological group, a crossed cocycle is locally constant exactly when its kernel is open
(`TauCeti.CrossedCocycle.isLocallyConstant_iff_isOpen_ker`).

## Main definitions

* `TauCeti.crossedCocycleFunctor.locallyConstant`: the subfunctor of locally constant crossed
  cocycles.
-/

public section

open CategoryTheory

universe v u u₁ w

namespace TauCeti.crossedCocycleFunctor

variable {C : Type u} [Category.{v} C] {Γ : Type w} [Monoid Γ] [TopologicalSpace Γ]
  {P : C ⥤ _root_.GrpCat.{u₁}} {φ : ∀ X, Γ →* MulAut (P.obj X)}
  {hφ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (γ : Γ) (n : P.obj X), P.map f (φ X γ n) = φ Y γ (P.map f n)}

variable (P φ hφ) in
/-- The subfunctor of the locally constant crossed cocycles of a monoid with a topology. -/
def locallyConstant : Subfunctor (crossedCocycleFunctor P φ hφ) where
  obj X := {c : CrossedCocycle (φ X) | IsLocallyConstant c}
  map {X Y} f (c : CrossedCocycle (φ X)) hc := by
    refine Set.mem_preimage.2 ?_
    rw [crossedCocycleFunctor_map_eq_map]
    refine Set.mem_ofPred.2 ?_
    rw [funext (CrossedCocycle.map_apply _ _ c)]
    exact IsLocallyConstant.comp hc (P.map f)

/-- Membership in `locallyConstant`. -/
@[simp]
theorem mem_locallyConstant_iff {X : C} {c : CrossedCocycle (φ X)} :
    c ∈ (locallyConstant P φ hφ).obj X ↔ IsLocallyConstant c :=
  Iff.rfl

end TauCeti.crossedCocycleFunctor
