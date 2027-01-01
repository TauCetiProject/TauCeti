/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.GroupTheory.CrossedCocycle.Continuous
public import TauCeti.GroupTheory.CrossedCocycle.LocallyConstant

/-!
# Locally constant crossed cocycles with values in an affine group

Let a monoid `Γ` with a topology act on an affine group `Spec H` over `k`. The locally constant
crossed cocycles with values in the points of `Spec H` form a subfunctor of the functor of all
crossed cocycles. For a topological group `Γ`, they are the crossed cocycles with open kernel.

## Main definitions

* `TauCeti.CommHopfAlgCat.locallyConstantCocycles`: the subfunctor of the locally constant cocycles.

## Main results

* `TauCeti.CommHopfAlgCat.mem_locallyConstantCocycles_iff_isOpen_ker`: a crossed cocycle on a
  topological group is locally constant exactly when its kernel is open.
-/

public section

open CategoryTheory

universe u v w w'

namespace TauCeti.CommHopfAlgCat

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k} {Γ : Type w}
  [TopologicalSpace Γ]

/-- The locally constant crossed cocycles with values in the points of `Spec H`. -/
noncomputable abbrev locallyConstantCocycles [Monoid Γ] (ρ : Γ →* Aut H) :
    Subfunctor (cocycleFunctor.{u, v, w, w'} ρ) :=
  crossedCocycleFunctor.locallyConstant _ _ _

/-- Membership in `TauCeti.CommHopfAlgCat.locallyConstantCocycles`, for a crossed cocycle for the
action on points. The general lemma `crossedCocycleFunctor.mem_locallyConstant_iff` is about the
values of a functor to groups, and unification does not find this functor from the type of `c`. -/
@[simp]
theorem mem_locallyConstantCocycles_iff [Monoid Γ] {ρ : Γ →* Aut H} {B : CommAlgCat.{w'} k}
    {c : CrossedCocycle (pointsAction ρ B)} :
    c ∈ (locallyConstantCocycles ρ).obj B ↔ IsLocallyConstant c :=
  crossedCocycleFunctor.mem_locallyConstant_iff

/-- A crossed cocycle on a topological group is locally constant exactly when its kernel is
open. -/
theorem mem_locallyConstantCocycles_iff_isOpen_ker [Group Γ] [SeparatelyContinuousMul Γ]
    {ρ : Γ →* Aut H} {B : CommAlgCat.{w'} k} {c : CrossedCocycle (pointsAction ρ B)} :
    c ∈ (locallyConstantCocycles ρ).obj B ↔ IsOpen (c.ker : Set Γ) :=
  mem_locallyConstantCocycles_iff.trans CrossedCocycle.isLocallyConstant_iff_isOpen_ker

end TauCeti.CommHopfAlgCat
