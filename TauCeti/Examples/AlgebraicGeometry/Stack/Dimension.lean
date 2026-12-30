/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Dimension
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.FiberDimension

/-!
# Dimension of algebraic stacks: examples

* The stack of `Spec K`, for a field `K`, has dimension zero.
* A stack with a smooth atlas `Spec K ⟶ X` of relative dimension `g` has dimension `-g`. This is the
  computation of the dimension of the classifying stack of a smooth group of dimension `g` over `K`.
  That the projection from `Spec K` to such a classifying stack is a smooth atlas of relative
  dimension `g` is not proved here.
* A morphism `U ⟶ Spec K` smooth of relative dimension `n` has relative dimension `n` at every point
  as a morphism of stacks, and `U` has dimension `n` at every point. Computed on the atlas `U`, the
  dimension of `Spec K` is therefore `n - n = 0`.
-/

public section

open CategoryTheory
open scoped Pseudofunctor.StrongTrans

universe u

namespace TauCeti.StackDimensionExample

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry StackInGroupoids SchPseudofunctor

variable (K : Type u) [Field K]

/-- The spectrum of a field has local dimension zero. -/
theorem topologicalKrullDimAt_spec_field (x : Spec (.of K)) :
    topologicalKrullDimAt (Spec (.of K)) x = (0 : ℕ) :=
  topologicalKrullDimAt_eq_zero_of_isOpen_singleton (isOpen_discrete _)

/-- The stack of the spectrum of a field has dimension zero. -/
theorem dim_ofScheme_spec_field : dim (ofScheme (Spec (.of K))).toSchPseudofunctor = 0 := by
  rw [dim_ofScheme, iSup_topologicalKrullDimAt]
  simp_rw [topologicalKrullDimAt_spec_field, ENat.WithBot.toEInt_iSup, ENat.WithBot.toEInt_natCast]
  exact ciSup_const

/-- A stack with a smooth atlas `Spec K ⟶ X` of relative dimension `g` has dimension `-g`. -/
theorem dim_eq_neg_of_smoothAtlas {X : SchPseudofunctor.{u}}
    {a : (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ X} (ha : SmoothAtlas a) {g : ℕ}
    (hg : ∀ p, relDimAt a p = g) : dim X = ((-g : ℤ) : EInt) := by
  rw [dim_eq_iSup_of_surjective ha.pointSetOfHom_surjective]
  simp_rw [dimAt_eq_sub (Spaces.smoothSpace_def ▸ ha.smooth)
    (topologicalKrullDimAt_spec_field K _), hg, Nat.cast_zero, zero_sub]
  exact ciSup_const

variable {K}

/-- A morphism of schemes smooth of relative dimension `n` has relative dimension `n` as a morphism
of stacks. -/
theorem relDimAt_of_smoothOfRelativeDimension {U T : Scheme.{u}} (n : ℕ) (h : U ⟶ T)
    [SmoothOfRelativeDimension n h] (u : U) :
    relDimAt (X := (ofScheme U).toSchPseudofunctor) (Y := (ofScheme T).toSchPseudofunctor)
      (ofSheafMap (Scheme.fppfTopology.yoneda.map h)) (schemeEquivPointSet U u) = n := by
  have : Smooth h := SmoothOfRelativeDimension.smooth n h
  have hu := relDimAt_ofSheafMap_yoneda_map h u
  rw [h.fiberDimAt_eq_of_smoothOfRelativeDimension n] at hu
  exact_mod_cast hu

/-- A scheme smooth of relative dimension `n` over a field has dimension `n` at every point of its
stack. -/
theorem dimAt_of_smoothOfRelativeDimension {U : Scheme.{u}} (n : ℕ) (h : U ⟶ Spec (.of K))
    [SmoothOfRelativeDimension n h] (u : U) :
    (dimAt (ofScheme U).toSchPseudofunctor (schemeEquivPointSet U u) : EInt) = (n : ℤ) := by
  have : Smooth h := SmoothOfRelativeDimension.smooth n h
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian h
  rw [dimAt_ofScheme, h.topologicalKrullDimAt_eq_add_fiberDimAt, topologicalKrullDimAt_spec_field,
    h.fiberDimAt_eq_of_smoothOfRelativeDimension n, Nat.cast_zero, zero_add,
    ENat.WithBot.toEInt_natCast]

end TauCeti.StackDimensionExample
