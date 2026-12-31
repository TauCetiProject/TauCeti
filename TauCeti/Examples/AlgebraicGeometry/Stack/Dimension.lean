/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Dimension
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Dimension of algebraic stacks: examples

* The stack of `Spec K`, for a field `K`, has dimension zero.
* A stack with a smooth atlas `Spec K ⟶ X` of relative dimension one has dimension `-1`. This is the
  computation of the dimension of the classifying stack of a smooth group of dimension one over `K`,
  such as `𝔾_m` or `𝔾_a`. That the projection from `Spec K` to such a classifying stack is a smooth
  atlas of relative dimension one is not proved here.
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

/-- The stack of the spectrum of a field has dimension zero. -/
theorem dim_ofScheme_Spec_field : dim (ofScheme (Spec (.of K))).toSchPseudofunctor = 0 := by
  rw [dim_ofScheme]
  simp

/-- A stack with a smooth atlas `Spec K ⟶ X` of relative dimension one has dimension `-1`. -/
example {X : SchPseudofunctor.{u}} {a : (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ X}
    (ha : SmoothAtlas a) (h : ∀ p, relDimAt a p = 1) : dim X = ((-1 : ℤ) : EInt) :=
  dim_eq_neg_of_smoothAtlas ha h

/-- If `U ⟶ Spec K` is smooth of relative dimension `n`, then the stack of `U` has dimension `n` at
every point, and the induced morphism of stacks has relative dimension `n` there. -/
example {U : Scheme.{u}} (n : ℕ) (h : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension n h] (u : U) :
    (dimAt (ofScheme U).toSchPseudofunctor (schemeEquivPointSet U u) : EInt) = (n : ℤ) ∧
      relDimAt (X := (ofScheme U).toSchPseudofunctor)
        (Y := (ofScheme (Spec (.of K))).toSchPseudofunctor)
        (ofSheafMap (Scheme.fppfTopology.yoneda.map h)) (schemeEquivPointSet U u) = n :=
  ⟨dimAt_of_smoothOfRelativeDimension n h u, relDimAt_of_smoothOfRelativeDimension n h u⟩

end TauCeti.StackDimensionExample
