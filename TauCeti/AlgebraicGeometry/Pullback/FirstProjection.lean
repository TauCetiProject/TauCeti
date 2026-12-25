/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Scheme structure over the first factor of a pullback

The scoped instance `TauCeti.AlgebraicGeometry.PullbackFirstProjection.over` equips
`T ×_S X` with the structure over `T` given by the first projection.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.PullbackFirstProjection

universe u

/-- The structure over the first factor given by the first projection. -/
noncomputable scoped instance over {T S X : Scheme.{u}}
    (s : T ⟶ S) (f : X ⟶ S) : (pullback s f).Over T :=
  ⟨pullback.fst s f⟩

/-- With the first-projection instance the structure morphism is the first projection. -/
@[simp]
theorem over_hom {T S X : Scheme.{u}} (s : T ⟶ S) (f : X ⟶ S) :
    CategoryTheory.over (pullback s f) T (over s f) = pullback.fst s f := rfl

end TauCeti.AlgebraicGeometry.PullbackFirstProjection
