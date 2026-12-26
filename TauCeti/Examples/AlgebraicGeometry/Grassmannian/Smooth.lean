/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Smooth

/-!
# Relative dimensions of Grassmannians of free sheaves

Over every scheme `X`, the Grassmannian `G(2, 𝒪_X⁴)` is smooth of relative dimension `4`, and
`G(1, 𝒪_X²)` is smooth of relative dimension `1`.
-/

public section

universe u

open AlgebraicGeometry

namespace TauCeti.Grassmannian.SmoothExamples

open TauCeti.AlgebraicGeometry FiniteLocallyFreeSheaf Scheme.Modules

variable (X : Scheme.{u})

/-- `G(2, 𝒪_X⁴)` has relative dimension `4`. -/
example : SmoothOfRelativeDimension 4
    (grassmannianToBase (free X (ULift.{u} (Fin 4))).obj 2) :=
  smoothOfRelativeDimension_grassmannianToBase _ 2 (n := 4) (by simp)

/-- `G(1, 𝒪_X²)` has relative dimension `1`. -/
example : SmoothOfRelativeDimension 1
    (grassmannianToBase (free X (ULift.{u} (Fin 2))).obj 1) :=
  smoothOfRelativeDimension_grassmannianToBase _ 1 (n := 2) (by simp)

end TauCeti.Grassmannian.SmoothExamples
