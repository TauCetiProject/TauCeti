/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic

/-!
# The closed immersion of `SLₙ` into `GLₙ`

The coordinate morphism `O(GLₙ) → O(SLₙ)` over a commutative ring `R` is surjective, so it is a
closed immersion of `SLₙ` into `GLₙ` in the sense of `TauCeti.GeneralLinear.ClosedImmersion`. On
points with values in a commutative `R`-algebra `A` it is the inclusion of `SLₙ(A)` into `GLₙ(A)`,
whose image consists of the matrices of determinant one.

## Main declarations

* `TauCeti.SpecialLinear.closedImmersion`: the closed immersion `SLₙ → GLₙ`.
* `TauCeti.SpecialLinear.onPoints_closedImmersion`: on points it is
  `TauCeti.SpecialLinear.pointsToGL`, whose image is computed in
  `TauCeti.SpecialLinear.mem_range_pointsToGL_iff`.
-/

public section

namespace TauCeti.SpecialLinear

universe u w

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The standard closed immersion `SLₙ → GLₙ` over a commutative ring `R`. It is reducible so that
its matrices, which have size `(closedImmersion R n).dim`, are matrices of size `n` for `rw` and
`simp`. -/
noncomputable abbrev closedImmersion :
    GeneralLinear.ClosedImmersion R (coordinateHopfAlgebra R n) where
  dim := n
  coord := (coordinateMap R n).hom
  surjective := CommHopfAlgCat.mkQuotient_surjective _ _

variable (A : Type w) [CommRing A] [Algebra R A]

/-- The matrix of a point of `SLₙ` under the closed immersion `SLₙ → GLₙ` is its matrix in `SLₙ`,
regarded as an invertible matrix. -/
@[simp]
theorem onPoints_closedImmersion : (closedImmersion R n).onPoints A = pointsToGL R n A := by
  ext1 x
  rw [GeneralLinear.ClosedImmersion.onPoints_eq, BialgHom.mapDomain_apply, pointsToGL_apply,
    toGL_pointsMulEquiv]

end TauCeti.SpecialLinear
