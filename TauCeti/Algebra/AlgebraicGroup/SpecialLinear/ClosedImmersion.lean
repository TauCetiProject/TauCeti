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
  `TauCeti.SpecialLinear.pointsToGL`.
* `TauCeti.SpecialLinear.mem_range_onPoints_closedImmersion_iff`: its points are the matrices of
  determinant one.
-/

public section

open Matrix

namespace TauCeti.SpecialLinear

universe u w

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The standard closed immersion `SLₙ → GLₙ` over a commutative ring `R`. -/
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

variable {A}

/-- The points of `SLₙ` in `GLₙ(A)` are the matrices of determinant one. -/
theorem mem_range_onPoints_closedImmersion_iff {g : GL (Fin n) A} :
    g ∈ ((closedImmersion R n).onPoints A).range ↔ GeneralLinearGroup.det g = 1 := by
  rw [← MonoidHom.mem_ker, ← SpecialLinearGroup.range_toGL_eq_ker_det, onPoints_closedImmersion,
    MonoidHom.mem_range, MonoidHom.mem_range,
    (pointsMulEquiv (R := R) (A := A) n).surjective.exists]
  exact exists_congr fun x ↦ by rw [pointsToGL_apply]

end TauCeti.SpecialLinear
