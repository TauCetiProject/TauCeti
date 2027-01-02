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
whose image consists of the matrices of determinant one. A homomorphism `G → GLₙ` of affine groups
factors through `SLₙ` exactly when its determinant is the trivial character of `G`.

## Main declarations

* `TauCeti.SpecialLinear.closedImmersion`: the closed immersion `SLₙ → GLₙ`.
* `TauCeti.SpecialLinear.onPoints_closedImmersion`: on points it is
  `TauCeti.SpecialLinear.pointsToGL`, whose image is computed in
  `TauCeti.SpecialLinear.mem_range_pointsToGL_iff`.
* `TauCeti.SpecialLinear.exists_coordinateMap_comp_eq_iff`: the homomorphisms to `GLₙ` that factor
  through `SLₙ`.
-/

public section

open CategoryTheory

namespace TauCeti.SpecialLinear

universe u w

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The standard closed immersion `SLₙ → GLₙ` over a commutative ring `R`. It is reducible so that
its matrices, which have size `(closedImmersion R n).dim`, are matrices of size `n` for `rw` and
`simp`. -/
noncomputable abbrev closedImmersion :
    GeneralLinear.ClosedImmersion R (coordinateHopfAlgebra R n) :=
  .ofHopfIdeal (definingHopfIdeal R n)

variable (A : Type w) [CommRing A] [Algebra R A]

/-- The matrix of a point of `SLₙ` under the closed immersion `SLₙ → GLₙ` is its matrix in `SLₙ`,
regarded as an invertible matrix. -/
@[simp]
theorem onPoints_closedImmersion : (closedImmersion R n).onPoints A = pointsToGL R n A := by
  ext1 x
  rw [GeneralLinear.ClosedImmersion.onPoints_eq, BialgHom.mapDomain_apply, pointsToGL_apply,
    toGL_pointsMulEquiv]

variable {R n} in
/-- **Homomorphisms to `SLₙ`**: a homomorphism to `GLₙ`, given by `f` on coordinate rings, factors
through `SLₙ` exactly when its determinant is the trivial character. -/
theorem exists_coordinateMap_comp_eq_iff {H : _root_.CommHopfAlgCat.{u} R}
    {f : GeneralLinear.coordinateHopfAlgebra R n ⟶ H} :
    (∃ g, coordinateMap R n ≫ g = f) ↔
      f.hom.mapGroupLike (GeneralLinear.determinantGroupLike R n) = 1 := by
  refine ⟨?_, fun h ↦ ⟨CommHopfAlgCat.liftQuotient _ f
    ((definingHopfIdeal_toIdeal_le_ker_iff R n _).2 (by simpa using congrArg GroupLike.val h)),
    CommHopfAlgCat.mkQuotient_comp_liftQuotient ..⟩⟩
  rintro ⟨g, rfl⟩
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.mapGroupLike_comp, MonoidHom.comp_apply,
    mapGroupLike_coordinateMap_determinantGroupLike, map_one]

end TauCeti.SpecialLinear
