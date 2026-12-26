/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar

/-!
# Projective scheme transformations modulo scalars

Invertible matrices act on `Proj(Sym_R (ι → R))` through their action on the homogeneous
coordinates (`Matrix.GeneralLinearGroup.symmetricAlgebraAut`). A unit scalar acts trivially,
as a scheme automorphism (`AlgebraicGeometry.Proj.symmetricAlgebraAut_smulOfUnit`), so this
action factors through Mathlib's projective general linear group
(`Matrix.ProjGenLinGroup.symmetricAlgebraAut`).

The module `ι → R` denotes homogeneous linear coordinates. The action uses inverse
pullback, as in `AlgebraicGeometry.Proj.symmetricAlgebraAut`. To describe lines
in a finite free module, take its dual as coordinate module. This file constructs
the homomorphisms to scheme automorphisms; `PGL(ι, R)` here is Mathlib's quotient of
matrices by scalar units. Over a general ring this quotient need not exhaust the `R`-points
of the projective general linear group scheme.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f.
* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79
  (1955), §2, second lemma.
-/

public section

open CategoryTheory TauCeti.SymmetricAlgebra
open scoped MatrixGroups

namespace Matrix.GeneralLinearGroup

universe u v

variable (R : Type (max u v)) (ι : Type v) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The general linear group acts by scheme automorphisms on
`Proj(Sym_R (ι → R))`, through its action on the homogeneous coordinates `ι → R`. -/
noncomputable def symmetricAlgebraAut :
    GL ι R →* Aut (AlgebraicGeometry.Proj (homogeneousSubmodule R (ι → R))) :=
  (AlgebraicGeometry.Proj.symmetricAlgebraAut R).comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (ι → R)).toMonoidHom.comp
      toLin.toMonoidHom)

/-- A matrix acts by inverse pullback along its linear automorphism. -/
@[simp]
theorem symmetricAlgebraAut_apply (g : GL ι R) :
    symmetricAlgebraAut R ι g =
      AlgebraicGeometry.Proj.symmetricAlgebraAut R
        (LinearMap.GeneralLinearGroup.generalLinearEquiv R (ι → R) (toLin g)) :=
  (rfl)

end Matrix.GeneralLinearGroup

namespace Matrix.ProjGenLinGroup

universe u v

variable (R : Type (max u v)) (ι : Type v) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The projective general linear group acts by scheme automorphisms on
`Proj(Sym_R (ι → R))`, with `ι → R` viewed as homogeneous coordinates. -/
noncomputable def symmetricAlgebraAut :
    PGL(ι, R) →* Aut (AlgebraicGeometry.Proj (homogeneousSubmodule R (ι → R))) :=
  lift (GeneralLinearGroup.symmetricAlgebraAut R ι) (MonoidHom.ext fun c ↦ by
    rw [MonoidHom.comp_apply, one_apply, GeneralLinearGroup.symmetricAlgebraAut_apply,
      GeneralLinearGroup.generalLinearEquiv_toLin_scalar,
      AlgebraicGeometry.Proj.symmetricAlgebraAut_smulOfUnit])

/-- A projective matrix class acts through any matrix representative. -/
@[simp]
theorem symmetricAlgebraAut_mk (g : GL ι R) :
    symmetricAlgebraAut R ι (mk g) = GeneralLinearGroup.symmetricAlgebraAut R ι g :=
  lift_mk _ g

/-- Every projective matrix transformation fixes the coefficient structure morphism. -/
@[reassoc (attr := simp)]
theorem symmetricAlgebraAut_hom_projToSpec (g : PGL(ι, R)) :
    (symmetricAlgebraAut R ι g).asIso.hom ≫ projToSpec R (ι → R) =
      projToSpec R (ι → R) := by
  induction g using induction_on with
  | mk g => simp

end Matrix.ProjGenLinGroup
