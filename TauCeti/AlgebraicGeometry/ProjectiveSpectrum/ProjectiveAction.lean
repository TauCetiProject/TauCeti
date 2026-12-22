/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FamilyLinearAction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Rescaling
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# Projective scheme transformations modulo scalars

A unit scalar acts trivially on `Proj(Sym M)`, as a scheme automorphism.
The same holds for families over any coefficient algebra, including nonreduced
algebras. Consequently the action of invertible matrices on projective schemes
factors through Mathlib's projective general linear group.

The module `M` denotes homogeneous linear coordinates. The action uses inverse
pullback, as in `AlgebraicGeometry.Proj.symmetricAlgebraAut`. To describe lines
in a finite free module, take its dual as coordinate module. This file constructs
the homomorphism to scheme automorphisms and scalar invariance of families;
`PGL(ι, R)` here is Mathlib's quotient of matrices by scalar units. Over a
general ring this quotient need not exhaust the `R`-points of the projective
general linear group scheme.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f.
* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79
  (1955), §2, second lemma.
-/

public section

open CategoryTheory TauCeti.SymmetricAlgebra
open scoped TensorProduct MatrixGroups

namespace AlgebraicGeometry.Proj

universe u

variable (R : Type u) [CommRing R] {M : Type u} [AddCommMonoid M] [Module R M]

/-- A unit scalar induces the identity projective scheme isomorphism. -/
@[simp]
theorem symmetricAlgebraMapIso_smulOfUnit (c : Rˣ) :
    symmetricAlgebraMapIso R (LinearEquiv.smulOfUnit (M := M) c) = Iso.refl _ := by
  apply Iso.ext
  rw [symmetricAlgebraMapIso_hom, Iso.refl_hom,
    ← map_id (𝒜 := homogeneousSubmodule R M)]
  symm
  apply map_eq_of_unit_rescaling _ _ (c.map (algebraMap R (_root_.SymmetricAlgebra R M)))
  intro n a ha
  simpa only [_root_.SymmetricAlgebra.gradedMap_apply, GradedRingHom.id_apply,
    Units.coe_map, MonoidHom.coe_ofClass, AlgHom.id_apply] using
    AlgHom.apply_eq_pow_mul_of_forall_ι_eq (AlgHom.id R _)
    (_root_.SymmetricAlgebra.map R (LinearEquiv.smulOfUnit (M := M) c).toLinearMap)
    (algebraMap R _ c) (fun m ↦ by
      simp [LinearEquiv.smulOfUnit, Units.smul_def, Algebra.smul_def]) ha

/-- Scalar linear automorphisms lie in the kernel of the projective scheme action. -/
@[simp]
theorem symmetricAlgebraAut_smulOfUnit (c : Rˣ) :
    symmetricAlgebraAut R (LinearEquiv.smulOfUnit (M := M) c) = 1 := by
  apply Aut.ext
  simp only [symmetricAlgebraAut_apply, symmetricAlgebraMapIso_symm,
    symmetricAlgebraMapIso_smulOfUnit, Iso.refl_symm, Aut.one_asIso]

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Scalar matrices in a family act trivially on the entire base-changed projective
scheme, for arbitrary coefficient algebras. -/
@[simp]
theorem symmetricAlgebraFamilyAut_smulOfUnit (c : Sˣ) :
    symmetricAlgebraFamilyAut R S M
      (LinearEquiv.smulOfUnit (M := S ⊗[R] M) c) = 1 := by
  apply Aut.ext
  rw [symmetricAlgebraFamilyAut_apply, symmetricAlgebraMapIso_symm,
    symmetricAlgebraMapIso_smulOfUnit]
  simp

end AlgebraicGeometry.Proj

namespace Matrix.ProjGenLinGroup

universe u v

variable (R : Type (max u v)) (ι : Type v) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The projective general linear group acts by scheme automorphisms on
`Proj(Sym_R (ι → R))`, with `ι → R` viewed as homogeneous coordinates. -/
noncomputable def symmetricAlgebraAut :
    PGL(ι, R) →* Aut (AlgebraicGeometry.Proj (homogeneousSubmodule R (ι → R))) :=
  lift
    ((AlgebraicGeometry.Proj.symmetricAlgebraAut R).comp
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (ι → R)).toMonoidHom.comp
        Matrix.GeneralLinearGroup.toLin.toMonoidHom)) (MonoidHom.ext fun c ↦ by
      simp only [MonoidHom.comp_apply, one_apply, MulEquiv.coe_toMonoidHom]
      have hc :
          LinearMap.GeneralLinearGroup.generalLinearEquiv R (ι → R)
            (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.scalar ι c)) =
            LinearEquiv.smulOfUnit (M := ι → R) c := by
        ext v i
        simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.mulVec_diagonal,
          LinearEquiv.smulOfUnit, Units.smul_def]
      rw [hc]
      exact AlgebraicGeometry.Proj.symmetricAlgebraAut_smulOfUnit R c)

/-- A projective matrix class acts by inverse pullback along its linear representative. -/
@[simp]
theorem symmetricAlgebraAut_mk (g : GL ι R) :
    symmetricAlgebraAut R ι (mk g) =
      AlgebraicGeometry.Proj.symmetricAlgebraAut R
        (LinearMap.GeneralLinearGroup.generalLinearEquiv R (ι → R)
          (Matrix.GeneralLinearGroup.toLin g)) :=
  lift_mk _ g

/-- Every projective matrix transformation fixes the coefficient structure morphism. -/
@[reassoc (attr := simp)]
theorem symmetricAlgebraAut_hom_projToSpec (g : PGL(ι, R)) :
    (symmetricAlgebraAut R ι g).asIso.hom ≫ projToSpec R (ι → R) =
      projToSpec R (ι → R) := by
  induction g using induction_on with
  | mk g => simp

end Matrix.ProjGenLinGroup
