/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.HilbertFamily.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Base change of the projective families cut out by Grassmannian points

The change of coefficients of the homogeneous equations gives a cartesian square of
projective families over any map of affine test schemes.
-/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial TensorProduct
open Scheme.IdealSheafData

namespace Module.Grassmannian

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {d k : ℕ}
  (N : G(k, A ⊗[R] homogeneousSubmodule σ R d; A))
  (B : Type u) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- The projective family over the extended coefficients maps to the original family. -/
noncomputable def polynomialFamilyBaseChangeMap :
    Proj (N.map (IsScalarTower.toAlgHom R A B)).polynomialHomogeneousIdeal.quotientGrading ⟶
      Proj N.polynomialHomogeneousIdeal.quotientGrading :=
  let i := N.polynomialHomogeneousIdeal.projι
  let j := (N.map (IsScalarTower.toAlgHom R A B)).polynomialHomogeneousIdeal.projι
  j.toImage ≫
    subschemeMap j.ker i.ker (TauCeti.MvPolynomial.projectiveCoeffMap σ A B)
      (le_map_iff_comap_le.mpr
        (N.comap_projectiveCoeffMap_ker_projι_polynomialHomogeneousIdeal B).le) ≫
    inv i.toImage

/-- The map of projective families commutes with the ambient change of coefficients. -/
@[reassoc]
theorem polynomialFamilyBaseChangeMap_projι :
    N.polynomialFamilyBaseChangeMap B ≫ N.polynomialHomogeneousIdeal.projι =
      (N.map (IsScalarTower.toAlgHom R A B)).polynomialHomogeneousIdeal.projι ≫
        TauCeti.MvPolynomial.projectiveCoeffMap σ A B := by
  have hi : inv N.polynomialHomogeneousIdeal.projι.toImage ≫ N.polynomialHomogeneousIdeal.projι =
      N.polynomialHomogeneousIdeal.projι.ker.subschemeι := by
    rw [← cancel_epi N.polynomialHomogeneousIdeal.projι.toImage, IsIso.hom_inv_id_assoc]
    exact N.polynomialHomogeneousIdeal.projι.toImage_imageι.symm
  simp only [polynomialFamilyBaseChangeMap, Category.assoc, hi, subschemeMap_subschemeι,
    Scheme.Hom.toImage_imageι_assoc]

/-- Extending the coefficients of the equations computes the scheme-theoretic base change. -/
theorem isPullback_polynomialFamilyBaseChangeMap :
    IsPullback (N.polynomialFamilyBaseChangeMap B)
      ((N.map (IsScalarTower.toAlgHom R A B)).polynomialHomogeneousIdeal.projι ≫
        Proj.toSpecCoeff (homogeneousSubmodule σ B))
      (N.polynomialHomogeneousIdeal.projι ≫ Proj.toSpecCoeff (homogeneousSubmodule σ A))
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  exact (isPullback_of_isClosedImmersion _ _ _ _
    (N.polynomialFamilyBaseChangeMap_projι B).symm
    (N.comap_projectiveCoeffMap_ker_projι_polynomialHomogeneousIdeal B)).flip.paste_vert
      (TauCeti.MvPolynomial.isPullback_projectiveCoeffMap σ A B)

end Module.Grassmannian
