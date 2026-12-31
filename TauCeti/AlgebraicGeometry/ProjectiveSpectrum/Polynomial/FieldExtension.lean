/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ZeroLocus
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.CoefficientMap
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.RingTheory.MvPolynomial.Quotient.Basic

/-!
# Scalar extension of projective zero loci

The map on projective spaces induced by extending polynomial coefficients
is cartesian over the coefficient rings. The projective quotient defined by extended homogeneous
equations represents the pullback of the original closed subscheme over arbitrary coefficient
rings: the projection `HomogeneousIdeal.projCoeffMap` between them is cartesian over the
coefficient rings (`HomogeneousIdeal.isPullback_projCoeffMap`), with no flatness hypothesis.
The underlying closed sets agree over any field, so, for finitely many variables,
dimension is preserved even for inseparable extensions.
-/

public section

open AlgebraicGeometry CategoryTheory ProjectiveSpectrum TauCeti.AlgebraicGeometry

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Quotients by extended homogeneous ideals -/

namespace HomogeneousIdeal

open MvPolynomial hiding map
open TauCeti.MvPolynomial

variable {σ : Type v} {R S : Type (max u v)} [CommRing R] [CommRing S] [Algebra R S]
  (I : HomogeneousIdeal (homogeneousSubmodule σ R))
  (J : HomogeneousIdeal (homogeneousSubmodule σ S))
  (hJ : J.toIdeal = I.toIdeal.map (MvPolynomial.map (algebraMap R S)))

/-- Extending the coefficients of polynomials descends to a graded homomorphism from the quotient
by a homogeneous ideal to the quotient by the extended ideal. -/
noncomputable def quotientCoeffMap : I.quotientGrading →+*ᵍ J.quotientGrading :=
  I.quotientGradingMap J (gradedCoeffMap σ R S) (by
    rw [hJ, toRingHom_gradedCoeffMap]
    exact Ideal.le_comap_map)

@[simp]
theorem quotientCoeffMap_mk (p : MvPolynomial σ R) :
    I.quotientCoeffMap J hJ (Ideal.Quotient.mk I.toIdeal p) =
      Ideal.Quotient.mk J.toIdeal (MvPolynomial.map (algebraMap R S) p) := by
  rw [quotientCoeffMap, quotientGradingMap_mk, gradedCoeffMap_apply]

/-- The descended coefficient extension respects the ground ring. -/
theorem quotientCoeffMap_algebraMap (r : R) :
    I.quotientCoeffMap J hJ (algebraMap R (MvPolynomial σ R ⧸ I.toIdeal) r) =
      algebraMap R (MvPolynomial σ S ⧸ J.toIdeal) r := by
  rw [← Ideal.Quotient.mk_algebraMap, quotientCoeffMap_mk, ← Ideal.Quotient.mk_algebraMap,
    ← gradedCoeffMap_apply, gradedCoeffMap_commutes]

/-- The descended coefficient extension, viewed as an algebra homomorphism, realizes base change
of the quotient. No flatness is needed. -/
theorem isBaseChange_quotientCoeffMap :
    IsBaseChange S ({
      toRingHom := (I.quotientCoeffMap J hJ).toRingHom
      commutes' := I.quotientCoeffMap_algebraMap J hJ } :
        (MvPolynomial σ R ⧸ I.toIdeal) →ₐ[R] (MvPolynomial σ S ⧸ J.toIdeal)).toLinearMap := by
  convert isBaseChange_quotientMap_mapAlgHom I.toIdeal J.toIdeal hJ using 2
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine (I.quotientCoeffMap_mk J hJ p).trans ?_
  rw [Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, mapAlgHom_apply, Algebra.toRingHom_ofId]

/-- The projection from the projective scheme of the extended equations to that of the original
ones. -/
noncomputable def projCoeffMap : Proj J.quotientGrading ⟶ Proj I.quotientGrading :=
  Proj.map (I.quotientCoeffMap J hJ)
    (irrelevant_le_map_of_isBaseChange I.quotientGrading _ (I.quotientCoeffMap_algebraMap J hJ)
      (I.isBaseChange_quotientCoeffMap J hJ))

theorem projCoeffMap_def :
    I.projCoeffMap J hJ = Proj.map (I.quotientCoeffMap J hJ)
      (irrelevant_le_map_of_isBaseChange I.quotientGrading _ (I.quotientCoeffMap_algebraMap J hJ)
        (I.isBaseChange_quotientCoeffMap J hJ)) :=
  (rfl)

/-- The standard open of the class of `p` pulls back to that of `p` with extended coefficients. -/
@[simp]
theorem projCoeffMap_preimage_basicOpen (p : MvPolynomial σ R) :
    I.projCoeffMap J hJ ⁻¹ᵁ Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal p) =
      Proj.basicOpen J.quotientGrading
        (Ideal.Quotient.mk J.toIdeal (MvPolynomial.map (algebraMap R S) p)) := by
  rw [projCoeffMap_def, Proj.map_preimage_basicOpen, quotientCoeffMap_mk]

/-- **The projective scheme of a homogeneous ideal of a polynomial ring commutes with base
change** along any homomorphism of coefficient rings. -/
theorem isPullback_projCoeffMap :
    IsPullback (I.projCoeffMap J hJ) (Proj.toSpecCoeff J.quotientGrading)
      (Proj.toSpecCoeff I.quotientGrading) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.isPullback_map_of_isBaseChange I.quotientGrading _ (I.quotientCoeffMap_algebraMap J hJ)
    (I.isBaseChange_quotientCoeffMap J hJ)

end HomogeneousIdeal

/-! ### Projective space and its zero loci -/

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

section

variable (σ K L : Type u) [CommRing K] [CommRing L] [Algebra K L]

/-- The projection on projective spaces from scalar extension. -/
noncomputable def projectiveCoeffMap :
    Proj (homogeneousSubmodule σ L) ⟶ Proj (homogeneousSubmodule σ K) :=
  Proj.map (gradedCoeffMap σ K L)
    (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (homogeneousSubmodule σ K)
      (gradedCoeffMap σ K L) (gradedCoeffMap_commutes σ K L) (isBaseChange_gradedCoeffMap σ K L))

/-- Coefficient extension on projective spaces is induced by the graded coefficient map. -/
theorem projectiveCoeffMap_def :
    projectiveCoeffMap σ K L = Proj.map (gradedCoeffMap σ K L)
      (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (homogeneousSubmodule σ K)
        (gradedCoeffMap σ K L) (gradedCoeffMap_commutes σ K L)
        (isBaseChange_gradedCoeffMap σ K L)) := (rfl)

/-- The projection from scalar extension contracts the homogeneous prime of a point. -/
@[simp]
theorem projectiveCoeffMap_asHomogeneousIdeal
    (x : ProjectiveSpectrum (homogeneousSubmodule σ L)) :
    (projectiveCoeffMap σ K L x :
      ProjectiveSpectrum (homogeneousSubmodule σ K)).asHomogeneousIdeal =
      x.asHomogeneousIdeal.comap (gradedCoeffMap σ K L) := by
  rw [projectiveCoeffMap_def, Proj.map_asHomogeneousIdeal]

/-- Polynomial projective space commutes with scalar extension. -/
theorem isPullback_projectiveCoeffMap :
    IsPullback (projectiveCoeffMap σ K L) (Proj.toSpecCoeff (homogeneousSubmodule σ L))
      (Proj.toSpecCoeff (homogeneousSubmodule σ K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  Proj.isPullback_map_of_isBaseChange (homogeneousSubmodule σ K) (gradedCoeffMap σ K L)
    (gradedCoeffMap_commutes σ K L) (isBaseChange_gradedCoeffMap σ K L)

/-- The projective zero locus of the extended equations is the inverse image as a closed set. -/
theorem preimage_projectiveCoeffMap_projectiveZeroLocus (I : Ideal (MvPolynomial σ K)) :
    (projectiveZeroLocus (homogeneousSubmodule σ K) I).preimage
      (projectiveCoeffMap σ K L).continuous =
      projectiveZeroLocus (homogeneousSubmodule σ L) (I.map (map (algebraMap K L))) := by
  rw [projectiveCoeffMap_def]
  simpa only [toRingHom_gradedCoeffMap] using
    Proj.preimage_map_projectiveZeroLocus (gradedCoeffMap σ K L) _ I

variable {σ K L} in
/-- The projection between the projective schemes of extended and original homogeneous equations
is induced by the projection between the ambient projective spaces. -/
@[reassoc]
theorem _root_.HomogeneousIdeal.projCoeffMap_projι
    (I : HomogeneousIdeal (homogeneousSubmodule σ K))
    (J : HomogeneousIdeal (homogeneousSubmodule σ L))
    (hJ : J.toIdeal = I.toIdeal.map (map (algebraMap K L))) :
    I.projCoeffMap J hJ ≫ I.projι = J.projι ≫ projectiveCoeffMap σ K L := by
  rw [HomogeneousIdeal.projCoeffMap_def, HomogeneousIdeal.projι_def, HomogeneousIdeal.projι_def,
    projectiveCoeffMap_def, ← Proj.map_comp, ← Proj.map_comp]
  exact Proj.map_congr (I.quotientGradingMap_comp_quotientGradingMk J (gradedCoeffMap σ K L) _) _ _

/-- The projective quotient defined by extended homogeneous equations has the ideal sheaf
obtained by pulling back the original projective quotient. No reducedness hypothesis is needed. -/
theorem comap_projectiveCoeffMap_ker_projι
    (I : HomogeneousIdeal (homogeneousSubmodule σ K))
    (J : HomogeneousIdeal (homogeneousSubmodule σ L))
    (hJ : J.toIdeal = I.toIdeal.map (map (algebraMap K L))) :
    I.projι.ker.comap (projectiveCoeffMap σ K L) = J.projι.ker := by
  have H := I.isPullback_projCoeffMap J hJ
  rw [← HomogeneousIdeal.projι_toSpecCoeff, ← HomogeneousIdeal.projι_toSpecCoeff] at H
  exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback I.projι
    (H.of_bot (I.projCoeffMap_projι J hJ) (isPullback_projectiveCoeffMap σ K L)).flip).symm

end

variable (σ K L : Type u) [Field K] [Field L] [Algebra K L]

/-- Extending the field of coefficients preserves the dimension of a projective zero locus in
finitely many variables. The pullback can acquire nilpotents, which have no effect on dimension. -/
theorem topologicalKrullDim_projectiveVanishingIdeal_map_algebraMap [Finite σ]
    (I : Ideal (MvPolynomial σ K)) :
    topologicalKrullDim (projectiveVanishingIdeal (homogeneousSubmodule σ L)
      (I.map (map (algebraMap K L)))).subscheme =
      topologicalKrullDim (projectiveVanishingIdeal (homogeneousSubmodule σ K) I).subscheme := by
  let J := projectiveVanishingIdeal (homogeneousSubmodule σ K) I
  let π := projectiveCoeffMap σ K L
  let D := projectiveVanishingIdeal (homogeneousSubmodule σ L) (I.map (map (algebraMap K L)))
  have hs : (J.comap π).support = D.support := by
    rw [Scheme.IdealSheafData.support_comap, support_projectiveVanishingIdeal,
      support_projectiveVanishingIdeal, preimage_projectiveCoeffMap_projectiveZeroLocus]
  refine Eq.trans ?_ (topologicalKrullDim_eq_of_isPullback_Spec_map_of_field
    (J.isPullback_subschemeMap_comap _ (isPullback_projectiveCoeffMap σ K L)))
  rw [D.topologicalKrullDim_subscheme, (J.comap π).topologicalKrullDim_subscheme, hs]

end TauCeti.MvPolynomial
