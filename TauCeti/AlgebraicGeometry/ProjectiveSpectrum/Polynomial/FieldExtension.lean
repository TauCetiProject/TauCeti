/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.ZeroLocus
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import Mathlib.FieldTheory.Perfect
import TauCeti.AlgebraicGeometry.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.RingTheory.TensorProduct.MvPolynomial

/-!
# Scalar extension of projective zero loci

The map on projective spaces induced by extending polynomial coefficients
is cartesian over the coefficient rings. Over a perfect field this identifies
the pullback of a reduced closed subscheme with the reduced closed subscheme
of the extended equations. The underlying closed sets agree over any field,
so dimension is preserved even for inseparable extensions.
-/

public section

open AlgebraicGeometry CategoryTheory ProjectiveSpectrum TauCeti.AlgebraicGeometry

universe u

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable (σ K L : Type u) [CommRing K] [CommRing L] [Algebra K L]

/-- Extending polynomial coefficients preserves the total degree grading. -/
noncomputable def gradedCoeffMap :
    homogeneousSubmodule σ K →+*ᵍ homogeneousSubmodule σ L where
  toRingHom := map (algebraMap K L)
  map_mem h := (IsHomogeneous.map h (algebraMap K L))

@[simp]
theorem gradedCoeffMap_apply (p : MvPolynomial σ K) :
    gradedCoeffMap σ K L p = map (algebraMap K L) p := (rfl)

/-- The graded coefficient map respects the ground ring. -/
theorem gradedCoeffMap_commutes (r : K) :
    gradedCoeffMap σ K L (algebraMap K _ r) = algebraMap K (MvPolynomial σ L) r :=
  map_C (algebraMap K L) r

/-- The projection on projective spaces from scalar extension. -/
noncomputable def projectiveCoeffMap :
    Proj (homogeneousSubmodule σ L) ⟶ Proj (homogeneousSubmodule σ K) :=
  Proj.map (gradedCoeffMap σ K L) (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _
    _ (gradedCoeffMap_commutes σ K L) (isBaseChange_mapAlgHom σ K L))

/-- The projection from scalar extension contracts the homogeneous prime of a point. -/
@[simp]
theorem projectiveCoeffMap_asHomogeneousIdeal
    (x : ProjectiveSpectrum (homogeneousSubmodule σ L)) :
    (projectiveCoeffMap σ K L x :
      ProjectiveSpectrum (homogeneousSubmodule σ K)).asHomogeneousIdeal =
      x.asHomogeneousIdeal.comap (gradedCoeffMap σ K L) := by
  rw [projectiveCoeffMap, Proj.map_asHomogeneousIdeal]

/-- Polynomial projective space commutes with scalar extension. -/
theorem isPullback_projectiveCoeffMap :
    IsPullback (projectiveCoeffMap σ K L) (Proj.toSpecCoeff (homogeneousSubmodule σ L))
      (Proj.toSpecCoeff (homogeneousSubmodule σ K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  Proj.isPullback_map_of_isBaseChange _ _ (gradedCoeffMap_commutes σ K L)
    (isBaseChange_mapAlgHom σ K L)

/-- The preimage of a zero locus is cut out by the extended equations. -/
theorem preimage_projectiveCoeffMap (I : Ideal (MvPolynomial σ K)) :
    projectiveCoeffMap σ K L ⁻¹' (zeroLocus (homogeneousSubmodule σ K) I) =
      zeroLocus (homogeneousSubmodule σ L) (I.map (map (algebraMap K L))) := by
  refine Set.ext fun (x : ProjectiveSpectrum (homogeneousSubmodule σ L)) ↦ ?_
  refine (mem_zeroLocus _ (projectiveCoeffMap σ K L x) I).trans ?_
  rw [projectiveCoeffMap_asHomogeneousIdeal σ K L x]
  refine Iff.trans ?_ (mem_zeroLocus _ x _).symm
  exact (Ideal.map_le_iff_le_comap (f := map (algebraMap K L)) (I := I)
    (K := x.asHomogeneousIdeal.toIdeal)).symm

/-- The projective zero locus of the extended equations is the inverse image as a closed set. -/
theorem preimage_projectiveZeroLocus (I : Ideal (MvPolynomial σ K)) :
    (projectiveZeroLocus (homogeneousSubmodule σ K) I).preimage
      (projectiveCoeffMap σ K L).continuous =
      projectiveZeroLocus (homogeneousSubmodule σ L) (I.map (map (algebraMap K L))) := by
  apply TopologicalSpace.Closeds.ext
  rw [TopologicalSpace.Closeds.coe_preimage, coe_projectiveZeroLocus, coe_projectiveZeroLocus]
  exact preimage_projectiveCoeffMap σ K L I

end

variable (σ K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The reduced ideal sheaf defined by a system of homogeneous equations over a
perfect field pulls back to the reduced ideal sheaf of the extended system. -/
theorem comap_projectiveVanishingIdeal [PerfectField K] (I : Ideal (MvPolynomial σ K)) :
    (projectiveVanishingIdeal (homogeneousSubmodule σ K) I).comap (projectiveCoeffMap σ K L) =
      projectiveVanishingIdeal (homogeneousSubmodule σ L) (I.map (map (algebraMap K L))) := by
  rw [projectiveVanishingIdeal_def, projectiveVanishingIdeal_def,
    Scheme.IdealSheafData.comap_vanishingIdeal_of_geometricallyReduced
      (isPullback_projectiveCoeffMap σ K L), preimage_projectiveZeroLocus]

/-- Extending the field of coefficients preserves the dimension of a projective zero locus.
The pullback can acquire nilpotents, but these do not affect its dimension. -/
theorem topologicalKrullDim_projectiveVanishingIdeal_map [Finite σ]
    (I : Ideal (MvPolynomial σ K)) :
    topologicalKrullDim (projectiveVanishingIdeal (homogeneousSubmodule σ L)
      (I.map (map (algebraMap K L)))).subscheme =
      topologicalKrullDim (projectiveVanishingIdeal (homogeneousSubmodule σ K) I).subscheme := by
  let J := projectiveVanishingIdeal (homogeneousSubmodule σ K) I
  let π := projectiveCoeffMap σ K L
  let D := projectiveVanishingIdeal (homogeneousSubmodule σ L) (I.map (map (algebraMap K L)))
  have hs : (J.comap π).support = D.support := by
    rw [Scheme.IdealSheafData.support_comap, support_projectiveVanishingIdeal,
      support_projectiveVanishingIdeal, preimage_projectiveZeroLocus]
  refine Eq.trans ?_ (topologicalKrullDim_eq_of_isPullback_Spec_map_of_field
    (J.isPullback_subschemeMap_comap _ (isPullback_projectiveCoeffMap σ K L)))
  rw [← topologicalKrullDim_range_of_isPreimmersion D.subschemeι,
    ← topologicalKrullDim_range_of_isPreimmersion (J.comap π).subschemeι,
    Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.range_subschemeι, hs]

end MvPolynomial
