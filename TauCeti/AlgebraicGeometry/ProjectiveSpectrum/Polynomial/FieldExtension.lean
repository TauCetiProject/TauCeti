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
of the extended equations.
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

end

variable (σ K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The reduced ideal sheaf defined by a system of homogeneous equations over a
perfect field pulls back to the reduced ideal sheaf of the extended system. -/
theorem comap_projectiveVanishingIdeal [PerfectField K] (I : Ideal (MvPolynomial σ K)) :
    (projectiveVanishingIdeal (homogeneousSubmodule σ K) I).comap (projectiveCoeffMap σ K L) =
      projectiveVanishingIdeal (homogeneousSubmodule σ L) (I.map (map (algebraMap K L))) := by
  rw [projectiveVanishingIdeal_def, projectiveVanishingIdeal_def,
    Scheme.IdealSheafData.comap_vanishingIdeal_of_geometricallyReduced
      (isPullback_projectiveCoeffMap σ K L)]
  refine congrArg _ (TopologicalSpace.Closeds.ext ?_)
  rw [TopologicalSpace.Closeds.coe_preimage, coe_projectiveZeroLocus, coe_projectiveZeroLocus]
  exact preimage_projectiveCoeffMap σ K L I

/-- Extending the equations of a projective variety over a perfect field
preserves the dimension of its reduced closed subscheme. -/
theorem topologicalKrullDim_projectiveVanishingIdeal_map [PerfectField K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) :
    topologicalKrullDim (projectiveVanishingIdeal (homogeneousSubmodule σ L)
      (I.map (map (algebraMap K L)))).subscheme =
      topologicalKrullDim (projectiveVanishingIdeal (homogeneousSubmodule σ K) I).subscheme := by
  rw [← comap_projectiveVanishingIdeal]
  exact topologicalKrullDim_eq_of_isPullback_Spec_map_of_field
    ((projectiveVanishingIdeal (homogeneousSubmodule σ K) I).isPullback_subschemeMap_comap
      _ (isPullback_projectiveCoeffMap σ K L))

end MvPolynomial
