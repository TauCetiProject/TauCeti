/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.ZeroLocus
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import Mathlib.RingTheory.TensorProduct.MvPolynomial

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

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [PerfectField K]
  {X Y : Scheme.{u}} {f : X ⟶ Spec (.of K)}
  {g : Y ⟶ Spec (.of L)} {π : Y ⟶ X}

/-- Over a perfect ground field the reduced structure on a closed set commutes
with extension of scalars, since the base change is already reduced. -/
theorem comap_vanishingIdeal_of_perfectField
    (H : IsPullback π g f (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (Z : TopologicalSpace.Closeds X) :
    (vanishingIdeal Z).comap π =
      vanishingIdeal (Z.preimage π.continuous) := by
  let I := vanishingIdeal Z
  have hp := I.isPullback_subschemeMap_comap f H
  have : AlgebraicGeometry.IsReduced (I.comap π).subscheme :=
    isReduced_of_isOpenImmersion hp.isoPullback.hom
  have h : (I.comap π).support = Z.preimage π.continuous := by
    rw [support_comap]
    exact congrArg (fun S : TopologicalSpace.Closeds X ↦ S.preimage π.continuous)
      (TopologicalSpace.Closeds.ext (coe_support_vanishingIdeal Z))
  rw [← h]
  exact ((I.comap π).vanishingIdeal_support_of_isReduced).symm

end AlgebraicGeometry.Scheme.IdealSheafData

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable (σ K L : Type u) [CommRing K] [CommRing L] [Algebra K L]

/-- Extending polynomial coefficients preserves the total degree grading. -/
noncomputable def gradedCoeffMap :
    homogeneousSubmodule σ K →+*ᵍ homogeneousSubmodule σ L where
  toRingHom := map (algebraMap K L)
  map_mem h := (IsHomogeneous.map h (algebraMap K L))

/-- The graded coefficient map respects the ground ring. -/
theorem gradedCoeffMap_commutes (r : K) :
    gradedCoeffMap σ K L (algebraMap K _ r) = algebraMap K (MvPolynomial σ L) r :=
  map_C (algebraMap K L) r

/-- The graded coefficient map realizes the tensor product of polynomial rings. -/
theorem gradedCoeffMap_baseChange :
    IsBaseChange L
      ({ toRingHom := (gradedCoeffMap σ K L).toRingHom,
         commutes' := gradedCoeffMap_commutes σ K L } :
        MvPolynomial σ K →ₐ[K] MvPolynomial σ L).toLinearMap := by
  refine IsBaseChange.of_equiv (algebraTensorAlgEquiv K L).toLinearEquiv fun x ↦ ?_
  exact (algebraTensorAlgEquiv_tmul K L 1 x).trans (one_smul L _)

/-- The projection on projective spaces from scalar extension. -/
noncomputable def projectiveCoeffMap :
    Proj (homogeneousSubmodule σ L) ⟶ Proj (homogeneousSubmodule σ K) :=
  Proj.map (gradedCoeffMap σ K L) (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _
    _ (gradedCoeffMap_commutes σ K L) (gradedCoeffMap_baseChange σ K L))

/-- Polynomial projective space commutes with scalar extension. -/
theorem isPullback_projectiveCoeffMap :
    IsPullback (projectiveCoeffMap σ K L) (Proj.toSpecCoeff (homogeneousSubmodule σ L))
      (Proj.toSpecCoeff (homogeneousSubmodule σ K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  Proj.isPullback_map_of_isBaseChange _ _ (gradedCoeffMap_commutes σ K L)
    (gradedCoeffMap_baseChange σ K L)

/-- The preimage of a zero locus is cut out by the extended equations. -/
theorem preimage_projectiveCoeffMap (I : Ideal (MvPolynomial σ K)) :
    projectiveCoeffMap σ K L ⁻¹' (zeroLocus (homogeneousSubmodule σ K) I) =
      zeroLocus (homogeneousSubmodule σ L) (I.map (map (algebraMap K L))) := by
  ext x
  let y : ProjectiveSpectrum (homogeneousSubmodule σ L) := x
  exact (Ideal.map_le_iff_le_comap (f := map (algebraMap K L)) (I := I)
    (K := y.asHomogeneousIdeal.toIdeal)).symm

end

variable (σ K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The reduced ideal sheaf defined by a system of homogeneous equations over a
perfect field pulls back to the reduced ideal sheaf of the extended system. -/
theorem comap_projectiveVanishingIdeal [PerfectField K] (I : Ideal (MvPolynomial σ K)) :
    (projectiveVanishingIdeal σ K I).comap (projectiveCoeffMap σ K L) =
      projectiveVanishingIdeal σ L (I.map (map (algebraMap K L))) := by
  unfold projectiveVanishingIdeal
  rw [Scheme.IdealSheafData.comap_vanishingIdeal_of_perfectField
     (isPullback_projectiveCoeffMap σ K L)]
  exact congrArg _ (TopologicalSpace.Closeds.ext (preimage_projectiveCoeffMap σ K L I))

/-- Extending the equations of a projective variety over a perfect field
preserves the dimension of its reduced closed subscheme. -/
theorem topologicalKrullDim_projectiveVanishingIdeal_map [PerfectField K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) :
    topologicalKrullDim (projectiveVanishingIdeal σ L (I.map (map (algebraMap K L)))).subscheme =
      topologicalKrullDim (projectiveVanishingIdeal σ K I).subscheme := by
  rw [← comap_projectiveVanishingIdeal]
  have : LocallyOfFiniteType (Proj.toSpecCoeff (homogeneousSubmodule σ K)) := by
    rw [← Proj.over_polynomial]
    infer_instance
  exact topologicalKrullDim_eq_of_isPullback_Spec_map_of_field
    ((projectiveVanishingIdeal σ K I).isPullback_subschemeMap_comap _
      (isPullback_projectiveCoeffMap σ K L))

end MvPolynomial
