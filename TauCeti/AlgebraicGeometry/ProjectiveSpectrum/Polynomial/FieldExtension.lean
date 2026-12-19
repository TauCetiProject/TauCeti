/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.ZeroLocus
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import Mathlib.FieldTheory.Perfect
import TauCeti.AlgebraicGeometry.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.RingTheory.TensorProduct.MvPolynomial

/-!
# Scalar extension of projective zero loci

The map on projective spaces induced by extending polynomial coefficients
is cartesian over the coefficient rings. The projective quotient defined by extended homogeneous
equations represents the pullback of the original closed subscheme over arbitrary coefficient
rings. Over a perfect field the reduced closed structure also commutes with scalar extension.
The underlying closed sets agree over any field,
so, for finitely many variables, dimension is preserved even for inseparable extensions.
-/

public section

open AlgebraicGeometry CategoryTheory ProjectiveSpectrum TauCeti.AlgebraicGeometry

universe u

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable (σ K L : Type u) [CommRing K] [CommRing L] [Algebra K L]

private theorem isBaseChange_gradedCoeffMap :
    IsBaseChange L
      ({ toRingHom := (gradedCoeffMap σ K L).toRingHom
         commutes' := gradedCoeffMap_commutes σ K L } :
        MvPolynomial σ K →ₐ[K] MvPolynomial σ L).toLinearMap := by
  have he :
      ({ toRingHom := (gradedCoeffMap σ K L).toRingHom
         commutes' := gradedCoeffMap_commutes σ K L } :
        MvPolynomial σ K →ₐ[K] MvPolynomial σ L) = mapAlgHom (Algebra.ofId K L) :=
    AlgHom.ext fun p ↦ by
      change gradedCoeffMap σ K L p = map (algebraMap K L) p
      exact gradedCoeffMap_apply σ K L p
  rw [he]
  exact isBaseChange_mapAlgHom σ K L

/-- The projection on projective spaces from scalar extension. -/
noncomputable def projectiveCoeffMap :
    Proj (homogeneousSubmodule σ L) ⟶ Proj (homogeneousSubmodule σ K) :=
  Proj.map (gradedCoeffMap σ K L)
    (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (homogeneousSubmodule σ K)
      (gradedCoeffMap σ K L) (gradedCoeffMap_commutes σ K L) (isBaseChange_gradedCoeffMap σ K L))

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
  Proj.isPullback_map_of_isBaseChange (homogeneousSubmodule σ K) (gradedCoeffMap σ K L)
    (gradedCoeffMap_commutes σ K L) (isBaseChange_gradedCoeffMap σ K L)

/-- The projective zero locus of the extended equations is the inverse image as a closed set. -/
theorem preimage_projectiveCoeffMap_projectiveZeroLocus (I : Ideal (MvPolynomial σ K)) :
    (projectiveZeroLocus (homogeneousSubmodule σ K) I).preimage
      (projectiveCoeffMap σ K L).continuous =
      projectiveZeroLocus (homogeneousSubmodule σ L) (I.map (map (algebraMap K L))) := by
  rw [projectiveCoeffMap]
  simpa only [gradedCoeffMap_toRingHom] using
    Proj.preimage_map_projectiveZeroLocus (gradedCoeffMap σ K L) _ I

/-- The projective quotient defined by extended homogeneous equations has the ideal sheaf
obtained by pulling back the original projective quotient. No reducedness hypothesis is needed. -/
theorem comap_projectiveCoeffMap_ker_projι
    (I : HomogeneousIdeal (homogeneousSubmodule σ K))
    (J : HomogeneousIdeal (homogeneousSubmodule σ L))
    (hJ : J.toIdeal = I.toIdeal.map (map (algebraMap K L))) :
    I.projι.ker.comap (projectiveCoeffMap σ K L) = J.projι.ker := by
  have hle : I.toIdeal ≤ J.toIdeal.comap (gradedCoeffMap σ K L).toRingHom := by
    rw [hJ, gradedCoeffMap_toRingHom]
    exact Ideal.le_comap_map
  let q := I.quotientGradingMap J (gradedCoeffMap σ K L) hle
  have hqR (r : K) : q (algebraMap K (MvPolynomial σ K ⧸ I.toIdeal) r) =
      algebraMap K (MvPolynomial σ L ⧸ J.toIdeal) r := by
    dsimp only [q]
    rw [← Ideal.Quotient.mk_algebraMap, HomogeneousIdeal.quotientGradingMap_mk,
      gradedCoeffMap_commutes, Ideal.Quotient.mk_algebraMap]
  have he :
      ({ toRingHom := q.toRingHom
         commutes' := hqR } : (MvPolynomial σ K ⧸ I.toIdeal) →ₐ[K]
        (MvPolynomial σ L ⧸ J.toIdeal)) =
      Ideal.quotientMapₐ (I := I.toIdeal) J.toIdeal (mapAlgHom (Algebra.ofId K L))
        (by rw [hJ]; exact Ideal.le_comap_map) := by
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change q (Ideal.Quotient.mk I.toIdeal p) = _
    dsimp only [q]
    rw [HomogeneousIdeal.quotientGradingMap_mk, gradedCoeffMap_apply,
      Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, mapAlgHom_apply]
    rfl
  have hbc : IsBaseChange L
      ({ toRingHom := q.toRingHom
         commutes' := hqR } : (MvPolynomial σ K ⧸ I.toIdeal) →ₐ[K]
        (MvPolynomial σ L ⧸ J.toIdeal)).toLinearMap := by
    rw [he]
    exact isBaseChange_quotientMap_mapAlgHom I.toIdeal J.toIdeal hJ
  let π := Proj.map q
    (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange I.quotientGrading q hqR hbc)
  have hsq : π ≫ I.projι = J.projι ≫ projectiveCoeffMap σ K L := by
    dsimp only [π]
    rw [HomogeneousIdeal.projι_def, HomogeneousIdeal.projι_def, projectiveCoeffMap,
      ← Proj.map_comp, ← Proj.map_comp]
    apply Proj.map_congr
    apply GradedRingHom.ext
    intro p
    simp only [GradedRingHom.comp_apply, HomogeneousIdeal.quotientGradingMk_apply, q,
      HomogeneousIdeal.quotientGradingMap_mk]
  have H : IsPullback π (J.projι ≫ Proj.toSpecCoeff (homogeneousSubmodule σ L))
      (I.projι ≫ Proj.toSpecCoeff (homogeneousSubmodule σ K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
    rw [HomogeneousIdeal.projι_toSpecCoeff, HomogeneousIdeal.projι_toSpecCoeff]
    exact Proj.isPullback_map_of_isBaseChange I.quotientGrading q hqR hbc
  exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback I.projι
    (H.of_bot hsq (isPullback_projectiveCoeffMap σ K L)).flip).symm

end

variable (σ K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The reduced ideal sheaf defined by a system of homogeneous equations over a
perfect field pulls back to the reduced ideal sheaf of the extended system. -/
theorem comap_projectiveCoeffMap_projectiveVanishingIdeal [PerfectField K]
    (I : Ideal (MvPolynomial σ K)) :
    (projectiveVanishingIdeal (homogeneousSubmodule σ K) I).comap (projectiveCoeffMap σ K L) =
      projectiveVanishingIdeal (homogeneousSubmodule σ L) (I.map (map (algebraMap K L))) := by
  rw [projectiveVanishingIdeal_def, projectiveVanishingIdeal_def,
    Scheme.IdealSheafData.comap_vanishingIdeal_of_geometricallyReduced
      (isPullback_projectiveCoeffMap σ K L), preimage_projectiveCoeffMap_projectiveZeroLocus]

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
  rw [← topologicalKrullDim_range_of_isPreimmersion D.subschemeι,
    ← topologicalKrullDim_range_of_isPreimmersion (J.comap π).subschemeι,
    Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.range_subschemeι, hs]

end MvPolynomial
