/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.FieldExtension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PowerSeries
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Descent of the closed subscheme of a power-series image

The homogeneous relations define an integral closed subscheme over the ground
field. Its scalar extension to a complete valued field is the reduced closure of the analytic
image, since the formal homogeneous relation ideal remains prime after scalar extension.
For finitely many coordinates this closure has the dimension of the ground-field model.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  [arXiv:1807.02721v3](https://arxiv.org/abs/1807.02721v3), Lemma 3.2.
-/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial ProjectiveSpectrum Topology
open TauCeti.MvPolynomial TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.Huber

attribute [local instance] _root_.MvPolynomial.gradedAlgebra

variable {σ K F : Type u} [Field K]
  [NontriviallyNormedField F] [CompleteSpace F] [Algebra K F]
  {k : ℕ} {U : Set (Fin k → F)} (hU : U ∈ 𝓝 0)
  (B : σ → MvPowerSeries (Fin k) K)
  (hs : ∀ z ∈ U, ∀ i, Summable fun d ↦ ‖weightedEvalTerm (algebraMap K F) z (B i) d‖)
  (hn : ∀ z ∈ U, (fun i ↦ weightedEval (algebraMap K F) z (B i)) ≠ 0)

/-- The ideal sheaf of the reduced projective closure of the convergent image. -/
noncomputable def weightedEvalImageIdeal :
    (Proj (homogeneousSubmodule σ F)).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure
    (Set.range fun z : U ↦ projectivePoint F
      (fun i ↦ weightedEval (algebraMap K F) z.val (B i)) (hn z z.property)))

omit [CompleteSpace F] in
/-- Expand the image ideal as the vanishing ideal of a closed set. -/
theorem weightedEvalImageIdeal_def :
    weightedEvalImageIdeal B hn =
      Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure
        (Set.range fun z : U ↦ projectivePoint F
          (fun i ↦ weightedEval (algebraMap K F) z.val (B i)) (hn z z.property))) :=
  by rfl

include hU hs in
/-- The projective equations of the analytic image come from formal homogeneous relations
over the ground field. -/
theorem weightedEvalImageIdeal_eq_projectiveVanishingIdeal :
    weightedEvalImageIdeal B hn = projectiveVanishingIdeal (homogeneousSubmodule σ F)
      ((homogeneousRelations K B).toIdeal.map (_root_.MvPolynomial.map (algebraMap K F))) := by
  rw [weightedEvalImageIdeal_def, projectiveVanishingIdeal_def]
  refine congrArg Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.ext ?_)
  rw [TopologicalSpace.Closeds.coe_closure, coe_projectiveZeroLocus]
  exact closure_range_projectivePoint_weightedEval hU B hs hn

include hU hs in
/-- The projective closure of the convergent image is integral. -/
theorem isIntegral_subscheme_weightedEvalImageIdeal :
    _root_.AlgebraicGeometry.IsIntegral (weightedEvalImageIdeal B hn).subscheme :=
  isIntegral_subscheme_vanishingIdeal
    (isIrreducible_range_projectivePoint_weightedEval hU B hs hn).closure

include hU hs in
/-- The homogeneous quotient over the ground field has the analytic image
closure as its scheme-theoretic inverse image. -/
theorem comap_projectiveCoeffMap_ker_projι_homogeneousRelations :
    (homogeneousRelations K B).projι.ker.comap (projectiveCoeffMap σ K F) =
      weightedEvalImageIdeal B hn := by
  let J := homogeneousRelations F (fun i ↦ MvPowerSeries.map (algebraMap K F) (B i))
  have hJ : J.toIdeal =
      (homogeneousRelations K B).toIdeal.map (_root_.MvPolynomial.map (algebraMap K F)) :=
    (map_homogeneousRelations_mvPowerSeries F B).symm
  rw [comap_projectiveCoeffMap_ker_projι σ K F _ J hJ, HomogeneousIdeal.ker_projι,
    weightedEvalImageIdeal_eq_projectiveVanishingIdeal hU B hs hn, hJ]

include hU hs in
/-- The closure has the dimension of the single ground-field model. -/
theorem topologicalKrullDim_weightedEvalImageIdeal [Finite σ] :
    topologicalKrullDim (weightedEvalImageIdeal B hn).subscheme =
      topologicalKrullDim (homogeneousRelations K B).projι.ker.subscheme := by
  rw [weightedEvalImageIdeal_eq_projectiveVanishingIdeal hU B hs hn,
    HomogeneousIdeal.ker_projι]
  exact topologicalKrullDim_projectiveVanishingIdeal_map_algebraMap σ K F _

/-- The map from the analytic image closure to its model over the ground field. -/
noncomputable def weightedEvalImageMap (hU : U ∈ 𝓝 0)
    (B : σ → MvPowerSeries (Fin k) K)
    (hs : ∀ z ∈ U, ∀ i, Summable fun d ↦ ‖weightedEvalTerm (algebraMap K F) z (B i) d‖)
    (hn : ∀ z ∈ U, (fun i ↦ weightedEval (algebraMap K F) z (B i)) ≠ 0) :
    (weightedEvalImageIdeal B hn).subscheme ⟶
      (homogeneousRelations K B).projι.ker.subscheme :=
  subschemeMap _ _ (projectiveCoeffMap σ K F) (by
    rw [le_map_iff_comap_le, weightedEvalImageIdeal_eq_projectiveVanishingIdeal hU B hs hn,
      projectiveVanishingIdeal_def, ← le_support_iff_le_vanishingIdeal, support_comap,
      HomogeneousIdeal.ker_projι, support_projectiveVanishingIdeal,
      preimage_projectiveCoeffMap_projectiveZeroLocus])

/-- The map of image closures lies over the change of coefficients. -/
@[reassoc (attr := simp)]
theorem weightedEvalImageMap_subschemeι :
    weightedEvalImageMap hU B hs hn ≫
        (homogeneousRelations K B).projι.ker.subschemeι =
      (weightedEvalImageIdeal B hn).subschemeι ≫ projectiveCoeffMap σ K F :=
  subschemeMap_subschemeι _ _ _ _

/-- The square exhibiting the analytic image closure as a base change of
the closed subscheme defined by the homogeneous relations is cartesian. -/
theorem isPullback_weightedEvalImageMap :
    IsPullback (weightedEvalImageMap hU B hs hn)
      ((weightedEvalImageIdeal B hn).subschemeι ≫ Proj.toSpecCoeff (homogeneousSubmodule σ F))
      ((homogeneousRelations K B).projι.ker.subschemeι ≫
        Proj.toSpecCoeff (homogeneousSubmodule σ K))
      (Spec.map (CommRingCat.ofHom (algebraMap K F))) :=
  isPullback_subschemeMap_of_eq
    (comap_projectiveCoeffMap_ker_projι_homogeneousRelations hU B hs hn).symm
    (isPullback_projectiveCoeffMap σ K F)

end TauCeti.Huber
